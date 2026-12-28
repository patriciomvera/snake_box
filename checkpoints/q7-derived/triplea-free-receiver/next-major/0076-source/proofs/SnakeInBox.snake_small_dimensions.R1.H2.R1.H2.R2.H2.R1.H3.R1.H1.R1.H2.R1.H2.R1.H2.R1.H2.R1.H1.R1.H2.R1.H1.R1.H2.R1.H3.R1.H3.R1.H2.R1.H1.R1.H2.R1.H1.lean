import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x63e)) (leaf 0x1ea2d459835)) (.fork (leaf 0xee17c2b853) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18e23c43883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a32c4584b)) (.fork (leaf 0xea1942a835) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xea19431845) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23644c859)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10a20c02803)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1be1842f85b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a2344280d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b635469853)) (.fork (leaf 0x1f21e434859) (leaf 0x128820))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x16a2a452825) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61ac3182b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1141f7)) (.fork (leaf 0x13a26c4988b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1ca38c51863)) (.fork (leaf 0x1021fc3e841) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1822c4578a9) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(finish h)⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x16e2cc53897)) (.fork (leaf 0xf21642a819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x108177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c24829) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x115197) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622b45582d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x380400610bc17028020) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1e23bc6786f)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1b235c69897)) (.fork (leaf 0x102a03) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x43)) (.fork (leaf 0x16e29c51827) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1b234464849)) (.fork (leaf 0x1de1fc3782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1de39c718c7)) (.fork (leaf 0x114a27) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(conC h 9 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc21642b819) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19224444885) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1da374668c5)) (.fork (leaf 0xf21dc33837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1822844e899) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1822fc58841)) (.fork (leaf 0xde19c31847) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3e47a875)) (.fork (leaf 0x16e2644b817) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11e21c07807)) (.fork (leaf 0x1762ac5182b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1be1fc3085f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23bc758af)) (.fork (leaf 0x1a625449883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235469895)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1111a5) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x19231c43847)) (.fork (leaf 0xda1942682d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23dc6c879)) (.fork (leaf 0x17626c4981b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1da394718a5)) (.fork (leaf 0x12621c42883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x820fc1e83b)) (.fork (leaf 0x1e230458831) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x16e29c4b837)) (.fork (leaf 0xbe16c2984b) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1962ac4788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1f21e43b859) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ca32462845)) (.fork (leaf 0x105169) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1422644a819) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x13225c0c817)) (.fork (leaf 0x1da2b45282d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc5d83f)) (.fork (leaf 0x1c619c31823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23bc768b1)) (.fork (leaf 0x16a2744c895) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c64899)) (.fork (leaf 0x1fa1f43d875) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7f07e)) (.fork (leaf 0x1622a4538a5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21d432855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3105209411821441004) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1d638c35863)) (.fork (leaf 0x1762cc51893) (leaf 0x18ff182b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 98 [100, 114, 34] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ea2d44a835)) (.fork (leaf 0xee15c29817) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23a4648a9)) (.fork (leaf 0x15222443885) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1131cb)) (.fork (leaf 0x10c175) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1121fb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1101bf)) (.fork (leaf 0xee1a433863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x16e27c4c897) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11221404805)) (.fork (leaf 0x1d62b45588b) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1be1842f857) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x820c414811) (leaf 0x1121ed)) (.fork (leaf 0x11518d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1f43d83b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b452885) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1b43582d) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x13a26c4581b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021f43c861) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1e22c456831) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 8] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf21842c819) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13623c45883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b869) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10613f) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x19a32462885)) (.fork (leaf 0xf21a424829) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3e47b877)) (.fork (leaf 0x13225c44819) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10714b) (leaf 0x3a06c0a813)) (.fork (leaf 0x1622b45282d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c619c32863) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x105133) (leaf 0x1131ef)) (.fork (leaf 0x13a25449885) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021f43d86d) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x103145) (leaf 0x78070)) (.fork (leaf 0x16e29c43827) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfa1e43a865) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1422744a81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14a23444885) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1f23643c859)) (.fork (leaf 0x1762dc59893) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 55 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x17e2dc598a7)) (.fork (leaf 0xf21842c855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1922a444885) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3344684d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1141a1) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x400608be1702c050040)) (.fork (leaf 0xce18c23827) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e22c0780b)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1021842f859) (leaf 0xbc571238))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1a62cc4b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x4e01c)) (.fork (leaf 0x15229c51827) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1b2344648c7)) (.fork (leaf 0x1da1b42682d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23a46c879)) (.fork (leaf 0x1422744d895) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x11621441803) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x102151) (leaf 0xa213424845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fa3c47686d)) (.fork (leaf 0x19a2744688b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e234464851)) (.fork (leaf 0x1f21e43a869) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x16a29451885) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a31442845)) (.fork (leaf 0xf61bc35863) (leaf 0x122894))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1b226444819) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x620b414825)) (.fork (leaf 0x17e2c45788f) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1822fc5b83f)) (.fork (leaf 0xd219431845) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235464899)) (.fork (leaf 0x1021f43a83d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce12423807) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1d22a452829) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1d432855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1f23c4748e5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x104e02262))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x19231444885)) (.fork (leaf 0x16a2cc52895) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x16a2944a835)) (.fork (leaf 0xee15c29847) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3185309611021c41006) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1b632c4584b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10f1fb)) (.fork (leaf 0x17e2844f88f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc458123c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x16e2644b893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1111d9)) (.fork (leaf 0x1fa1f43683d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5209404805)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xfe1842f857) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1f43d86b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x19e32463847)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd259d244))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1181f7)) (.fork (leaf 0x13a26c4981b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1ce38c51863)) (.fork (leaf 0x1021fc3c841) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x820f41882d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ee2dc59897)) (.fork (leaf 0xc216424819) (leaf 0x11a804))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x11e23445883) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc3a869) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a432829) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1b22844c897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x19e23c2780f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13225449885) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x64048)) (.fork (leaf 0x16e2bc53827) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x10116f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1422744a88d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x14a23442883) (leaf 0x130830))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1b634c2d853)) (.fork (leaf 0x16a2cc51893) (leaf 0x188f0a612)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [65, 70, 82] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21642b819) (leaf 0x119882))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19226444885) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1dc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1822844c891) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1822c450841)) (.fork (leaf 0xee19c31847) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e25c49887) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1322240c809)) (.fork (leaf 0x1762ac4582b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1f62ec5989b)) (.fork (leaf 0x10aa13) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a626c4b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xca12422805) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1ae31c43847)) (.fork (leaf 0x1da1f43684d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23d474879)) (.fork (leaf 0x17626c4581b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x12622c42883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1131b1) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xbe16c2981b) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13a23445885) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e234466891)) (.fork (leaf 0x1f22043c875) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa33462885)) (.fork (leaf 0xf61b435863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14226444819) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1a432863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23bc688b1)) (.fork (leaf 0x16a2644a885) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646b859)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae12423807) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1622a453829) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e3346584b)) (.fork (leaf 0xf21d42a835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x131832))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1021fc3e87b)) (.fork (leaf 0x10f1b3) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xc21642b849) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19226444887) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1ba344668cb)) (.fork (leaf 0xfe1e43b857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1161fb)) (.fork (leaf 0x1822844f89d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x118a2f)) (.fork (leaf 0xd219c31827) (leaf 0xc6585308))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1ae2644b887) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xf35df258))) (.fork (.fork (leaf 0x19214424809) (leaf 0x5a09406805)) (.fork (leaf 0x1762bc5582b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1be1842f84f) (leaf 0x11c808))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1a625c4a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b2354698c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ca2d452825) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1b43284d) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1762744d81b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1021f430841) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfa1d41e835)) (.fork (leaf 0x1822c454831) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf216424819) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19623c45883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc34859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1c62cc51883) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1aa32462885)) (.fork (leaf 0x1d21a424829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422644a889) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1322540c815)) (.fork (leaf 0x1da2b45288d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c619431823) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e23bc768e9)) (.fork (leaf 0x16a25449885) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x107145) (leaf 0xf3)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1e43a835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1422744681d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f23c4748e7)) (.fork (leaf 0x18a2944a885) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ca38c32863)) (.fork (leaf 0x16e2cc51893) (leaf 0x18c711620)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xf21642a849) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1922a44c889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1c62ac528a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x400608be1782e050040)) (.fork (leaf 0xf21a433849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x1622b4558a5) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x380400610b816028020) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b235c698c7)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x5d03a)) (.fork (leaf 0x16e2a453827) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1b2344648c5)) (.fork (leaf 0x1de1fc37867) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c718a7)) (.fork (leaf 0x12621441803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x106151) (leaf 0xc216428849)) (.fork (leaf 0x16e2d459833) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 100 [98, 104, 108] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfe1842f85b) (leaf 0xb7567236))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23b45686d)) (.fork (leaf 0x15a27446885) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1121d1)) (.fork (leaf 0x1f22043c869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16a2a452885) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xde1ac3182b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1111f7)) (.fork (leaf 0x13e2744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1ce39471863)) (.fork (leaf 0x1021fc3e879) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x15229c14827)) (.fork (leaf 0x1de2fc5788f) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3045f89f)) (.fork (leaf 0xda19431845) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1aa2744a885) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1f236464899)) (.fork (leaf 0x1fa2043e86d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1d22a444829) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1d42a835) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18e23c44887) (leaf 0x105603404))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x19a31446885)) (.fork (leaf 0x16a2cc52835) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1ea2d452895)) (.fork (leaf 0xbe15c29817) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23c4748c9)) (.fork (leaf 0x14e25c47887) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4d88f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xea19431825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2d44a885) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xd214424845) (leaf 0x3205404805)) (.fork (leaf 0x15a2ac5188b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2b84f) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b446885) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa34c49853)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x16a2b452885) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd618c2582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1161f7)) (.fork (leaf 0x1762744d893) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1d639c71863)) (.fork (leaf 0x1021fc3c861) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1e2304588af) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xf21842c849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x115189) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021e43b875) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf21a432849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1422644b889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x15e23c1780f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x13a2644a893) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1be35c698c7)) (.fork (leaf 0x10317b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xc3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1d236464889)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de39c718a7)) (.fork (leaf 0x14a22442883) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762d459833) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xb215c24819) (leaf 0x119802))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15226444885) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1ba3346288d)) (.fork (leaf 0xf21dc2b837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1822844e891) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1822fc50841)) (.fork (leaf 0xde19c31827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2644b817) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xb21240c809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1be1842f81f) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1a62cc4a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1161a5) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1ea394718a5)) (.fork (leaf 0x14621c42883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc214424811) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x181efc5f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf617c2d853) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e43a869) (leaf 0x12789e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x15229451885) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19231442845)) (.fork (leaf 0xde1b435863) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22844c889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2b44682d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1c61ac31823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1aa2744c895) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23646b899)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15229c52829) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21d432835) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a2544681d) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3105209411021441004) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1021f43c875)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1e23a4688c9))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f23a4648a9)) (.fork (leaf 0x19222443885) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1a2334658c5)) (.fork (leaf 0xfe1e43b867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1141fb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1171bf)) (.fork (leaf 0xd219c31847) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x16e2644b887) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1921a428849) (leaf 0x3a05406805)) (.fork (leaf 0x1d62ec578ab) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe1842f84f) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1161ed)) (.fork (leaf 0x1622844888f) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1ca2d452885) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ae32463847)) (.fork (leaf 0xda1ac2682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021f43c841) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e2304588a9) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b21842c819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1f22043c877) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x10ca17) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1c62ac51883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x19a32462845)) (.fork (leaf 0x1d21e434829) (leaf 0xccd92242))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b22644b819) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fa3746689d)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1a624c29813)) (.fork (leaf 0x1da2c45688d) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x10a133) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ae34c63897)) (.fork (leaf 0x1fa2043e87b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x105145) (leaf 0x73)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1e43a855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x18a29446885) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1021fc3085f)) (.fork (leaf 0x1762dc59833) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x17e2dc59897)) (.fork (leaf 0xc21642a819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15222442809) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee19c2b837) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1c629c528a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x400608be1782c050040)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc958b240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e25c43817) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1131ab) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1021842f851) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1a626c49883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b232463889)) (.fork (leaf 0x1de1fc3786b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14624c42883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x104151) (leaf 0x19231c24847)) (.fork (leaf 0x16e2d459893) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc217c2d84f) (leaf 0x11b886))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x1f21e43a859) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ca35462885)) (.fork (leaf 0xde1ac3184b) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x10d1f7)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x116a2b)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1fe3045f8af)) (.fork (leaf 0xea1b432863) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23a4688b1)) (.fork (leaf 0x16a2744a885) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1f23646a899)) (.fork (leaf 0x1fa2043e875) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1622a444829) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b63346584b)) (.fork (leaf 0xfa1d432835) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x12e23c44887) (leaf 0x105603262))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13a25446885)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ea2d452835)) (.fork (leaf 0xae14c23817) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23c474869)) (.fork (leaf 0x13222443885) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x3943a86d0ce19832c6104a)) (.fork (leaf 0x108175) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4d88f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xde1a433863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x13225c49817) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1151d9)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xd212422809) (leaf 0x9211404805)) (.fork (leaf 0x1762b45582b) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d83f0768ea1c83305606c)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1f43d85b) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x16a2b452825) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1762744d88b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1d638c51863)) (.fork (leaf 0x1021fc30841) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1e2304588ad) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 118 [117, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b21842c849) (leaf 0x11a884))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15623c4688b) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1f21e43b875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1c629c51883) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219424829) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1422644b819) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x3205c0a813)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x101133) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x16a2644a893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1be35c69897)) (.fork (leaf 0x1021f43d875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc53887) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x108a0f) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1ba2844e895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18a29442883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1021e430859)) (.fork (leaf 0x1762dc598a3) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21642a849) (leaf 0xb0559232))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13222442809) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xee19c31827) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d45a875)) (.fork (leaf 0x16e25c49817) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021fc3783f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xd212414809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2c851) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a19424845) (leaf 0x42004)) (.fork (leaf 0x15229c51887) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b2324638c5)) (.fork (leaf 0x1da1f43682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23d46c879)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14622c42883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x1021fc2083f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf616c2981b) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x19a23445885) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1e234466851)) (.fork (leaf 0xf21d434859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x15a29451885) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1ca33462885)) (.fork (leaf 0xda1ac3182b) (leaf 0x122814))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22844c819) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1fe37c6785f)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1c628c31823)) (.fork (leaf 0x1622bc5588f) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xea1a432863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1aa2644a885) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43a86d) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1622a452829) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ea1e43a835) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ba2744681d) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f23a473869)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1141b3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xf21842c857) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15224444885) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1e43b837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1822fc588a1)) (.fork (leaf 0xee1bc33863) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x9a11406805)) (.fork (leaf 0x1762ac5188b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfe1842f81f) (leaf 0x11c888))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a626c4a893) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ce32463847)) (.fork (leaf 0xfa1b43282d) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc74879)) (.fork (leaf 0x1b62744d81b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da394718c5)) (.fork (leaf 0x1021e430841) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1e230458891) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b216424819) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x15626c4788b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1f21e43b869) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca32462885)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22844c895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1151dd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xda14426845) (leaf 0x13a2540e815)) (.fork (leaf 0x15a2944682d) (leaf 0x1706d95b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1c61ac33863) (leaf 0xc057923a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23bc768d1)) (.fork (leaf 0x13a2644a885) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7e07c)) (.fork (leaf 0x1131a7) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ea1f43c875) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3105209411822042804) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1ce38c33863)) (.fork (leaf 0x16e2cc49833) (leaf 0x158900)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 61 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x17e2dc59837)) (.fork (leaf 0xb215424819) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d638c658ab)) (.fork (leaf 0x19226444809) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x106a0b) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x400608be1782e058040)) (.fork (leaf 0xf21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d45a875)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12223c0880f)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x380400610bc16028020) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1a62cc49883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca13422805) (leaf 0x60040)) (.fork (leaf 0x1ce2a453827) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d2364648c5)) (.fork (leaf 0x1de1fc3784f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1422744d81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14621441803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x19a32c2684b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a27446885) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1ae35469853)) (.fork (leaf 0x1f22043c859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x10e1c5)) (.fork (leaf 0xf61ac3184b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x112a23)) (.fork (leaf 0x17627c4e89b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d639471863)) (.fork (leaf 0x1021fc3e861) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda19431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x13a25442815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f236464859)) (.fork (leaf 0x1fa2043e83d) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1201c02803)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1d63346584b)) (.fork (leaf 0x1ea1f43a835) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14e23c43883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x16a2944a885)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31b422bcc5908133134204cb95189d07a667381e9996e07a65d68cb8804f339c013cccd004f2ec4667400f801e009e21a80278062009e2198027883a009e21b8027882a009e671802799ca009e6668027999e009e0f4802798da009e64180279926009e65180279966009e6628027998e009e65b80279962009e65080279922009e63f802798d6009e01384099882102662a840981ea3132013cc39004f009c61d41e9886207a620a81e998b207a662d81e9989e07a662081e983d230ea007c409001f10cc007c41d001f00c4007c435001f10dc007c431001f1054007c407001f3324007cccb001f32dc007ccb3001f328c007cc93001f3204007cc83001f31d4007cc6d001f3164007cc5b001f3134007cc43001f003c22bcc25185510d621b8435886a31ba21bcc63086f0f9c6324409886610262048cb48867329c219c0031951102620e84098812329220ecc97083b0fa464c4409806210262048c948063115c018c43500633214018cc87006331d4018cc6f0063318c018c03118c91026204841d88ae3222204c41d08131024639441d8866107620e8c60886710dc219c433189510de22c8437886e30da22ccfff08b33ff461144578812115e21a8c7088131074204c40918bd1076219841d883a3122219c437086710cc61a44379ffa10de7fd8c20886b102421ac43118b9102620e84098812311a20ec433083b107461944339ff610ce7fc8c1e88631024218c4151889102620e8409881230c220ecff9083b3fdc60e4415881210562038c2e88133fdc204cff51835101e7fa84079fe63062201c4031f7510167dc840396d63eda005c00b1d4510060058ea087ff002c74f43fd80163a721fdc00b1d350fe674c800b96c23a5a004c00900172fc400543f580120fd65f7800a800f0024003cbed00150016002800797ca001a1f9c00507e72f8c00343f1800a0fc65f0800687df00241f7cbb70015000e00280039756001a000c00100072e9400143ed80020fb65d1800287d700041f5cba100050fa600083e9973e000a1f3c00107cf2e6400143e580020f965c8800287c72db41f1cb6316f90f865b583e196c22dea1efcb6307bf2db45bc43dd96c20f765b58b7687b7287c00543d9943a002a1ebca1b00150f1e50c800a878b285c00543c3942a002a1e0ca1300150efe507800a877b283400543a993ce002a1d3c9e300150e164f0800a8703277c005437f93ba002a1bdc9db00150dde4ec800a86db2754005436b93a2002a1b4c9cb00150d9e0058367938e00221b2c00b06cb2714004435780160d5e4e18008867b002c19ec9c100110cbe005832f937e0022196c00b065b26f4004432b9336001a194c997000d0c9e4ca80068647264c00343219322001a188c98f000d0c3e4c680068613262c00343079312001a180c96d000d0bce4b5800685db25a400342e192ce001a169c965000d0b164b080068587257c00342bf92ba001a15dc95b000d0ae64ab8006856b254c00342b192a2001a155c94f000d0a9e4a68006852b252c0034293800e0a4e4a480048523001c148c94700090a36003828d928a0012145c0070517250c0024289800e0a264a08004850324b400142758f7a000a137c7b7000509b6396800a84d31cac00542678e52002a131c72700150986392800a84bf1c8c00542518e3e002a126c71b001508ee385800284731c2400142378e0e000a11ac705000508ce38180028447197c00342218cba001a10fc65b000d087632c80068433195400342178ca6001a109c651000d083e3268006840b192c00141fd8c56000a0fcc629000507ae300800283d317ec00141df898600220edc4c10011071625e8008838712dc00441bf896a00220dec499001106ee24b80088373124c00441b7892200220d5c48f0011069e2468008833b12240044193890e00220c0c481001105ce23e800882e311ec004416d88f200220b5c475001105a6004816988e6002a0b3c00902cf11bc005416580120596236800a82c700240b1c46b00150586004816188d2002a0aec4370009056e21a800482b310cc0024157886200120aac4090009052e2038004828f100c0024145880200120a1c3ff000904fe1fe800482770fec002413787f20012093c3f50009047e1f98004820f0fc400240ff87de001207dc3eb000903e600280f987d2001a07bc00501ef0f9c00340ef800a03be1f2800681db0014076c3e3000d035600280d587c2001a059c3c5000102c61e18000815f0f0400040ad877e0002055c3bd000102a611c8000814f08dc00040a5846a0002051c2330001027e0b58008813b05a4004409b82ce002204cc1650011025e0b18008812b0584004409382ba0002048c15b0001023e0ac8000811b055c000408b82aa0002044c0b10009021e0578004810b02b4002408381560012040c0a9000901b6052800480cb028c0024063813e0002030c09d0001017e000805f8132000a02ec00100bb025c001405b8002016e04a800280b3000402cc0930005015e00080578122000a02ac00100ab023400140538002014e044800280a30004028c087000500f6000803d810a000a01dc05f000100ce02c80008063015c000402f80aa0002016c053000100ae0288000805300bc0004027805a0002012c02b0001008e014800080430094000401d80460002008c0210001) (ReplayFast.packedGroup 6 0x16365a7858d96a216362c6858f87c6163e286858f8fb2163e2c4858f9076163e41c858f849a163e170858f8b16163e2c78591895616462a0859189521646572859196ca16464bb859187be16464d984628b1f073c2c7c1c90b1f2e142c7cb570b1f205c2c7c6830b1f0f7c2c7c9b30b1f10a4231458d94aa2da22c5c20f102d161e5b8858796b6161e553858795ce161e5a88587949a2da22bfcb5b0aff20ec2bfc8350aff1f6c2bfc2e107bd12b65b884ad951e12b65ad84ad954e12b656f84ad95c212b62c384ad848612b65b884ad96b612b655384ad96a212b65ad84ad954e12b6256857f8b1615fa256cc0d095b2d94256c04d0959162e5268b68895b3034256cb65095b12b42c5c3770b172d6c2c5caa70b1707242c5c5890b170f8c2c5ca4d16d116265ad85898fb216263b0883a8b0f2d6c2c3caa70b0f2a3c2c3cadf0b0f2b842c3cc0d0b0f2d942c3cae90b0f2b9c2c3c5250b0f15fc2c3c42f0b0f12b42c3c04d0b0f2a3c2c3c1090b0f090c2c2c56f038d15fe286857f93ea0f8a2b7c0c50adf05ec2b7c279101514965ad852592f614964b9852587be14963ed85258d0a20e2198cb7106632a3c198cb5b06632a9c198c3310a4b15bc292c5cf0a4b2b7c292cae10a4b3034292cb650a4b2da4292ca070a4b27b4292ca050a4b14942bfcae70aff0f8c2bfc7d90aff20ec2bfc7610aff01340e4452596e214965ad852596a21496526852587c614963ec85259076149602685248af31d6c1f1456f96b615be5b8856f951e15be553856f8b9e15be570856f93f22da22b6c2fd0adb0c6c24445658f0615963c483e28ac717dc5ab451995621466554851996b6146628c8b708ac31d142b0c73507c5157e5478b268aab00fc2aac0c70211154e276855389ee2c9a0c2c18504491536116854b83ba152e0f283e08a6f050429bc2ad045d14c60268b648a5b01f45b345258ec214960e485259772072a28fc5b716e110661fa83e0881f1064207c40f07b914765b4851d94aa14764f68a848a3716d45b8450d96b614363aa850d8fb220ea285c6751015142644b8b5e8a0f3fc4800446d88da3c6a282c46d1e31140e2368f1689ff11b478a41e983d2378a278c1e91bc1139e0f48dde89cb07a46ee44e383d2376a26cc1e91bb1003e0078d7088d311a46ae44d588d2356a266c4691ab1131e2348d56898b11a46aa445988b234f2261c4591a75130622c8d38897f116469b44bd88b234d2018c0311a5512ee0188d28886b10d468644b9886a342a218c43119b112de2188cd68197032c65e44b5819632ea219c433195912ce2198caa883b107464e44b1883a326a20ac415191901fe03f8c7a895f01fc63c4437886e31a224ec43718cd115e22b8c3e8937115c61e4407880e30b224cc4071855125e7f98c16892b2db4580449396da2ae2248cb63120d123e5b687f2891b2dac28e426596d60992245cb5709170054245cb7f002d122644f8b5e890f007c5ab4483853e2d6a240c73b101511fe5478ae088fb24c423eca5b150d11ee5478ada88f32a9c56e447788ba11de09b846088eb1d6423ac75f07c511ce5b28473869a11ce1e6838e88e3090c112446f81c211be01b811488db3c44236c0011e2507a66ea81e987da375a018c43500633444018c03103d111ae074846b81d611ae5ad846b87ba11ae34e846b87e20f7a21ac431086b10d42354031886a00c60188ce08863032c218c431197d10d62188435886a330a065ccb7019732e4062c0c501972d64065c67f0197032c5ab446b99ba11ae678846b99e611ae0138cd6886310c4235c433195d10c6218846b883a327a218c415086310c4647441580fe105620a8c7c80ff31d403fcc7700f701fc03dcb5900f7190403dc07b16ad003e234800f801e357a234cd5108d30fbc6a9400f801e11a66a08d4e801f1164007c00f1a7d1166698845987d634ca007c00f08b310d422cc03108b334b422ccd2f08b3345c22ccd1908b31164234ccc108d33384234c1e908d3343c233ccfd08cf2ed467f41e983d233d222ccd1908b3345c22cccb708b32ebc65c4031886a00c60188cc6886b10d422cc433196110d621a8459883a328221ac431086b10d4648400f882a003a218c415086310c463f4415882a116621b8c6a882b105422cc45708b3101c22ccc5508b3315c22ccc4d08b3313c22ccc3f08b330ac22ccc2508b32e24613400f801e11662188459886a116601884598866116620e84599a2a11660f4845999ea1166689845999fe116667e845998fe11666488459994211666588459998e11666708459998211666618459996e116665c8459995e116664f8459991e116663e845998ea116663b8459828211663708b5883d300c40f4c41503d310dc0f4c43103d310d40f4c41d03d310cc0f4c02703d307a422cc40908b3331422ccc5508b3337c22ccc6b08b333dc22ccc7f08b3336c22ccc9108b3330422ccca1196100c60188459886632ca018c03108b310746514031886a00c60188c92886b10c421ac435190510c62188459886e31b2218c415086310c462d441588ae105620a8c4088af30e422bc3e5187510262048ce6801f003c22bc43308af107422bc03108af10d422bc43708af10c422bccf908af33ec22bcce708af009c22bccdf08af07a422bccc508af32cc22bcca308af324c22bcc8308af)) (q (ReplayFast.packedGroup 6 0x193e04a864f83860f82326ca0315b5192e0a48b588c93030c324c0b507b90e3e1c78b648c8f2d64323c6ff0c8f3004380464185ae18e618183468c6f295431bca4d07c513be27684ef89de202a14dc29b16b515e63aa85788c6b1f1c44b463196ae18c631f8631915217ba13cc0c504f309e4318c747102918be18183408c5b2964316ca5307c518ae502862b940e0722314c1750c5305dc314c17b0c532d5c313c67b1015189613d8625952e202a217c97f085f10bc5b2429985322d6a311cb570c472e3c00cc01916ad1886547858593561612304c6091e81180e3018f8a8c3718247a1460f8c123d12306c6031f19182679e860987e63cfa301cf870c070fd47c44601887a118a2c7c58f1ea917fe2c78f568bfb163c7ac45fb9ec617ee2288f648bef091c2fbc7cb03a117b612181d0883f146420fcaa7083f107c5b845e990ee2262242c007090917965b485e59266179651a85d98f9629f22e5c66b0b971a041ef42a185422d6a20fc3f3083d04d609a8b5c8b8b2d7c2e2c711112d107e222840a872b0e545b2439387262d92209c41f0827104c1ee45b7884a2d922daca050b6b281c0e545a995be16a656d85a986f616a64fc83e28b4b106c2d2c41107b9168e2a485a38ab6168e522855e8b3f2d7c09dc877113d04de5b88137826e04ee09d85b48b371c4444b459583ca165626582268b23001c2c8c4d10909163e7a8858f800a3d4a2c6cb690b1b1f2c2c6c9f114f9128e25184848b170cec5af41bf837e162e0ed822c8b0f092c2c3c2dd04fd0ef653f83bd94fa0ef61c083bd877a0f8a2c2ca45163d14c60bd853184f6202a290c9a10a43269c1ef450d951a14364d28958895b2d3c5b844ab818a12ae33a84ab8ce20cc60a4832380ea2d5a15dc007057728c415d420f96e2083e5a5820f86462d42006c303001b0bf4006c305001b0cc4006c00d041f090c107c20f095727e45b4448d83720f8223ec63f1235083e5b8820f96b6083e553820f951e083e570820f95ca083e5f4820f841e11f63a6847d8e7e11f63a5847d96ae11f6246847d8a4a11f623e84ab8fb612ae01f84ab907212ae34b810a88fb00fc23ec1c708fb12a423ecb65054f25dc153c96f07bd083e5b8820f96b6083e553820f951e083e570820f95ca083e5f4820f800e083e10782a788fa0a9e24682a78a4a0a9e25582a787be0a9e15384ad93ae12b65178b6889572fa4255ca8f09572d6c255c2c5095725bc255c83509572d94255c775095712a4255c04d09571614084448d96e21236574848d969e12364d9846288fb123423ecbe908fb2dc423ec46308fb0bfc23e448d97d2117223ecb6508fb25dc23ec96f08fb0f7c23ecae908fb26cc5a742ff87aa0bfe5b482ff945e29f2021c04305ff186c5ab42bb916e275a11dc4a90345083e5ad820f8fb6083e2c58838834701340e3400d860a003617e800d86060036198800d97a2003617f800d895a0036121800d96e20036547800d96b60036553800d8b0e00362c6800d95d20036255800d87c600361fa800d801a068e4fb81a38a82068e25481a3894a068e57281a396d2068e5b281a38a4a068e0d1820f94aa083e4bb820f9696083e1ef820f8afe083e3ed820f8ec6083e3b3820f9072083e19d820f8476083e34b820f841e0aee10c82bb8b160aee08782bb82160aee0bd82bb90220aee06082bb97060aee5ac82bb96ae0aee3a182bb8a9a0aee51c82bb8a3a0aee23e82bb8f9e0aee44a82bb96ea069631a8700801b161c006cb71001b1634006cae9001b12ac006c3e3001b2a3c006cb5b001b2a9c006c50d001b1f6c006c1a5001b003415dc17b05770aec246cae5091b2fa4246c525091b25dc246cb65091b0134246c1c7091b0424246c10b091b1ddc246c773091b0194246c835091b11ac246c48d0a4329545b4448d96e212365a5848d8882123622f848d87aa0dfe53f8b68857727b45b441a596e2069654781a596b6069655381a587be06960d181a595ca06961bb81a586fe06962bf8b4a83472dc40d1cb5b03470b140d1c2bb034720d40d1c3a7169500362c3800d96e200362c6800d95d20036255800d87c60036547800d96b60036553800d801a068e41a81a38eb6068e3b581a386fe068e0e481a395ca068e4bb8530801b2d6c006cb71001b1634006cae9001b161c006c4ab001b0f8c006c50d001b1f74006c7db001b0fd4006caed001b2a3c006caa7001b2084006c00d03472b940d1c9ed16d10036547800d96e200365ad800d954e00365f4800d8a4a00364bb800d856200365b2800d809a0036085800d82120036032800d88d60036075800d81ca0036405800d8ade003613e800d83a600362a1800d891a0036290800d801a068e0d281a38346163e04a858f8592163e0ad84628a1b2dc4286ca8f0a1b2d6c286caa70a1b20ec286c8390a1b0e9c286c75b0a1b1dac286c37f0a1b2d2c286c1cf0a1b2b94286c2e10a1b05ec286c58b0a1b0f7c286c2b1102d12ae5b884ab951e12ae5ad84ab954e12ae28684ab8fb212ae2c484ab907612ae41c84ab849a12ae2c584ab8956163e0e7858f8392163e5c2858f96ae163e40b858f8d06163e1ef858f858a163e026858f95ca163e5b2858f94062da2255c4ab0b1f12a42c7cae50b1f2d942c7c2c50b1f25dc1ef458d8b0e16365b8858d951e16365ad858d954e) (q (ReplayFast.packedGroup 6 0x3efa19fcb71067f195419fc7a5067f2d7c19fc885067d0f6e5b383db87820f6e1ed87178e561c5e3a8871780f61c5e322871796ae1c5e0bb87178e9e1c5e123822e8dc326ac59145e1953e17862c08b26859f0b3c5ae4205951e08162f08205840a1b865b486e1878e1b861e086e18cfe1b8654386e194061b865b286e197ba1b861ec86e188c61b8659386e187a61b861e586e18e5a1b863d686e1848e1b863a786e198061b8650386e180121b86370871782ea1c5e1168717845e1c5e267871780d21ffa2f0c2050bc32da42f0c3c70bc30f042f0c67f0bc32a1c2f0ca030bc32d942f0cbdd0bc30f642f0c4630bc32c9c2f0c72d0bc31eb42f0c2470bc3300c2f0ca070bc31fa42f0cb5f0bc3178438bc17b0e2f15bc38bc80b0e2f12ac38bc04d021117865b285e187a617861e585e18e9e17861e385e187b2178600485e1845a178611785e1899e178603487fe84df1f6c137c7f316b508161ed8205878208165b482058cfe08161e38205950e0816501820596ca08161e682058fe208165b382058e5a08163d68205848e08163a7820598060816137820587b2081610285e1911e17862f087178afa1c5e2df87178e4e1c5e116871784521c5e5b887178f2e1c5e5ab871782ea1c5e0bd87178eb21c5e5528717958e1c5e4cf8717934a1c5e1ef87178cda202a2f0c3c10bc30f642af437581821ee2102c247040b08141bacb5f06eb1f4c1bac5cd06eb1f541bacb2706eb17841bac3750e2f1c6438bc2350e2d1eb61e387ad87b21eb63e487ad8f8e1eb65ae87ad96be1eb63d68344830f062c0c3c18716e51ffe0e387ff839e1ffe01c87ff8e121ffe5ad87ff8caa1ffe22787ff96e61ffe0c887ff830e0f823f9cb5d0fe70c643f9c25d059d1fc637787f18dda1caa3f7c709039d1fae40887eb90261fae06287eb97fe0cc23f4c8950fd3173419d47e7831a1f9e0cf83e08cff0f4433f47e38e5a1f8e6018a868fc3133c1f044278f2a109e2138ada8dc31b845af47958b921e523efcb5b0fbf2b243efc6a510711b862e686e184861b823ebcb690faf28143cf47a58f4a2dc23e6c1830f9b01d411747c5845e1f165ce822c8ebb35cc3aec75d1ae91c9e393822c8f1b01f43c647c196d21f06503879e8f7f2e2c0a647bd96ce1ef648f87bd981224723ddc4250f73013408445ef8bde2d5a3dbcb590f6f1d540a747ad86061eb617e87ad860a1eb65b887ad96b61e96553879686eb171c1bacac70f2d0dbe5b2836f808a0dbe11f836f848a0dbe1c8836f86de0dd61ba8b728f4710dc03f47a186e60f823cfca8516d11d5e5ac875780ea1d5a3cecb710f3b2b3c5a8479796a22dc23cac42308b9143645a850c8f272dcc3c8c03903991e3e752878f91723a9a3c3c68f0f0d1e365b3878d80f61e3603a878d92421e2e4548b568f1308fc5b946bf8d7e2da23c3c4490f0f1034232478396b21e0e38d87828f0b2d643c2c4170f0b1d543c1c3dd0f0702f40a7477596b21dd65ae87758e361dd23c0cb590f032d743c0c4170f031d543bac14f0eeb0b2c3bac2d10eeb15443bac08107b91dc6230877188ba1dc620b87228d1f1a3c39647518ea21caa3b3c75508b91d8e5ae87638e361d8e1ee876384aa0b223afcb590ebf192c3afc14d0ebf034c38d468f87aa1a3e5b4868f8d7e2d92342c6850d1f1a3c1ef475b954e2d523acc07b0eb301f43954757819e192a3aac40d0eab105c38d475396a62dc23a8cb670ea32ff4492474f83ce2d723a6cb710e9b2d343a6cc0716a51cb65408b688e57247c5b34729969a2dc2380c64b0e03033c5ab432186421c0227bc4f70e5313b45924727971a08a2392c8770e4b2d74392c24b16b51c8e21e8723888a0f72390c83b16b5189e39e86268e3f0d1c44f46018b7e1802378c6f10e3f169438ec6a90e3b039c085471b823a1c6e09183dc8e172d74385c2cb0e1702241674709832e1c260c483e08d5319e4354c1090d532e9c354470784961c1e12e88148e0b23cc382c8fd16e90c8618d8b5c860f2d9c183c30706430c84492470396be1c0e388889c864b1c44325431386260c96192870396be1c0643c8b5a8de701f40a446f181b61bc605b81128dc725c4371c97907bd1b865af86e185d60cea36fca37163d043601a810d81b204321dac12f076b04d41ee402f96ce00be1da802f805e0eea36bc18f0daf06545b9429f96b60a7e14e829f853e1b5e07086d7831e2dca36ac14d16b11b4e5ab86d38bf21b4e5fc85f08da32a1c368cc0514fd1b365ad86cd84ba0a7a365cb690d9718dc365ca7f0d972a04365c9ed0d8f289c1f146c3876a2d9a35fca850d7f302c54041a183420f8235cc70116b11ac638886b196b21abe03a8148894713a4251c35509451ab62278b728d5702dc354c0c907b9156e576855b8ab62dc2350cae70d3f288c5934691940a1a4628c8ae0802f005c348cb87090d1a2e28c868b8a1e2b8200bcb57002f01b400bc087002d1a265ad8689853a1a2612e8b5c8d0f25fc32646818c6e1a06316851e8cff24dc5b34679821619e65c1810e853b0a745ad465f90ee197e5ad865f96ba197e12e829c8cbb2d6c32ec0810cbb019414e465b859a2d7232cc17708e1195e3e386578fa2195e0bb82248cab2dc432acaa70cab21dc5a8465396ce194e1e68651869a0ed21dbc3b716cd193e112864f845e) (ReplayFast.packedGroup 6 0x7a60f4886c896713c445e44b189ce22fa257c4e511bd127627188e08937203424dcdbf09b110ce6a184c4882b346c25e40cb882a032a20ec41d0969105620a8432883b126c2594415882a107224dc4b10937322c24dc4af0937314424e44978936125e24b8c289067156c5ae471f80fa20ca1a1c71f06851e0620687808f0b10343c248578506215a42fc74910bd053e0a78b58877b0ef45b44537976614da380c6450e01213e338884e90c328dc43045d98bb22da2251c0070945247e5018b688a1b0fc4286465f8642197a1fbc3f107ed116657684588da31b445b4489f913e2d7a311c623090d10e6002843885a30b445ae42cb85962d72163c2c716b90a5e14b8b5a8b6316c45b8489d913a2d7a48eca8716d1226e44d8b5e87230e445b2491b96962dc237fc6ff16b1006e00d8b56906b20d45ad483d907a2d6a41dc83b16b520de41b8b5a8df71bec5ac463387ce18ca48cc00914411cbe1f7872e8cc3000c330446b81ba11aa48bc3f513d518161f2860482bf0fac0af440b87e6102a2d9c5b316e10b261648b5c8b5f16bc5b845b98b722dc248ac92116cd244e4928b6691df23bc5b245f1800e275a249c5f116ad0fa628c849281430fa40504345868a2d7a1a1c34316bd0cee19d8b5e86830d045af46fd8dfa2d6237cc6f916b117e62fc8b568beb17d45ab414d829a2d62488c14f16b105460a88b5887730ee45b3490787e20fda1ddc3bb16cd005600a8b5691cf239c5b248eb91d62d92472c8e516c90f465b483d187a2241e1e6890794fa241e4fd8b64920b27e4570490394ae2dd247ec91b16cd23e606388f980820422479c55b16b923c606d88f181ce0f72476c3f112b123a617e8b5c91c7296c471ca5d16e91d065048a7c87db1be41f6c6b907db0a541f6c3110e8108f61f6823c880f101c629480d901a37a2470c80d1bd5237e4068dec91bb38e471e48d59c7238fa469ce391c7523467308e64919f398473348cb9cc2398a182c3051ce923261828e76918b0c14739480990123cda460cf5b1eb920064008f828fff1ffc7c947f18fe23e6a38bc7171f811f563ea8fc88fd31fa47ec48bf901a37ba45ec80d1be122ee71c8e40916338e472148ab9c723912452ce611cd122867308e6a913339847364897860a39e2448c3051cf5220e4048f389103202479d487f9eb63d7a43ecf5b1ec121e64008f8490e31ffc7ca486f8fe23e72436c80d1be521ae1828e7c90d31fa47ed4031806235ba433c7171f8521963ea8fca801f003c6c444518f2e11462288b5489bb127c26ec197039d136e26d84dd89ba0f82431ca3910c728d4431c52d044d218651c8861946a2186296822490bf22bc42fca3313ad21762eb885d8ba62dd242dc04d10b7013c472485980fa2166269822490af2d7442bc0e710af0a1c166c71b059921565ac88558246053a429cb6910a724e422e485196d2214651b88518f8e29f2427c0c5109f19ec427c109109b00fc5ab484b8e7a212e39d884b96ae212e03a818490931d2c424c73907c5211e5038b68908b02fc08445d9940a1762421caa715c1210612188418aea21062b58841868e21060068b5c907329f45b4470196b21c0603d87018c861c02419c07b10672084419c6b91067268c3a0483193461a122f9c9ab0be5208603d882180fa1be240cc7d916b5203e06683dc8e8308841ef466782860f722f9ca351655167639e859d8e7616763a0859d96ae167603a822689772a6c405449996e212662a48b5c88d31f6c33344598a3211662ce8b5288af03040844437817a0f72204cb67081301e4329439f8e7e0e7e3988636873317cc5ab430d861a0e664428b5a83530e640d4c39f16e5007e5ab801f8352007e0d9801e80ff281403fca0700ff090c0e34027804e33b2007c00f006311a4018c03100ff35046a6402780fe009e0138409896e33ba03fc40900ff101c03fcc5300ff10dc03fc07f08af105422bc41d08af10cc22bc0cb08af009c669440788ae101e2038459892e116660a84599826116624c8459984a11665c08c2680631164018c031097712e425dccff097733f425dc4bb101f345c407cbb51a3120366f2880d848e379a182cb5d060b2034182cb5f060b39c4182c3051cdd2036738880d864239ba404cf3310130fc479a48019efe20060038f808fff3e443ffcb690fff281c7c747f19f2e1fc60048f988fd32d743f4cfd70fd3156c7ea47d59f8a1f5628c8fc68ccb19941ef414996b205260a6814982921f565d487d48fbb2da43eeca03150d1f5622e87d588c21f5623b87d581fe1da60ad83dc83371da45ba4191833606460c88b728fa73a943e9c8ab1d4d1f2606f87c981c22dca3dccaaf15bd1eb65ac87ad81f21eb607b87ad81da1eb616f87828e3b00fc38e47a596b61e960a387a5828a0a5a333c66710211c6641c8b5a8dc30f74370c1450a850f6e01f83db8cf20f6e0a386a887b300141ef43c78fba0f1e12e8b5a87833fa47f54205878208161ec8205840a0f1e1e383db96b20f6e17d83db951e2c9a1e3c205078f0f1c1edcb6907b70f041edc67f07b72a1c1edc3d907b70f6c370c6e10e332d9c38cc3cd0e33280c5b243db85ca2d72102c3c7040b0f04102cb69040b19fc102c72d040b2a1c102c20507b72d641edca0307b72d941edc3cd07b72d9c1edc3db13551c5e7de8717952e)))) (q (q (ReplayFast.packedGroup 6 0x223c390c9250e431fec390cacb0e4124964478925924224965ad89258e2224965ac892591e624964938925904a24965ae8925924a2b92493c5c9124f2d6c493c0c5124f1c84493c811124f2a9c493c0bd124f034c493cb71124f151c484461f8712187e5b4861f82f6187e3d4861f848e187e0df861f911e187e30f89278d4a249e4be892796ca249e49089278fce248a492c549124b29cc32a4923848e248e2fb8923972e073a490cb5b124320d4490caa70931187e1c4861f96d2187e0bd861f8f52187e123861f837e187a353cb710d4f1954353ca7308f1187e123861f911e187e0bd861f8206187e353861f8bee187e0e3861f908e187e0d3861f95b6187e1f0861f8ff6187e0c6883c87132da41c4c7c307131c441c4cb59071305ec1c4c7a90713091c1c4c85907132d9c1c4c1bf0713223c1c4c0c507131c541c4c70f071323cc1c4c70907130e2430fc5c90c3f16fc30fc5690c3f2dc430fc22d0c3f089430fc07b0c3f01d430fcb570c3f1ce430fc74b0c3f18dc30fc7970c3f2a8c30fcaa50c3f212430fc74f0c3f246430fc8f70c3f1c1430fc6070c3f158c30fc5d10c3f0f7c30fc97b0c3f2a5430fcadb0c3f211c0e7438982f60e263d48389848e0e260df83898e120e260828389871211721c6c22307bd0e2e05d838b81a20f721c4cb6907131f441c4c17b071307441c4c1cf0713211c1c4c38907172d941c5c7d1071719fc1c5c17b071725f41c5c61f07170e2c1c6c38d0399187e0bd861f91ca187e30f85f692131c8c44cc40f08c5219e76a8eee90bf3b54775480d9d563af21fcc3f91d8510567558ec2860b0c1420a44bd897a105224ec49d10cd20267058866896b127425a48019c1612d224dc49b1bf51fae6c78da88c1f183c6d747a39b1e36ba38bcd671af110ce6b38d7e883b107421943fb91320fe61fc83fb87f60c161828717901a1276404849d9002127624e861b8f46183e2038716898f1fac5ac44078c36101e3078407880e131a25fc9fb10bd053e388814e880f10c425f40cb880e032a25bc407096d009e203802691bb101c46e4899880e22621fcc40707f10fee20383fa860b101c182480d880e2032404c407101120062038800893b101c24e47a3880e1e8a38bc4070e2d186e203861a8c1f101c30744c7880e131a25fc407097d182620386088863101c218488d911a2b12470c9bb130d237e53589088f3729ac3cd476f94d61dba3facabf157911565838b04886b2c1c3fa413d88aa04f2079c45501e5009e013843491bb009c68344b7896e2372304c6091a05032e0658d0291bb032c6844431819610c245ec8bd1fc921a64348fe291ab22f47f144039f5e100a462cfad080517fe2ff8fa48b1f163c46248bb91762312469c58f1ed911b677d846c91633bec45848d19df222c2467cecf1dc5232e7668ee2912f3b3c772400b80163ad243ec8971d69139643e84e4912321f4448487990f22242464ce051c3518367028e1c83d336ec0f4400f801e3682261c00f1b3d12e625c84c2886b10d430646098c1233aa065c0cb19d522fe7f38fea892f309424b4603984a180a2fec5fd1f4513c627888be918b13c47b748c189e23da2273c4e71ecd22fe2738f6a8197032c66940278196009a304c0cb0c1121a67e98868917b3f4443447e99f9e1fa2201cfb5080510167d984048bff3ddc2ff458f9e56163a45dcf290b1d11b6787846c91633c3423645059e161412455cf090a09140e7838502914b3c1428144ff9e0613fa450cf0109fd226644c8ebe87f30fe4756489987f23aa2005ce950015225e749800a88033a3c20043ff9d160ffa1fece8907f90fee44b83fa882b3a141fd43f9882a0fe244bc4151d0d139672f84e49123397427244e39cb6138a441ce5909c5136672b84d89103395426c44c59ca6131243fce5109890c1643f8304897b39341824415882a12f243fc4151c9d21f671b88aa90f338d445548719c6622c2437ce31116121b671788ba90d738b445d48679c562352432ce2911a9203640688dc896b389446e4415882a12d2406ce27082b105470448099c1a105620a8df8900310546fe41e99ba607a2259cdcf09651ffe6e684b28963372c25847f19b9212c2257cdc7095d1f566e284ae893b1f5424e449b9b82127220ac41509351f566e18415882a369a3d1cdab082b10546c647179b22105620a8d768c3735ec20ac4151ac9183e20a8d6889ab352c26a44cd9a921332263c60f098d10ce6a284c6882b1054219460f882a351a261cd270985183669284c28983348426044bf8c1a12fa20ecd1d097d105620e84148c1b347c20ec41d1a0110c620e8d04804f10c401344b7896e009a20ecce9083b10746684609883a3352203c4070f45141e7f78506892f304c24b4603982a125a201c40310c9101620287d48807100c4334405880a1c5a2ffc5ff10dd17f62fe87f08bff17fc43845fd8bfa1ffa2ffc5ff0c1917f62fe86028bff3df443c45fd9ef620022c7c58f10f913c6278887e89cf139c460458f8c1217f2278c4f10bfd139e273858e8c1318247a744f189e23d32273c4e71e951826404860e89e313c430d44e789ce1822404cf31110113c6797888289cf3cb440443f99d060fe2272c89910d5138e450889089b3229444b44c5919e2322182c8d1060912f646284bd9c96232a25ace2311a5) (q (ReplayFast.packedGroup 6 0x25760f3895d80ea25765ab895d8e722576424895d8c6e257648c895d92161cb24a1cb71128717344a1c59f12872d6c4a1cb5d128715b44a1c709128715a44a1c17b12872d644a1c8f3128709144a1c23f128724fc4a1c22712871e044a1c259128701a44a1ca4d12871e7c4a1c7c112871a3c4a1cac71287250c4aec46512bb1d4c4aec03912b711344adc45316e525562e689558b3e25565ad895596ba25562b6895595be255628c8955926e255636684c6926f09c424141058e2204165ac810597ea041247dcee911f723ec77348d19d96234676388d191a224da082c10512ab030c4aac0b512131c8c231441982f610663888419921210665b8841996d210664aa8419951e106620c895b8856256e4be895b88ba256e5b2895b879a256e5b38a3492b327b4238caa315c1106626b84198f6210660bd841996b2106656d84198a8e106653b841989321066238841892131c44484cbf512132da4484c90912b310ac4acc97d12b311744accb6512b30f344accb6714692426547890996b22426326890995b624265b2890993da242624c89588a8b135c2a2c7b10a8b05ec2a2cb590a8b25142a2c3430a8b2d6c2a2cb5d0a8b15b42a2c94f0a8b2d9c2a2ca250a8b09642a2c93f0a8b13742a6430796d20c1e4ad83078b920c1e18385458a8a2426215890992fa242622e890996ca24261e6890996ce28d22a2cb690a8b1c442a2cb590a8b0c1c2a2c4d70a8b256c2a2ca8f0a8b1ec42a2c17b0a8b1514484cb711213151c484c49912130894484c2431213091c20c454793da151e5518ae48a8b17242a2c7110a8b2d642a2c5470a8b1514484c95d12132d94484ca0312131684484c8e512131854484cb57121302ec484c0d1121125765ac895d8b922576547895d86d625760bd895d884625763ca895d92b22576231895d8796257633f895d87a62576034895d89322576227895d86ca25761fa895d93da25761f0895d95ca25761de895d830e248a4adc30712b705ec4adc71112b7256c4aec42b12bb25f44aecb6512bb2da44aec95512bb11744aec3cd12bb2d9c51a408181022576032829692b70c1c4adc17b12b71c444adcb5912b72da44adc95512b72a3c4adc64d12b72b7c4adcadb12b72d944adc37b12b7256424cc075093301f424c4959829225661e6895996ce28d24aac4d712ab1ec44aacb5912ab23cc4aac5bf12ab17344aacb7112ab10644aac88f12ab091c4aaca7112ab1e5c4aac22512ab21644aacaa312ab01d424ccb6709332d5c24cca251091106626b84198f6210665ac84198b3e10665ad8419928a10665ae84198ada10664a7841996ce1066512841984b2106649f8419844a10662a6841980ea10661fa849884b32d7412cc22704b301d412cc14104b32d5c12cc2d104b3212412cc2590831253e5ac894f80fa253e42c894f927e089a4a4c97d12932b644a4cb6512930f5441c43078d6e0c1a4a3cb59128f29344a3c637128f21244a3c251128f2d5c4a3c0cf098d24de76f89379db624de77a89379de224de45588d3914a234e79288d39e46234e4698937918224de7ba85fe904b2d74412c56d104b2da4412c0c5104b1ce4412c74b104b1d0c412c637104b089c412c79f104b0504412cad3104b0b44412c24b104b0f1c40845a192922d6224cc84916ad0d0e43b8498860f0c1c1a1c17b06871c441a1cb690687251c1a1c825068717241a1c94b06872d941a1c42306871e541a1c4a90687118c1a1c67f06871a3c1a1c83906870ddc1a1c36906872b3c1a1c921068724a41a1cb5b068724dc1a1c3430b43073c2d0c5a1129f16244a74937912624da412c82512ab211c4aacadb151d20960bd8825928e2096183882592a620964908825904a1fbe3f78b5a904b0c1c412c955104b05ec412c947104b254c412c921104b20940e74921801224862b081be904b1c24412c7e7104b2484412c82512b320ec4accaa712b32dc44acc54916b9255e5278848904b1fec412c82515bd25561838955928e25560bd89559126255649b8955928a25565ad89558e12073a4a9cb6912a727b44a9c79f12a70e0456e495196ce254647989518e0a254648a8951925e25465ba895183fa25465ae8951923225462a4894f8c6e2dc24a6c1d507c1251e183894782f6251e38889478486251e49b894796b6251e4a289478e12251e4a3894d8b9225364a5894d96ca2536254894d8206072a4a5cb6912972d644a5ca03129720e44a4c67f129324cc4a4c52d0291251e4a38949908e252656d8a8e928f0c1c4a3c243128f24dc4a3c945128f2d6c4a3c709128f05ec4a3c103039525162a78b5c928705ec0e5494196d2250650189418d7e250659e8adc927f07cc49fc2c1029924f65b2893d8f0224f6232893d871e24f61c8893d823e24f60a187749277047c1ee49378b3e126249ac7af044924b643d8498864708b4191c23106471d0c19141b7836e0f82495c103038d24a638481ce924f23f4493c915124f0a54493c30907bd187e0228b5687131854472430796d20c1e388830796b20c1e0bd83078f520c1e123830790b20c1e447830791e60c1e1c483078c3e0c1e2e48307924e0c1e215830795a20c1e22e83078a4a0c1e33f8307860e24a65ae89298a9212b2493c17b124f1ea4493c247124f06fc493c721124f1f9c493c10303a1249649988e48e43) (ReplayFast.packedGroup 6 0x1c865b3872192221c8632687218b521c865b28721944a1c86353872196e21c8631b87218d1e1c863b38b5c8d4f15245ae46a380722dca20cc8cd0833230c5ba440d8e221036488840d82f610362b4840d96d2103620684198f8e10663e88419845a10661608b5c881b16fc206cb71081b1734206c711081b1c54206c70f081b1224206c59f081b24b4206c945081b2d6c206c709081b2d74206c6b108190d4e1a983dc881b2d64206c911081b0474206c2c1081b0af4206c5cd081b16fc206cb71081b167c206cb5b081b1224206c31b081b2da4206c569081b159c206c15d081b192c206c17b081b2d5c206c739081b1d2c206c743081b18dc206c94f081b08b4206cb67081b0c1c206c72d081b1afc206c51d081b1e7c206c67f081b2d94206c3e3081b1edc206c465081b103420cc7a507b910365ab840d847e10365b3840d96b21036325840d80e210365b8840d8e96103639c840d8c6e103633a840d82f61036488840d857a103613f840d824a103608c840d8056103603d840d91e610361f8840d920e103645c840d88321036263840d881a1a8e35986a3959a1a8e4b986a38ac61a8e3a986a3844615164d983de88332dc420ccb5708331d2c20cc739083318dc20cc675083323cc20cc7fb08332b1c20cc753083326cc20cc9b50833113420cc3df08332dcc20cc3e50833254420cc56308331a8c330440d95be1036263840d8a321b32183cb69060f303c183c499060f27b41bf42599406096656e82598b7e09665b882598812096655186c6820b0114082c40d020b2da4082c10504b32dc412cc63704b31b2c12cc67f04b3117412cc46504b315a412cc14304b3194c12cca3b04b324cc12cc7c1072104165fa8908810305ec040c71101032d64040c8f301030c1c040c36d01030204082c5c9020b2da4082c10504b3096420cc7a90833091c20cc859083306fc20ccb670833151420ccb65083312a420cc4190d4f24a4353cb5b0d4f2dc4353cad70d4f1d3c19f454596b21516454854596ae15165c58545829a1516117854585822d7220cc17b0833096420cc7a90833091c20cc1bf08330c1c20cc08108332da420cc10508330db420cc4a9083324a420ccb5b08332dc420cc5c9083323cc20cc72108330cfc20cc24d0c6d096604082598b920966388825984b21066215841988ba10660828419860e10665b4841986da10664a4841996e2106647984198a8a1066547841995a210663a7879684b31c4412cc30704b3020412ccb6904b3041412cc5c904b30db412cc25908332d9420cc94b083305ec20ccb5908331ec420cc4d70833151420cc4890833090c20cc8590833089420ccb67083301d43c5425996e209663ca82598cfe096612c84198d1e106641c841995aa1d3a12ccb7104b305ec12ccb5904b31ec412cc4d704b3151412cc48904b32a3c12cc54704b3090c12cc499044904162a48b5c81ff090c1a34081860e02061b6808182f60206388808196b202064798081883202065b48081820a02065b88081810203fe21580ff92fa03fe5b280ff84b203fe3d480ff911e03fe12380ff837e03fe42c80ff96ce03fe35380ff8ad203fe22e80ff8cfe03fe3c380ff8c6e03fe3a780ff87de03fe12880ff81fe1f7e3ef87ef832e0f823c3c7970f0f2b3448e474f94aa251a353cb710d4f0db4353c3230d4f0894353c0750d4f2d5c353c7390d4f18dc353c7970d4f2b34353caa30d4f2474353c8490d4f242c353c74f12310966215825996e209661b682598a3a096612c86a788ba1a9e33f86a78d1e1a9e41c86a795a6251a12ccb7104b30db412cc17b04b32d6412cc56904b3173412cc59f04b32d6c12cc94504b31c2412ccb5d04b315b412cc6a704b318dc12cca4d04b31cd412cc0ff04b324fc12c46a796ba1a9e2a886a796e21a9e28e86a796b21a9e47986a78f3e1a9e39686a7959a1a9e3a986a78f0e1a9e1c586a796ae1a9e3a186a790921a9e41286a7929e1a9e3a786a796ce1a9e485891881030414040cb7101030c1c040c419010305ec040c71101032d64040c0810d4f2d94353c6a70fdf1ea43f7c2470fdf21643f7cb670fdf22a43f7cb570fdf2e2c3f7c14d0fdf08bc3f7c2c116b91a9e4a584098b9a10264a0848881030414040cb6901030c1c040c41901030db4040c17b01031c44040c8f301031024040c0810d4f1ea4353c2470d4f1a9c3f7c1bf0fdf2d6c3f7c70912451e9e0ac83dc81ff05ec07fc3ef01ff1ce407fc3e101ff2d5c07fc4a101ff01140e6408196e2020604080ff891203fe12180ff951e03fe0bd80ff95be03fe56d80ff8a8e03fe55380ff908e03fe49087ee81032514040c34301032d6c040cb5d01031c24040c551010315b4040ca8f01032b7c040c5470103251c040c51901031a3c040c08101ff117407fc47701ff03fc1ee4409820a10265b48409860e102620c840982f61026388840991e6102620487a78f521e9e12387a78d4e1e9e0df87a796b61e9e3848922881315a4204cb7108130db4204c8f30813254c204c9450813250c204c74308131cd4204c7a708131584204cb5708131b2c204c63708132464204c90b0811250e5b889438b9a250e2cf894396b6250e384894392aa250e5ae894392a6250e2b4894386da250e0bd894396b2250e4798943929e250e5b3894392862576191895d844a))) (q (ReplayFast.packedGroup 6 0xc8e5b38323916e0c8e13183238c6e0c8e3eb8307981e0dfa159c79516c906fe38881bf860e2d62040c711010302040dfcb59037f06fc159c5c905671cf4159cb57056701d4159c14905670acc191c4d706471764191c67f16d10ace5ac82b390960ace2ce82b3927e2d720dfc081037f1cf40dfcb57037f1c440dfcb59037f01d40dfc73f037f1cc40dfc1bf05670524159cb6905672814159c7cb056719fc159c74f151d06fe5ac81bf8ad206fe42581bf8b3a06fe49f8b5c81032da4040c081037f06fc159c4a5056713a4159c5c9056705ec159c71105672d64159c4cf05671214159c2b306472d5c191c4a306470d7c191c07506472d94191cb670647195c191ca0306471684191ca3510710ace04082b382f60ace0df82b3894a0ace27482b3899e0ace24282b396d20ace38882b386460ace33f82b385660d865b38361879a0d861b0838996ca0e26501838992fa0e22159c0810567001c159c1bf05672da4159c5c9056713a4159c4a5056723cc159ca3505670644159c2b3089b108c226c477089b16642a143238b920c8e5ac83238f2a0c8e0a48323832214b2183c40d060f01d4183c2c1044d0ace5b882b38e720ace0c882b38c6e0ace3ca82b38cfe0ace34782b3923a0ace447879c837f02040dfc007037f1c440dfcb59037f2da40dfc499037f06fc159c74305671cd4159cb57056701d4159c7c7056506fe5ae81bf8e2206fe5ac81bf893206fe5b481bf82f606fe0df830790b20c1e5b3830781020c1e2678307844a0c1e03a830796ae0c1e0c8830788ee0c1e0ac8307894e0c1e39c830780e20c1e1918307805a0c1e5478307800e0c1e47983078a920c1e1608307855e0c1e0eb830796e20c1e0a783078c6e0c1e32a830796b60c1e183844d911e1136394844d889a114e229865d92b6197636b879088ef118c23bcbdd08c10c1e5ac830780ea0c1e5ab83078e720c1e31b8307860e11de347847788ba11de23b865d8856197620b865d95be19761ee865d8a32197224ccb690933020424cc00709331c4424ccb59093316fc24ccb7109331264358c7430d631cd4358c7c70d631b2c358cb570d630964358c67f0d631034358cb5d0d632d94358c7550d630114358c4a70d630d541c7449996ba1266388849996b212660bd8499837e126642c849996ce12662b48499844a126603a849996ae1266040849996d212660c88499894e12661168499858212660a7849982f624aa0dfc1bf16b90ace20682b382ba0ace38882b396b20ace19282b382920ace03682b381a20ace1c582b38cfe0ace08282b396ca0ace50182b392fa0ace1de8adc837f2da40dfc7d1037f02040dfc007037f1c440dfcb59037f15240dfcb71037f06fc159c49905671d0c159c73505671b2c159cb57056719fc159c40d05671174159c14905670b04159c2b30d631e04358c0770d632d94353c93316cd12660df84998a9212665b8849996d212663e8849981021266003849982f61266388849996b2126626784998486126649f8499929e12662cf8499844e12665b3849996b6126603a84998ada12665ab84998e7212660c884998c6e12663c08499860e1266347845c837f15240dfcb71037f2da40dfc7d1037f02040dfc007037f05ec0dfc711037f159c0dfc569037f17340dfc59f037f2d6c0dfc56d037f06fc24cc74309331cd424ccb570933096424ccb650933129c24cc355090909664be8258881b1c44206cb59081b1efc0a741bf8a9206fe5b881bf800e06fe0bd81bf96b206fe4a781bf848a06fe11f81bf927e06fe5b381bf844e06fe03a81bf80d206fe5ab81bf8e7206fe0c881bf8c6e06fe25381bf8f0206fe18381bf890a06fe34781bf8d7e06fe1a881bf88ca06fe3ba81bf888e06fe22181bf828606fe5b981bf80720e42040c081037f06fc206c743081b1ac45ab433f8c6e1cb20dfcb69037f06fc19fc711067f020419fc911067f192c19fc17b067f1ac419fcb57067f1ce419fc74b067f0cfc206c67f081b103424ccb5d093323cc24cc54909330b0424ccb71093308b424cc6370933135c24cc72d0933247424cc88f09332b3c3cb440d8e2210365ac840d80fa10365b3840d848e10365ae840d8a9210365b8840d8c6e10363968a34867f172419fc42908b9045e0468117822e22620dfc081037f06fc19fc743067f1ac45ab41bf96d206fe04081bf881a06fe38881bf96b206fe48881bf8c9606fe01581bf82f606fe35881bf80fa06fe03881bf96ae06fe5b381bf893206fe0df833f867e1a9e353876783221d9e1e5876797ba1d9e2318767811a1d9e0c3892283232d940c8c97d03211c8655683e28d4f1c44353c0810d4f1034353cb690d4f1ac4353cb570d4f2d64353c9110d4f192c353c07d0d4f2d9c353c45d0d4f10ac353c1910d4f1d545ae419196ca064645481919406064630a8924830f061c0c8c19107c10cfe3a5833f8e720cfe325833f82f60cfe0df833f96b20cfe03e833f96ce0cfe479833f8d4e0cfe5b8833f8c6e0cfe19f8721860e1c863e0872196b61c8638481ce8d4f15245ae44998d6212665ab84998e96126639c8499881a1266388849996b212663258499848e126654784998e421266215849988ba126633f84998e9e12664f6849989321a9e34786a78c6e1a9e5b886a68e9f0ef4570472196b21c86325872180fa) (q (ReplayFast.packedGroup 6 0x9661f7825984ce09662cc82598f6a096631d825983fa09661b7825987960966347825996e609661f288e283fb25f420440138102004e5b480138b9a004e0fd80138f8e004e2a4801396e2004e2cf801396b6004e33a80138e0e004e388801396b2004e24480138636004e49680138ace004e2a780138e2a004e387801391e6004e0fe80138582004e009825980f6096603a825980fa09660a0825996ce09662d08259947609660c88259857609664058259902a096628e82598f6a09663aa8259952a096613382598aca096619f82598c6e096633f8259925e09663cf82598f8209662328259871209665ba8259958e09662e882598ea6018e4da854480271c44009c5cd00272da4009c7c70027167c009cb5b00271224009c31b002719d4009c707002707f4009c71500271c3c009c3250027004c031c06304b32d9412cc2590647001c191ca93097d018e388806396b2018e192806396d2018e2e680638f8e018e2cf806396b6018e33a80638e0e018e24480638636018e13c80639476018e15d8063867e018e12c80638c6e018e33f80638f82018e026893c802719d4009c5cd0027167c009cb5b00271224009c31b00272da4009c06300272d94009c191002725f4009c6150027280c009c40900272b74009c7b300272cf4009c6d1002719fc009c93100271b0c009c85d0027004c2fc406387de018e5ac80638232018e090806396b6018e38380638eaa018e2cc806384f2018e51d80638c86018e03183238f6a0c8e3ab832384ce205213cc75504f32d6c13ccb6704f30f3413cc46504f31b0c13cc11f04f30d2c13cc71b04f31c243d2406396b6018e38380639476018e32180638f6a018e133806384d2018e40a806384f2018e1c480638646018e11880638796018e03186d686471d7c191c93705a7055415041fd829a07f610082d083f71c440fdcb5903f707ec0fecb5703fb01d41b041fb8e2207ee5ac81fb895607ee2a481fb96e207ee5b481fb8ace07ee2a781fb810207ee38a81fb8e1e07ee47981fb86c207ee03d81fb80ea07ee03881fb80d207ee03e81fb96ce07ee0c881fb857607ee19181fb911e07ee3e881fb8f8607ee0fd81fd858207f60a081fd8eaa07f611681fd82de07f60ba81fd82f207f640581fd902a07f61f081fd952a07f622981fd87ea07f631b81fd87c607f632a81fd8e5207f63cb81fd944a07f65ad81fd85a607f656381fd86e207f648e81fd844607f633f81fd87be07f64d9846483f71f0c0fdc7d103f7223c0fdc71103f72d640fdc07d03f72d9c0fdc2bb03f706440fdc06903f701c40fdc07503f701ec0fdc4ab03f72dc40fdc71503f71c3c0fdc14f03f711340fdc63703f719540fdc72903f71e5c0fdcb5b03f70b4c0fdcaa303f70f8c0fdca2503f70dc40fdc1fb03fb08b40fec1e703fb24640fec8f703fb1c140fec60703fb17440fec5ef03fb22d41ef41fb96b607ee38381fb8ade07ee0ba81fb83f607f654a81fd902a07f611181fd87be07f647b81fd923207f21b8ca2506e31b4c1b8c49306e317e41b8c8b906e3013c1b8c60706e31c141b8c91906e3079c1b8c20506e308b41b8c16f06e305e41b8c59906e30f841b8c38906e30e541b8c78106e30dc41bcc37909470c54251c31716e511363e1844d911e11365b8844d8e2a1136387844d889a128e13684a38bae128e2ed84a38ba6128e42e84a3902e128e47184a3952a128e39484a38f2e128e16984a393620f7a226c711089b2d64226c075089b01ec226c6b50bf10c8e040832396d20c8e388832396b20c8e2a4832396e20c8e2558323864611361b0844d80fa11365b3844d857611360c8844d80ea113603d844d8b9a11362b3844d8a9e1136479844d889a128e2cf84a38912128e16084a3857a128e0a084a38eaa128e49684a38b42128e40a84a388a6128e251859d83fa167635a85f883fb088c0fec1fd0b3b123c2cec7990b3b1e6c3fb445387de114e2cc845384da114e24984538bf2114e2ce84539172114e0bc8453920e114a2d0c17504fd16762cc859d892616762fc859d91721676483859d890a114e229859d8f421c6a2ccc4a70b3312841f0438989260e2645c83888ad33ea42b4ca5f1f4d11360a7844d810211365b4844d8e2211365ac844d80fa11365b3844d857611360c8844d80ea113603d844d895611362e6844d8ace11362a4844d96e211362a8844d8a9e113638a844d8e1e1136479844d8b3e1136244844d96b61136496844d86361136383844d85a211360fd844d83e611360f3844d83ba11362268569894615a613685698bae15a62ed85698ba615a642e8569902a15a640b856991c615a6497856981a615a63c18569952a15a61bf856987e615a61ef8569958e15a64d8875289472da4251c71509471c3c251c6370947128c2b4c33f0ad30dfc2b4ca250ad327b41f144a396d2128e31b84a3981e128e28e84a387c6128e48c84a39216128e38284a38c0e17ba226c493089b17e4226c8b9089b013c226c44d09330f8424cc709093312840e64453809e114e30a8392889b129c24242bb95260aee4fc82ba87131b4c1c4c5f90713013c1c7432396d20c8e5ac83238c260c8e3e58323940a0c8e3bf832386c20c8e03a832286c305341b0c2c106c3089c1b0cbb904510c8e5b48323940a0c8e03d832380fa0c8e2f783238bf2) (ReplayFast.packedGroup 6 0x71a492c76107c5248645488fc921710941ba41a981c206a606f81a9835223c2480cfa91203136c7d348f789960f8247acb5f11eb090c47ac34511eb00345ae48e3946a238e51c88e396ce238e11288e380f2238e41088cd8cf62d5a461c10f118722d445bc68716c922d608788b59726044a44cc5db0cc1212e5ae884b87be212e125884b8d8a196a412c6cf104b1b141ef43318cda0cc23d9cb5d0f67094c3d9c1dd059d1af635e87b28fdf0f3423247df918a23523e8c6e111891efe75287bf869e3a9a3dbcda50f6f079c6d147b38d822dd23d4c34d0f5301e400a47a5940a2da23d0c0c716ad1e763668b5c8f372d643cdc71b122112ae255879b8ce22d623ccc7250f332d743ccc31b09051e460bc879182de1e4638487918b3207223c4c34b09091e16062848688e7011423946d1940a1b422d8cb710b630c4c2d847838d121e0e32f878386262dc2032c0650f0705541ee47818cde2d5a270cfa909c33e9c270c4e109bf137c5b94775989a1dd60278c4e8ecf37d43b3c3c71bed175e77485d79dce175e2eb876791ea2dd2370cfa90dc318b47d346d1908e1b4650186d1838e1b460268b648d6335d4358c1991ae5199e0ba866782f6199e0bb86679016199e33a8b568ccb2d5c332c07b0ccb01f4332c5ef0ccb22e45b3465d89f20d461a8848486e72d941b9c39106e70e3c1b9c373127511360f1844c8ca319fc41c45d396ce174e03c85d28c7733fc31dc12519f9175e77485d792023b9a2e9c65116cd16765b8859d954e167632a859d94e62b822b3c5d511c5151639b85458e9218da183c3070f3d128e33f84a3879a128e41c84a394062d9223cca0308f1114e1308834889b01a41134423940a108e423842382ea108e36b84238b6a108e0e7842380721e22206c18703990e665ab8399873210365fe85f888131194204c391081305643334395954e1c621c4c68507132abc38c437b80f624d21bcc8a911c90dc64f9837193fe0f8a1b7caa716b50d8633b8664864b0d0c24441fd81a61b820a7ca93029f27fc0a7c8a70be1004e0098572810318dc48e40138e22004e5ac801383fa004e5b48013802602065ab808180ea195a009c71100272d64009c01301031724040c1fd010302040a7cb69029f1f1c0a7c4ab029f13bc0a7c7d1029f2a3c0a7cb59029f12ac0a7c80b029f205c0a7c175029f2f240a7c225029f09fc0a7c14f064b02f4192c0d3064b2d94192c423064b11dc192c4a9064b056437041fd810207f638881fd864a07f65ab81fd951e07f2192cb69064b1c44192cb59064b004c192c5c9064b0204192c4ab064b0c941b0cb6506c30d841b7ca3712950d86388836196b20d86009836181020d862558361864a0d865b283618c2a0d86082836186c22d72192c4ef064b1724192c423064b11dc192c4a9064b0564192ca8f064b202c192c817064b05d4192cbc9064b09fc192c543064b02f4192c0d3064b05141ee4323944a0f8a14bcf63052f018c7b2410580f6041603e810580ea0412009c01316b909e60ba8224837f2b6c0dfc37b15bd053e03d814f8c2a053e33a814f96b2053e0fe814f80fa04162f7810591522d9a009c1bf0027004c082c7c716d1004e0df80138e22004e5ac80138026041654781058aa204162a48105810204164798105895604160fe8105848e04164058105902e04165ab810584ae04165b48105857a04165b2810586c204160ba810588ee04163c2810580e20416034810580fa0416116810588ba04165b381058582041615781058796041615d8105829e0416082827981a609e60fd8782837f1c440dfcb59037f004c0dfca8f037f15240dfcb71037f15440dfc081037f06fc13ccb6904f30af413ccb6504f30a5c13ccb5704f301d413c42978cea0a5e4058297852e205a15ec97d0c990a5e5b482978f0a0a5e22e82978cfe0a5e1e6829796ce0a5e51d829785760a5e32182978f6a0a5e133833e84f30c9412cc0c504b3033c40541fd96b207f625581fd8eae202a0dfc1fd037f2d5c0dfc177037d07f65b481fd8e2207f65ac81fd895607f600981fd951e07f62a881fd8a9207f604081fd91e607f61b081fd80e207f603481fd80fa07f65b381fd832207f615d81fd88ee07f640581fd902e07f60ba81fd8f0a07f612b81fd820a07f622e81fd96b607f61e581fd8ada07f60fd81fd8f0607f627e81fd81a609fa0fdcb5b03f7111c0fdc6d70f4904165b881058caa04163ec863680271c44009cb5900270204009c1fb0027004c082cb57020b01d4082c325020b0314082c0cf020b202c082ca93020b1c44082cb59020b1544082cb69020b01d4082c325020b0e2c082c40d020b0af4082c5cd020b1f1c082c549020b2dc4082c59f020b2d6c082c489020b0c6c082c54f020b04140fecb6503fb25f40feca0303fb07f412ccadd04b328ec12cc51904b32cf412ccb6704b31b4412cc67f04b31b0c12cc35f04b31c2412cc7a504b30a5c12cc13f08c90416388810596b204162a4810596e204165b481058f8e04162e681058912041603a8105881a0416160810582ee04161188105847e04161228105864a04160628105819e041640a81058aa204161c5810581a2041608c8105823a04160908105857a04162cf810596b6041618d81058a9e041638a81058e1e04163aa810584f2041608282599476))))) (q (q (q (ReplayFast.packedGroup 6 0x292e0228a4b869a292e0678014926b051c49a49419282292e1f18a4b95ce2c9a524c74314931d14524c73514932d5c524c4731493211c4b84a47958e1142239c47316c911f65b3847d915211f251fcb69147f24e441c4a3d81060f720dcc1bb037306e428f4a2d91e228b6209810a91a7234c5b44a2b809e042a514ccff145333f4514c3b516b9289e7b98a278bfa3eaa512cccd144b03746674a0780022dd2266c4cd140d2886478829c9437121450dc35f16ad0d8e1b18b568c5f0b54317458f9e4a163e2c78a1b9182286a50fc67307bd28762d2845c8f7f1d0c3dfc67b10151e863d087bf8f7e2d5a50dcf750bfd21366ba884d924a35ca3a3c747109b1d0c426c84d038d211601f88449433048436b47678ece2d7250bc0bd142f034c3d34a1589a628563538b6894232a3c5084a13952e284e2768b1e9423282c508c97d15b5283e33f8b688fc313243f04a0d8cde2d6210cc6f90433086435c49fd861a0d1a246c09509190fde27e83f693c7211c4f1c53915b524e649c845c93c31f1c5b449df845e277e4fe8224932710f423148d38cfe1172468c07511a30964468c80b11a3213c32547758eea264a30dc9e10c37278c469460f93c2183e4f188d089e3278c27843fb93be0fee3ba83fa880f1dd4203c9df0c3507a64ef81e98eea101a007c00f03d1032e3ba80ca896f1dd425b46098eea1822218c775086113563ba84d593be183a219c9df0865009e01384d491bb1dd446e48bb93c622ea1fcc9df07f31dd41fc449d93be12763ba849c8b1f278c2c7471793be1c5a2ffc9e10bfd17f64f085fc9183278c46044e793c6139a25ac9df096b1dd425a43058eea0c164ef8304940f277c6b54a0193be35b2018c0311b0d27f60e189fd81360f824fbca8f101527c62bc89f191d22d6a188c93908b9086610c831186220f7a38cc2570e33092c38cc7250e332d6c38ccaa70e331a1438c49eb946e27ae51c822493d30c4c4f4cb7113d321dc4f4cb5b13d315b45ae497196d225c651b897093cf08944f3c22d13cf00b44f3c0a716e5135e26b879e8cb301e432c49e592e627965578ade929b14644a6caa70a3d23fe5b888ff954e246a246c1c50919217e33d885f8e7a205a0ecc1d91299130e77484c391fe3b9a0b7c16f098705e41f044b9914212e627f8467932a217a12bc25716b9003e018800f8986003e6c5800f801e119e6b98467977a35d2013c775004f009c233cd1908cf345c233c4670971265677e8995932a3bfa4f1cf4713c710ac7a449e196d227867d089e194723e7a018c03113bf35844efc17b1ac5003e6c2800e8973237425c49919aea26463b08d728f7f1efc4c8c99116c90ae618783de856b0ae415ac2b50bdd1bde03d86f693a7073c4e9cb9703a1271612189c4849f093c4e949819302272a4eec04d13bb109408a49db8e662d5a4ecc8a90be9275e31e814c86b33a941acc3591d4d0b361668b5c93ab192c4eac02b1221274e06d829c93a314ec56d4789894e1e224e7c083053927365ab89cd869a0052109c5f50427084c2f749cb879a11724e4c17510c1271e57089c7981a2b7a4e2c2eb138b05d44e2c86116d1270e0ba8858835706ac241430d86260c324e0c34f16c926fe2888482931712944c54229899608a60f28228937b134432748f7894a23de24f88f791ee26d24ddc7d90f2d26e610f8562936b12944dac49f0a99136e26d851e9367173c4ccc9ab133326645b349b187962dca4d7c1e5059d26b675d89ad97b63ae23d0cea50f430d8c753404380861e8630c87a18f420422185c30b0681269e17e8340933b2a3c313499391ba264e67f899399fa264e36789929337089c4cdc595133707741f04999879a11724cbcccd132f03a466747e38fc62da24c9cce7132712dc4c9c99319992656774899597be3b9a4c9cce7132712dc4c9c8dd1327333c4c9ccfd132704d434b479796e21e5e1f187978c6e1e5e55a87968c07078c301c06b0451177630185dd8bba125a4c8cea5132322cc753498f96d2263e1f1898f8c6e263e4f7891c931b27ec4c6c8af0be10e961c883a597b20e4a132c3c704c90e76774839d9dce0e761d2839d873a2dca4c5c49f07c125ae026896a8a27144c14e498993e226264fe83e2930f0fcc38d49858fb20f8a4bfc07b0ded1a5e34b846a8bbf180c2efc5df092d1bde37b864a92f302b45b949718c6e1e7a4b6c6f316cd25ae216810892d31cfc4b4c73107c50e8e77483a387463b9a4b3c8f1021d2596553883a92c733344b1c697199d145e5ad851791e2145e14e85178a2e0f724afc6cf12bd234e20a88d39dba234e77b88d39156234e40688d39db2234e77988d292c31d0c5ab495f876a257e362895f87e60f7a4aec9ed1239182e3058b74897f001c25f495593da254e5568ae092a322b4476494f809a253e2098108929301ac4a4c07316e5251e1da865a92870d2c36149419456250652083e2861b0c345b843d98d3a0f661ec83dc924b1dac492493f806a24fe085893f80460742446cb73111b256c446c3c908c90e8677483a187423b9a445c88b111b22341f4493d80f624f603e86fa8cfb19a433ec67d07bd240e2ed89038baa240e2e8890392060f8a49dc5db0da524d60a2829c92632b9c1f1492f9aea24be3f38d72925b3d8c496cf65125b1104496c44907b924ae026892b8b32) (ReplayFast.packedGroup 6 0x3b5c523ced9148f291c7694a7d885229f62158ada94df2d7c537c7cb113d29b65af8a6d8f96227a318c04f0c630134318c63116c929ae51a8a69926611f2533c2a715c923961618ae0857f23ac15fc2bf11c9297e5af8a5f8f96142252ec67b14bb18fc37c47d38f421f4e3e98b6694b70b8c5ae4a498e22292633886f8834705d40d14a45948a2d62510ca9f144315c44b2c833164d25865058ada8ceb2dc433ac3130a3510865af842190ee2272207c079045505fe0bf840f8a02103e1ad848486e32d6c1b8c24b144104fe210813f89ea241a07dc10901f7044c07dc0fb027f04fc51e42eb88560bae2148ada84bf157c12fc30f163d09663808259941e21420a4c0c5029302fc0a4c961101501de388807796b201de12f807792fa01de33a807796e201de0a48077949201de547807796ae01de17580778abe01de52d807780ee096612c837181760dc639a83718ac20dc61b8840f837e103e2e1840f881e2596507885080ef1c4403bcb5900ef292403bcb5700ef2d7403bc60700ef01dc4b2c96516cd296e1758a5b8786296a303c60716b1296e35f8a5b8f8e2da2528cb5914a3294452dc0750c9529461718b5892970dc457242eb946e2da20a4c14905d728dc5b441498cea05265b8814984be05263888149929605260a482eb8f8e2da20a4cb6902932d640a4c48902930bac0a4c5c70293280c0a4cb59029325940a4c85102932d9c0a4ca0f029301f40a44a479da2291e4d6880c948b0b7c3cd49cf88962dca4a5c6751297097c4a5c7111297223c4a5440f8aca103e230840f887a103a41bcb5b106f1a1441b40898112273a4a5cb7112972d644a5ca8f12970bd44a5cb691297252c522c5c3057925965b489659406259649988508ceb2a3c33a4757948a1c564cf8b228e03280c5b446758cea1c063e38b6888a72d6c229caa708a7114c1ca46cb92ca2d6a33ac6750d97097c365cb270d9725f4365c6cb0e032b94380cb2d0d7d1b2e5018b688ceb28dc5b4425f96ca097e212825e8a8b2cc456f43d58a0a0f562c783d59e460d8645283618a060d864ca8eec84cf2d64133c2f50ead097e5b2825f8e22097e523825f96ce097e2a2825f951e097e522825f8cea097e5ac825f963e097e593825f8aca097e187825f934a097e419825f87aa097e1e9825f8796097e428825f96d2097e3e3825f93f2097e4f6825f8d1e097e1e1825f87c6097e5ae825f85be097e380825f8eae097e5ab825f8e6e097e3da825f94c6097e133825f84d2097e12f836186c21b2e16586cb86261b2e181848886c304641b0c12106c304941b0c42306c32d6c1b0c68506c320dc1b0caaf06c30f7c1b0c3610cc119d65ac8675949219d654786758abe19d65ab86758aca19d61ea867590a219d65b486758f8e19d64f686758d1e19d61e1867596ba19d62b0867584b219d603a860782a2181e5d9864a8acb11942b2cbeb08b91516523854596ce151652285458a8a15965b8856596ba15962af856595ce1596388856596b21596524856596ae15961718565951e15962b286078f8e2da22b2cb590acb1594303c0750c9515965ac856584b2159628e85608a8b2dc42a2ca470a8b2d9c2a2ca450a8b2d942a2c7110a8b2d642a2c70f0a8b1c542a2ca5f0a8b0f542a2cb690a8b21442a2c7c70a8b27e42a2ca510a8b1a3c2a2c6cb0a8b15142b2c75716ad151652d854594ba15163e3854596b21516528854593da15164fc8545948a151632185458a8a159642e85658f6a15962b2860796ea181e30386758eae19d633a85f894bf119452fca4714bf2d9c52fc71114bf2a3c52fca5f14cf1f1c5b44a65954a29964b98ade94bf291452fcb5914bf2dc452fcb5d14bf0b7c52fc70114bf2c9c52fcb1f14bf0c3c52fc9a514bf1c6452fcae714bf20cc52fca5f14cb033c532c0d314cb2d5c532ca5514cb2994533c9e914cf15b4533c48914cf2d6c533c33514cf2a9c533c68514cf23fc533c8d314cf0e54533c83514cf2da4533c85114cf0984533c9f90c6d29965ac8a6596ba299616f8a65859e29965318a658e6e29963a48a658a3a0f8a531cbc10f69297e5ac8a5f96ba297e16f8a5f964e297e4198a5f8c96297e52f8a6384020b3a52fc9e914bf00342444a47948e297e3e38b6894b312b452ac44914a90e561ca8b5a94ab110452ac06314ab000c1ee475f96b21d7e16f875e85471b5c151c3150547092c1514a5390660b3a524ca8f0a171d0c2854a478e22291e5ac8a479492291e5238a53951e294e4058a53818a294e33a8a5396ae294e03b8a538c96294e0a88a5397662d72523c711148f2d64523cb65148f0f34523c465148f2944523ca49148f292c523c675148f2a3c523c817148f095c523ca4714a71f64529cb5d14a72d6c529c56d14a724d4529c07d0ebd291e5248a47951e291e3888a4796b2291e5b28a479496291e33a8a47902e291e12b8a479396291e1e68a4788ca291e5f58a4796e2291e5288a47948e294e4f48a5390ee294e49a8a5396ba294e03e875e948f2fac523cb71148f1224523c5cf148f2714523cb69148f1474523ca53148f27e4523c637148f0f8c523c941148f2b9c5234a5392e2294e3cf8a539516294e5938a53965a2b82528c2df16b9292e5ab8a4b82fa292a524cb651493272c524c3cd14931194524cbeb14932dc45244a4b80ee)) (q (ReplayFast.packedGroup 6 0x196a015c4ed00572f34015c27b005713f4015c27d005713ec015ca97005700ac107cb69041f1704107c7bb041f1c44107cb59041f2444107c20f0a4b1d545ae420f8e22083e4f2820f929a083e10785258f5a14965b885258d9614963cd8b5c841f27e4107c711041f25ec107c6a5041f2b34107c525041f1734107c5bf041f2dc4107c877041f167c107c247041f29cc107c9d3041f083c4a9c7e712a70f7c4a9c7db107d149623b852588ba14961e98525879614964888525811a1496566852592f614964ea852592a614965b8852590ee149652a8525895a14965748525884614924a9c6cb12a71e6c5ae494d8e222536570894d954e25365b8894d8d9625363cd8b5c8b832da42e0ca050b832b6c2e0cae10b832a9c2e0cb710b83109c2e0c42b0b8316fc2e0c45d0b8326042e0c67f0b832d9c2e0c5d91469109e2178af0825f27d44a9402b96d200ae57c802b84f600ae139802b979a00ae2b8802b825e00ae167802b861a00ae451802b866a00ae569802b884e00ae27d802b8f9600ae3e3802b95e600ae116802b845e00ae215802b899200ae231802b88ba00ae049802b879600ae1e9802b830e00ae01582c8884f0b3c213cad3084f0c34213c9d3084f228c213c7cb16d104be13d812f89f604be4a6812f891a04be0978427848e109e4e984278f962da2097c8a3025f2be4097cbcd025f0c34097c877025f2dc4097c5c1025f15c4097c273025f196c097cb5d025f2534097c27d025f04bc213c42515e104be5b8812f89f604be246812f88ee04be13d812f89fa04be54b812f888a04be391812f8e3604be097842796b2109e33884278c8e109e5b38427879a109e22e842796d2109e2138afb809a16d24a6caf9129b15c44a6c4ed129b2f344a6c273129b09ec4a6c4fd129b09f44a6ca97129b2bec4a6cafd129b228c4a6c30d129b21dc4a6c65b129b2dc44a6cb5d129b17044a6c94d15ff147c57fc5b315ff2b7c57fc14515ff28f457fc72315ff10ac57fc71b15ff22d457fc12f15ff2d6457fc67115ff191c57fcaed16cd2bf61238afd93a62bf63e58b6895f713ec57dcbcd15f715c457dcaf915f72bec57ec8a315fb091c57ec5cd15fb0d1c57ec00d16b92bee1868afb90ee2bee5b88afb96ba2bee2e08afb8372152a57cc57115f32f3457cc27315f309ec57cc4fb15f3227457cc50915f321dc57cc24715f32d7457ccb7115f30c6c57cc2cf15f32be457dc9d315f716fc57dc1b90a952bce4f18af2947b056c51ec14714792be652f8b6895ef120c57bc1cf15ef146457bc84715c12bd638489d295e701340e34af1809a0422576c3cd08b92bae4518aeb913a2bae12383468bfb17f40874ae38856118a55fc4c90a9922161e5888588861192365c5bf0d97111423145fd91e217f62fe86ca8f5b2a9c56f431b86361eb618987ad96b61eb64428b70856719fc159c933056518e621488448c5f00fc084410d8c5e043627e810d84fa0436215810d88c60436391810d8f5a0436001810d889e04362b2810d8a9204365e6810d821a18e655f8639848618e2086c27d021b10ac086c7ad021b118c086c0ad021b09cc086c27b021b2f34086cae3021b1eec086c10d15d709645b24ae3958e2b8e3818ae3848e2b8e0068346821b10ac086c109021b043c086c10d15c7011c571c08315c7196c56bcad313cd2afe2158abf83fa2afe2698abf96ce2afe4698abf8e062afe3dd8abf8aaa2afe5b28abf96ae2afe4b78abf8a4211f23f3cabf0fcd2b4e1998ad3848e2b4e4f4848892eb19ec4bac03f16ad1506423854195b615062a08975895225d651f8b6486eb25bc1bac97506eb25cc1bac37516c906ae24681aa93ef1cf44fb4a0d80f6283603e8a0d941a1be2567c42b08b9106e20d890695971184565c45d1597106c3914ac9885e043a563c711114528665ae8a198496286616f8a198cb628660468a18958b194422e4ac3848e2b0e0ba8ac392462b0e3848ac3832e2b0e2648ac38a9a2d72560ca37164d1f7e5b887df917e1f7e2b487de953f202c54f47a7828a1e9a55fc00912492af63e38b689577091c55dc2430a112ae62a5822e82bb0b3c0aec15d05a12ac67698ab1935a3b42555ca0916c92aa641c8aa986ee1cb2550c24715431f1c550c07d04f12a5603e864a952310fc548c43b16e5185e30a86178c2e2a465b28a918952071a3c5c04d0f171e2c5b24a87950e2a460668a9181722a464788a918b4a042a544c55116b92a1e0848a8782262a1e06d85a48f17013c3c5c03f0f171e2c2f749b187a626c2542c3c309591b2e1ee86cb91e21b2e0758394833f067c365c1970d952a0e3c5885a861717041854a5d940620e251cc4d316cd17f606e839483fb28e45b440bd817a07f2213cbdd084d0a8e02e82a2880717f4201403180623672500c0311b35009e0138a0094933334524cccf1493265c524c69716b5238e51b88e283f7110c0fd479990ee1e62491c7cb12450cfe19f8b6887db0fb45ac4631807e18c24e1ca5d16b118d65248b58829303040a4462f8c5e2d7a30ec63516bd0be617c89c28087187402146f385f61bca332c0750cc9194651c865090c728dc431413f819a04fa4f1ca9713c509961328b5c86f705ec1bd4307860e2da215dc74b0575177e2ef8b5695030f1c167432394620c8a3f9c7f316e129fe51a8b1e948f) (q (ReplayFast.packedGroup 6 0x71a407c54b16b90c961928b5e8e9302e4407467f951e2bca307c7490c1f1cdc1f1458f93ea163e765858f9d8e163e770858f9dea163e455858f88da163e2c7860f8c1e19fe791867f956219fa58ac1750a992c1e287848294671c24169462b903218aa363ca330d8d0b4e1698482960b3b5c1eac9f507a92c0e507845c8973219c25c43d59de60f5212acb5d04ab0954500cb5d1403047432d47d3819628a21d2c3a516c9003e5ae800f8062003e3db800e8063009c018c0310fa736043e9c7d314031ac45ad47d3804e1f4e01887d39b021f4e50087a18eba362a1acc7d306b32d941acc7a106b30d645b3400f9b6a003a580c74515ff2a4c4054afd8b7e2bf63918476920b2a2c482477b8ef62bf602781c695f72cd45b8448b8d86122e2458af987922be61e78b72929707f44a5c4d30abd1e3e4be894a830b05ec0c2c40f030b01e40c2cbbf0309009e6a0802686a70d4c00a43598f1e0d661ac8b568f531ea45ab46af96b21abe05f86ae95ef19c44054af38fb62042578c4b115c71edc6d649ad9d9626b676f89ad9dc226b676889ad935a3b12566ce1310d5289e4608a2789ce289e7ba8a269593091c1bf4ac387860f8a55fc4d10a952a6654d8a998e96263221bc0d3086d2916454892694872da4521c933148728d441c44db89b62dc20efc3b903bf077c115436391660d8a51cc84712e128664d48a1995322c7a4facf1f13eb283c78e49e9908e27a62548ada934f049c4d3c8f10215257e015827e92a725241dc455191e2154651e8550929b1f2c45148f98c7e28e2198cb590663031419844a389462da21dfcb1f077f0efc592464f964a193e6088b2682d7069c0b5c22502d705ac32748539316214e27484849033280c40cc04d16c91cc612181a28cff3b0433fc8a50cff3b7477846478cfe159230fc9a716bd0196084806580ca042a2a8c5510cb500ae30f802b8056191e1218b5e8c3f00ac30fcb5f0c3f2f3430fc5cd0675170621585c192fa17065b285c18b9a2bb22bdc819102d15de30f89cc8ae31cc42b8c73f0ae32da42b8c6370ae32814183452588221b2a27dc9d516e510be041865a829f109447c40ab9486053a015c4ed00572a5c015c02b01572b6c055c0ab085f28145b44427940a2da2055ca97015713b4055c02b01572b6c055c0ab084f2d94213ca0316d102ae055842784fa109e213842f957610be38887ba884f09f4213c0ab084f09cc213c571084f2b4c213cbcd084f192c213c1f3059d02ae01580ab84f602ae055842795e62d92055c4ed015700ac055ca9701572b6c055ca0316d100ae292802b89da00ae217802b96d200ae01580ab96b602ae5e680ab84e602ae13d80ab89fa02ae13e80ab952e02ae05584278f96109e3488427940a109e21384fb821e13ee08484fb96ca13ee47884fb81c213ee06f84fb89f615de569857793d215de24485778b9a15de429857788ba15de23185778bb215de03085778ca215de21d8577946e279a27dc1b5090502ae29280ab89da02ae01580ab96b602ae2b880ab979a02ae13980ab84fa02ae27d80ab952e02ae0558577884e15de5b28577938e15de28c857796ba15de2b68577890615de167857783ca1c22055cb6901571f1c055c24701571494055c4ed015710bc055c02b01572d6c055c57101572f34055c273015709ec055c4fd015709f4055c4fb01572a5c055c10f01570424055c93f0157011c055cb5d015702ac2bbcaf70aef0b3c2bbc1e50e1102ae5ae80ab91e202ae06f80ab862a02ae0558577947a15de21d8577859215de0f187c88157118c055c465015715dc055c22d0157279c055c2ad015702ac21c452589da1496217852596d21496015852596b614965e6852584e6149627e852584fa149627d8525952e149615e85258a4a15ee2bd85c196ca17062e086478c8e25363e38ac28c8f1c44323c5090c8f1734323c243068d17065ad85c193aa170648885c1947a170604585c188ca17061e585c187a6170636b85c1890617060aa85c1948a2d722bdc4ed0af72da42bdca970af70af42bdcb650af700ac2bdcb5b0af72f342bdc27b0af713ec2bdc57b16b91496276852596d2149654b8525857a14965b28525805614965ad8525979a149613d852589f6149629285c18af62d722ddc09313cd15ee569857b8ada15ee3e5857b8f8e15ee4e9857b95ea15ee0cb8abe8a4b00ac292c2730a4b0a84292c02b0a4b2d6c292c4ed0a4b2da4292ca970a4b0af4292cb650a4b15c4292cbcd0a4b09cc292c4fd0a4b15ec292c97b0a4b10ac292c45d0a4b0f2c292c3cd0a4b0f4c292cb670a4b14942ddcae3143114965ac85258e22149633885258c8e14965ae852592be196a189c2cf0627196c189c48d062728f42dd420f8d6e2b22015c02b16d104364248816805700ac086cb65021b15c4086c4ed021b2f34086c273021b13f4086c27d021b2a5c086c2bd021b280c086c687021b043c086cae1021b1464086caa7021b2dc4086c5bf021b0434107c20f06272274189caeb06270c0c5ae420f96e2083e189820f8cea083e51e865a821b09f4086c4fd021b2f34086ca97021b13b4086c02b021b2d94086c687021b0af4086c10f021b1934086ca03021b2b84086caa7021b2dc4086c5bf021b15c4086c273021b118c086ca3d021b083c086c10d16b9083e447820f93d2) (ReplayFast.packedGroup 6 0x2a565b28a9596e22a565018a95967a11fa30ec5cd0c3b031430ecab90c3b142430ec9330c3b1ba430ec6f316cd126603a849883972da40e5c7c703972d940e5c46b039703140e5c5cd03972ae40e5c933039718740e5cb6703972d740e5c6e903970b9c54a41c98392072e5dc81ca9573280c41c4ab789a22ade265870882f307240bcc1c702f305e438449c985ea272252dc49f14b712944e6c16f1571238e423891c88d72a3c235cb6908d712ac235c0c508d72734235c1fd08d728d4235cb6708d701f4235c46b11c70134471c3cd11c71094471c8e314b7044452dc46514b71b0c52dc15114b70d2451e446b96d211ae4e6846b946a11ae5b3846b80fa11ae2358a5b951e296e0628a5b96ca296e3438a5b94b62ade1778ab7909e192a52dcb6914b7273452dca3514b72d9c52dc07d14b707f452dcb5f14b72adc52dc67b14b71ba452dcb5714b7142452dca5b0cad2ade5b48ab7939a2ade51a8ab796ce2ade03e8ab7818a2ade3038b5c939b12ac4e6c0c5139b1eec4e6cb69139b11ac4e6ca8f139b097c4e6c4ab139b2d944e6c687139b19344e6c2a7139b19b44e6c84516ad238e06288e38cf6238e31489cc907f0d8c00a446b951e11ae5b4846b88d620fe5ae883f946a20fe5b3883f80fa20fe062883f8c0e20fe171883f8dea20fe374883f8c5220fe55d88e288d72a3c235c46b107f2d6c41fc0c5107f12ac41fc96b107f2d9441fcb69107f2c9c41fcb1f107f1bd441fc5c3107f10a441fc639107f2dc441fc109107f043c41fcb57107f2b9c41fc04f107f039c41fcbff107f263441fcb5d107f181c41fc07b107f01f441fcb9b107f2d9c41fc79b107f22a441fc933107f17d441fc98f107f09b441fc813107f05d441fc4f50b0d1ef646388e688ab221c22ac49508ab1154444446b88d61ef62e78b5e88d70314235c4ab08d725ac235cb6508d72da4235c5c308d710a4235c63908d72dc4235c10908d7043c235c84f08d72d5c235c87708d7013c235cbff08d719b4235c68308d72a3c235cb5d08d72d5c235c2e308d7181c235c91108d701ec235c07d08d7048c235cb6708d7193c235c8a908d728d4235c93308d71ef4235cae708d717d4235c98d08d70f7c235c46b107f263c41fc263107f09b441fcab7107d036e45a80db81b6253a5bdc29916f72f2c14d4b79806a2de60ca81c896c32a9c4e34af196e22bc63948af192362bc65748a83956e0f7a522cb67148b19b45224a818e4a2a061e3881287b333341eccccf07b3258c1ecca2507b123060c381ce914b12f4452cb6110011f7e31787df95060422273c41d0e2d13565408b5c895f2ba4592408982b6022604483dc880f1f7c5b443a385f60e8e0bb885882d33bfc0b4cb6702d305a41d1c3a3080f24045b7440389960df6268892883c336940f0c1e11b450d7e5b3835f89a20d7e1af86c283bf2d9c0efc4cb03bd07be59781ef9b2e07be5a681ef896e07be26081ef899a07be6be81ef9b2607be6d981ef896607be5a481ef9c2e07be43781ef95e207be5a581ef9c2607be43581ef89c607be20081ef968207be26a81ef880e07be25781ef96a607be70781ef90ca07be26c81ef87fe07be5a281ef9d9607be76f81ef90fe07be1fe81ef96a207be76381ef9db607be77b81ef915607be59d81ef801e07be27281ef90fa07be46781ef916207be24d81ef900207be25e81ef83e207be20a81ef86b207be77981ef914a07be59f81ef918207be7ba81ef880607be7b981ef89ce07be5a781ef897207be40681ef87f607be75d81ef9d7207be1be81ee96ef2d4c5bbc4af16ef1edc3f54b6f8b1e2312055c74501552db620a8b6d9dba2db61ac83d59dee0f521c4cb5b07130e241ef43d588da0f5204ac09516db025c1674b0591422d3a3abcae90ead273e1ff8b448c37113c4e7407796be01de03b850883e3186c0f8c41503e32ac40f8cedd160907be6d281ef9b4607be0f881ee96d71f545a94b6387fe2d8e1fe8b63968a2d8a08dc0cb0839045e08d811696430ff45a841ef83de2dca3dec99f0f7b2c843dec3290f792d8e5a8858e898b1e8c262c7d5098b2d4c262ce0f098b2194262c4d9098b0ffc262cb45098b163c262cb51098b0ff4262c87f098b13145b1ce4716c720045b1c7b716c31fac24d4b5580ea0892523c847107127d65218b6489572d74255c2e309551d9e20a87679dba1d9e1ac87679de21d9e1b087679dda1d9e59f876791421d9e4608767969e1d9e7ba876789ce1d9e7b98766919315e43bf47679f62100a24cc247093305dc117409d96ae0276022809d890e027604e849886b30d6452344cd9a82133230dc3590c3727d430d43fb8ece0fee6a083fb86b20fea203cd41080d07a66a081e889ab350426a441d9a821072005c359001520361ac880c917727d445d43f98ece0fe66a083f8882b0d6420a449d8ece12766a0849c896b350425ac76709690c163b383059a820c1243ec35910f9126e3b3849a801f003c464c767119118363b3860d801e18325a9c7671bfd2d461ac8eae969f27d47904031806236d2013c0271b052d360188db696971d9c7004b498ece380a5a2c3591d612d061ac8eb2967f27d47914b3b93ea3c92597c0271b012ca654b8b2989da204a3efcfb10fbd2c1677b8b04810f18ec5ae401796ae005e0438016963b2cf45704b1b82ee)))) (q (q (ReplayFast.packedGroup 6 0x14364bd850c92772d9c49dc07d12770f3436149019dbe24064d68ed29163173c53748ab80fa192a450c2d9118921565b88855954e215654288fe90070f342b2471595d21c523eacb670fab3bf43eac4c30bad1d964558b3a880310045a0475f95d21d7e573875e87ab3b5c1ea45dd8bba2d5a0cdcd75033735cc0cdc765033515765ad855d8e1215764df83e089731b5c4e9436186c212e625c855c8ebf1a143afc45307c507be2ef81ee8e2f21dc45146f390aa1bce3798b5a8a27039c28946f58d3a1bd602686f581b61bd605a8a2c88db22c4236c46d0deb265477a43a196ce0e8677f83a08de7036c5b2469d81aa1a76076869d8186253a34dc93b16ad1a664b1869987be1a6666686998d3a333a23cc97d08f104ee09d8b5e8bcb2da42f2c6370d7d175e20a85d786b2175e76e85d79de6175e77685d786c2175e450855d967e15765a78a26899b21dc266c4cd16b50b7e5ae82df85be1576392855d864215765ad855d8a46157627a855d89e615763cc855d853a15761b8855d8e1215762ae88568b1f04ec5af452d80f614b6376875e899b1444266c1970f31130613486d287ff1d0c1feca8f10150c1e480830787de1b820b6c4ab02d90b6601882d98ffe0b665a482d99c2e0b6600782d990de0b6627282d990fa0b6659782d991ba0b6626082d9899a0b666be82d99b320b666d882d98fe20b665a582d99c260b6643582d991020b661ff82d9968a0b6676582d9912e0b666c982d99b5a0b663ea82d996a60b6670782d990ca0b6643f82d987fa0b665a882d99d8e0b662c782d99dc20b665b682d9897a0b6640082d989360b663f582d98e2e0b6620e82d981960b6666682d9999e0b6634c82d98d36175a158c833056315ac5934263920e1e6a0b6c26302db14b40b6c16d05632a3c158c2d905631bd4158c6e9056319ac158cb2505632ba4158c3070563173c158cb6905632814158430794be2da216ccb5d05b30c1c16cc00d05b30b642f2ca8f0bcb05b42f2c0c50bcb1794379c3450de72da4379ca050de729f4379c1c10211179654785e582da17965ae85e5818a17965b485e5940a179653e85e58212179602685e596ca17962f286f3970a2d9a357c2e30d5f0484357c1e305a10c1e1838b68856311ec158c47f05630ac4357c2c307bd0c1e131830796be0c1e547830782da0c1e296830796ba0c1e0628307940a0c1e3e5830789120c1e18386af8a7e1abe08486af809a1abe5b286af8bca1abe30386af80fa2d9a183c47f060f2cc4183c64f060f2e145b342638b9a098e2e4826382da098e13183078dd20c1e52f8b6885cf01040844263818a098e379826396ce098e0b6826396be098e296826384c60b9e5b482e78f960b9e50282e789120b9e58e830684c70314131c6f304c72d9c131c52d04c72d74131c2e704c72154131c16d04c72d7c131c80304c72a4c131c6af04c70544131c64b04c72d5c131cb6904c70474131c07b04c71f2c131ca0504c71694131c30704c718dc131c10904c7013c131c04d04c71dfc131cb6504c7098c4ec4151922205465cd81508a5b2dc4296c52d170f171c5af452d96e214b65ae852d82da14b62e1852d8b8e14b65f5852c970b01f4303452d96d214b6502852d818a14b623d852d94be14b6215852d8dd214b6232852d8c0e14b6507852d8bb214b651a852c8aaf152c2abc3e10aaf155c1674b5583062d52304c02316e51276018849d8ffe12765a4849d965e127646e849d89821276266849d9afa12766cc849d9b6212763f8849d9696127670c849d99ce1276304849d883a127638b849d9b2a12766d6849d8faa12765a9849d9c2a1276438849d91061276200849d968212763f5849d89361276708849d90da1276440849d87fe12765a2849d8b1e12765a8849d87fa127643f849d90ca127624e8b85932e387a464c6191191222e445888682fb0bd40bec24702fb05f45aa424f849e2d6a5c1c247038d2e065b38b819dfe2e061ce858e96ff35d45bfc7e71ae52df64f7837e9637130426643a18742163a55cc07d0c95290e5b48a439406290a54ac72516e126be11789af856e054a2f6c855129d11ae5ab8379809a0de6027837990320de61bc8b648237046c38b42fb9b5a0bee5b58e0e839701d432b416d839605b60fe816d88d605b65b4816d818a05b617d816d935e05b65ab816d807e05b603a816d82ee05b600a816d952a05b6121816d8bda05b630e816d846205b60b68ab9834e203a54acb57152b01d454ac2fb152b07f454acb5f152b195c54ac509152b1ba435749af96d226be0e589af818a26be23589af8cf626be37989af96ce28d2341c87716e10f6666683d9999e0f6607583d8839712ac0e5c1cb0d0703143dd454f80ea2332184c54f135d072e23581cb83960c262e68b5e83972d940e5c46b03972da40e5c0c503970bec0e5c1cb06131734184c5bf06131724184cb710613280c184c89d06131ba4184c6af06131bcc184c64b06130cc4184cb5706132d9c184c07b06131a0c184c8a9061324cc184c915061323f4184c309152b0a9c54ac3df152b2a9456e48cd82ee233601f88cd8c3a23360b581d08c3b00fc58d43a38fbe2d9a0e5c1cb07472d941d1c46b07472da41d1c0c5074716fc1d1c5c9074718741d1c24707472a541d1c7dd074724cc1d1cb6707471bcc1d1c3a31199) (q (ReplayFast.packedGroup 6 0x17862a785e1809e17861c085e196ae17862f0883796ce20de23c8837915220de325883780f620de3c6883784261f9e1e288488bc319dc2f0c07d0bc3213c2f0c6290bc3202c2f0c2250bc321242f0c3c30bc1193e547864f8c9e1f9e3438b688c9f09ec327c36b0c9f2da4327c8610c9f28d4327c6250c9f2d9c327c84f0ced0dae5af836b951e0dae123836b8a120dae327836b86d61f9a37bc6f70c951f9e32787e796d21f9e12387e794061f9e18888388e432c7c390c6ef0e43131c390c64b0def07cc26a464f8d0e2da21b5c24706d72a3c1b5c79306d72d9c1b5c67706d71c441b5c6e906d711741b5c10906d7202c1b5c81106d7283c1b5cb6906d720641b5c36b066309443a7427b84f60cc617a833184860cc61a38331801a2d7213dc33104f72d9413dc42504f7193c13dc24704f711dc13dcb5f04f70bd413dc02b04f709ec37bca8f0def117437bc9cb0def0f2c37bc75f0def0f4c37bcb670def2da437bc9d30def289c37bc8610def242c37bc1510def099c37bc9d50def097c37bcb1f0def12ac37bc08d0def2d5c37bc9a50def1b5c37bc2bb0def2d6c37bc4530def0dd437bcb710def0f7c37bc0030def1f6c37bc7230def205c37bc5010def1ce437bc7e70def061c37bc8370def0024390464f8056193e212857b88ee15ee17a857b951e15ee22e857b939615ee507857b879615ee1e9857b96ce15ee5b4857b915615ee327857b946a15ee513857b921615ee347857b907215ee0a8857b84ce15ee4ea857b895615ee1bb857b878615ee046857b96ae15ee1f1857b909215ee211857a86632d7c198ca8f066327d4198c3310def1a1c5b4433196d20cc622e8331941e0cc61238331951e0cc617a8331938e0cc6015833184f60cc632683318f960cc6430833192ee0cc6161833184be0cc62af8331963e0cc61ef83318a9e0cc637b833186622cfe5ab8b3f950a2cfe3ee8b3b96ae2cee1e18b3b87022cee1f18b3b90921a6a4faca8f13eb27d459dc68716d127d654789f588c627d622e89f593ea2cee15e8b6893eb0bd44fac27b13eb043c4fac45713eb02444fac01113eb2da44faca0313eb28fc4c8ca35132321844c8c86313232d9c4c8c0a3132311f44c8c03b15f124862c78b708c872d9c321c643124105ae0d7816a92c7211c4b1c4a913e922fe22e88bf88c622fe50788bf8e4622fe19f8b708e831d045b245bb944e2d9a03fc17500ff01fc2ddc3470b7700e42dd48a1844a228611688a180d222865ae88a183ca22860eb83648fa30c8412a4017802e054a3c9c2471485141e0098592880f101c28343c18782141a261c8bf0a0d0d960c3879286af2dcc1abc03906af07341abc18706af00a41abc173072507be01881ef9c2e07be43781ef910607be20081ef9f6207be5b481ef83de0d5e1b2835786ae130e37084c3909a22820f7c03103df385c0f7c86f03df220c0f7c40103df003c0f7c87903df21f40f7c4b703df2c6c0f7c7ff03df36c40f7c55703df384c0f7c86b03df22040f7c9cf03df3b2c0f7c89703df032c0f7c41d03df364c0f7cdad03df2dac0f7ce0f03df21940f7c87f03df2c840f7cfb103df2da40f7c4c303df07bc3e8c2d90fa30d9c3e8475f879a1d7e3af8b668f73283c428417d935605f23afca0f0ebd05f62cd817d82fa2c7a3afc96316d111f603e815288f32d9c23cc9ab08f90dd61ba87b888a72d6c229c87708a72da4229c45308f31eb423cc97b08f32d6c23ccaa708f3241423cc4790ebf2d943afcae10ebf27b43afca730ebf1d7c4c8c45108ed130e7d884c396d2130e42684c39322130a4aecb6912bb0f8c4aec63712b9084e109892693fb2b1c4fec9fd0b352cbe4b08b648987130c597c6e116dd07be1f181ef909a07ba2f4c9350599114e5ad845388a617a21fcc3fb07f30fe4597ced9165f3bcc2334b1d9b6212ca433cd7d004d119e4338466960b051c582c1550ce922ee1e28750861b1424186c8a3061b0c341a3446b9032071a20ac03f08d50d6620a83588bff1f2c284454589e61572281c243068d13fe2a2848889e300d4084435186a21c8a233c50308cf17fc233cf7508cf13c4233cb0508cf119c27f47f18bae1012181c303068d17fe45d85fe89ff13fc5a744b3969a12ca018c0310fe12bae5a687f0804f009c6cc47ff804e365a219cb2f1b2d107620e84328a0b141459d45038a062cfa259c4b316911fc63ff8b48896312c45a545578fe22d2a245c48b16cd05a60b181688aa315445ae434195d60d02151c55716b9014602882a294ff1c44325485382ca214a455ca7f16d119de4558b588c2f2e145ac44998f8e12620d5c16103550cc6335833086170c2c5af46138c26185a2f0c1fd0bc118960bd86248a632a5c298450d8cee143254ccb7b16b51abe3578b5c82a305445ac4a85945e2a623bdc2470ef5005e036801694ff27e453fca311071289e4d58a7e83db36940f6c1ed1b4505f60fe817c93b31f2c4ecc7c713b3091c4ecc04f13b3185c4ecc1c713b317dc4eccb5713b301d40b5445396b6114e43b845396d2114e3d68453954e114e215845392f6114e352845395c2114e482845388a627664f689d98c6e27661f189d98ebe276651189d98caa2766323833e937f17442b149ad9ec626b652a8f64932b1c444cacab916cd258e51a85d8929f0bd44a7cab71541) (ReplayFast.packedGroup 6 0x108e595842396ce108e25584238a1a108e21184538ea2114e507845394f6114e46984538ee2114e3b184538fa2114e563891088470f5c211c32908472124211c64f102d105e1a8841796ca105e0a1841786ca105e4c08417841a105e5b484178abe105e5478417963e105e12f84178956105e20b842396ce108e4d284239356108e0a8842384ce108e5ab84238576108e3b1842391a6108e211845392e6114e1ef845386d6114e42381a2884711ec211c8470345105e17a84179396105e23e876286a30d941a8ca8f06a30af45b4407f85ea01fe0a1807f86ca01fe4c0807f841a01fe547807f8cce01fe5aa807f844a01fe03e807f80d201fe038807f96ce01fe20b807f88ee01fe27f807f935601fe0a8807f811a01fe479807f885601fe22e807f879601fe03f83518b260d46283835190820d4644e835186860d4625c8b5a80ff0d9403fc14300ff260403fc20d00ff0bd403fcb5500ff2d5c03fca8f00ff199c03fc22500ff01f403fcb6700ff143403fc4ff00ff267c03fc06900ff01c403fc41700ff26ac03fc15100ff11dc03fc8f300ff25cc03fc3df00ff000c03fc42b00ff117403fc3cb00ff234c03fc08d00ff2da403fc2bb00ff12ac03fc55f00ff0dac03fc84700ff108c03fc07f06a3114c1a8c8a106a30d445b8436b95c20dae48e836b87860dae1c0836b90920dae1b583e291e711ec479c84703451d8e3aa8b5c89ff2c7c27fc8f31655105e5ab841796ce105e0c88b68841b091c106c243041b2aec106c59b041b105c106c721041b192c106c20d09fd1c861718b5c89ff141c3904417848e105e1218417951e105e5b48417857a105e5b284178b36105e55d841785ea105e3258417841a105e28384178abe105e2bd84178856105e12384178486105e547841796d2105e15e841796ca105e20b84ff906613fe2cd84ff85ea13fe32584ff83e613fe0a884ff88ee13fe0ad84ff95a613fe27f8763826e1d8a4c0c365130329144c0cb65130326045a2cb45169327245b44b4595762d165b48b45946a2d164c08b4596ce2d1617a8b4580fa29fa522c365148b2a3c522c2bd16d125b61eb87508e432b4c390ca8f0e43157c390c8330e410d961b2896d884a25b241bc31916e10e4e582811086d71f9440b436586ca0dae1718b5c86cb20dc1b2ca8f06cb2d941b2c36506d7050c1b5cb6906d719341b5c68706d7280c1b5c31106d72b3c1b5c46306d70dac1c9c5d907270e4c522c54f13c72a3c4f1c68713c70c444f1c9c713c72d5c4f1c47913c7131c4f1c64b13c704244f1c07b13c7013c522439388fa0e4e59f83938726043a41bc83713c70b8c5ae483796d220de547883796ca20de3438837946a20de5b388378cee20de23e883788c620de22e8837811a20de314883789e226421b2ca8f06cb2d941b2c365106f20dc4f1c68716d120de41b8b6891e723cc2c94837951e20de4e38837828620de326883788ba20de2318837908a20de0878837821220de027883796ae20de188883792de20de501883785ea20de51f88378fba20de1c08837906e1ab617a86ad95421ab623e8393875e0e4e20d8a3c86d7091c51f436596ca0d965b4836585ea0d9654783658d0e0d9651a836596ce0d9623e836588c60d9622e8365811a0d960ba8365821e0d960848365802226420a1c14306cb2d7c1b2c2ef168109ee502827b88ba09ee2158ada82872da40a1c36b02872d940a1c4250287050c13dc2e316b9050e13d814386d6050e5b281439692050e25581438c4a050e5478143968a050e22e814387a6050e1e581438ebe050e50781439396050e5b3814388ee050e40881439016050e12881439442050e5ae81438dee050e4f181438b02050e2268143845a050e112814383ca050e0eb814383ba050e2cc81438d5a050e4d5814382a2050e046814386ca050e5b9814389f2050e0c081438072050e3cd814382860e4a356cb670d5b01d4356cb570d5b0aec356ca8f0d5b2cac356c7590d5b0f5c356c95d0d5b071c356cb710d5b00e435649e384f6278e5a289e39442278e54789e39692278e25589e39022278e37b89e386d6278e5b289e38c4a278e22e89e38ebe278e1e989e38796278e4e589e396ce278e23b89e3963e278e12f89e3944e278e4d289e393aa278e0a889e3811a278e02689e393c62d364b98b4d87be2d362348b4d96b62d3636b89d293c7278c0e34b4b8c9e2d6a37bc2470def090c37bcad30def166c37b44fb848e13ee12184fb847e13ee2cd84fa96930dac5a4c7bb16c92d1613d8b4586d62d165b28981951e26065b48981946a2606511898196ce26063dd8981895626064c08b4590162d164088b4584a216a2173c2e716ad25b602681088bc328d42f0c8610bc318a44b6436b86d617861718b5c86d70dac2f0c5e11683090c19d45e1951e17862f08b418d0e2da22f0c36b0bc3090c2f0c5e1168307f45a0c36b16832a3c5a0c24316832cfc5a0cb67168328d45b44b3f8cee2cfe03e8b3f8c520892327caaf0c9f1f6c1ef433190160cc6198881086d72a3c1b5c36b0c9f1a1c5b4436b8c9e0dae13d836b86d62cfe2f08b5e948b2d9c522cb57148b22a4522c64d148b0c44522c2c313eb249c4faca4513eb088c2b145e184f6178654785e1938e17865b485e18c9a178615e85e18622178616185e1821217862ec85e18fba))) (q (ReplayFast.packedGroup 6 0x284c137c92904df097c137c64b04df26a45a5420d909e0836188820d8cee0e8a03fc0a300ff005c03fc9c900fd028e00b80a381460836106826f92d62d92106c20d04df2b64137c42b04df091c137ca8f04df0c44137c45d04df290c137c83904df2d9c137c67704df11f4137c11704df09bc17cc80b05f305ec17cc4f1132109be3748aba841b2b64106c42b041b091c106c26f041b115c106c10f041b2d94106c011041b0c44106c45d041b118c106c091041b20e4106c1751321028e54780a3802e028e10680a381460be640582f990220be612882f985f20d464b58b6485f3091c17cca8f05f3280c17ccae505eb280c17ac2f505f328bc17cc429147d0bd61de827b885224e2051c017014709bc051c0a316c909be216826f809a115a051c2470147005c051ca03014701fc051c2470147290c051cb67014701f4051ca8f0147280c051cae50147005c051c20d01472b4c051c1fd01472714051c489014709bc051c17b0147089c051c0a304f7054c13dc03b04f7045c13dc42904f7115c13dc10f04f7117413dc01115f109be28c826f902e09be12b826f903a09be241826f835a09be2d0826f8a760422106c017041b0834137c96b16c90836123820d948608365b3820d80fa0836325820d8dd22aea0ffca8f03ff192c0ffc67b03ff2d5c0ffc42911a101fe2148a3e802f005c03f415187c605464248151800e05465ab8151808a054624c8151838e0546250854a82870f1c5ae401796d2005e0a18017802e05460628151951e054606081519016054605f815196ae054639e81518e960546408815184a205460618151816a05460a881ff96ca07fe02681ff884a07fe22e81ff88c607fe50781ff8e4607fe45f81ff96e207fe12381ff8c6e07fe4ae81ff95ce07fe48e81ff801207fe32a81ff908e07fe0bc8b5a837f0f0c396415196ae05463a5815184a2054634381518622054623181518e4605465b881518c6e1f720a1c01702872da40a1c0c502872a3c0a1c0c10287202c0a1c0bf02872d5c0a1c811028709440a1c0c3028702d40a1ca23028716a40a1c849028710ac0a1c9ed02872b840a1caa3028724245b84017802e01fe5af807f85de2d0200bca8f002f0d9400bc01700ff284403fcb6500ff2da403fc75f04f5005e5b4801785ea005e0a1801786ca005e4c08017802e01fe03f8151837e05462558151951e05464058151902205461288151841a0546333815185f205465b3815182a207fe26481ff8ae607fe26781ff86a207fe4cf81ff934a07fe4d581ff962e07fe32581ff80ea07fe0ff826f96ae09be3a5826f86a609be215826f92e609be469826f87be09be137838389aa0e0e5b8838386420e0e4ae8383949a1e1a1a9ca8f06a72b7c1a9c64f06a72bd45ad4351837e0d461b2835193020d462558351951e0d4600b835190160d46408835180fe0d460a1835185f20d465b3835182a20d46267835189920d461288351841a0d46333835196560d461a8835388560d4e4bd835392e60d4e22e835391a60d4e1a9838393f20e0e4f6838387c60e0e1eb838395de0e0e3ac83838ea20e0e1ef8383845e0e0e04e838388d22d6a1a9c25106a72b841a9c65106a724741a9c3c306a70e041a9c3e306a721241a9c36d06a72d5c1a9c91306a701d41a9c49906a70ca41a9c09d16950d4654783518cce0d46368847a82a309440a8c4ab02a32a3c0a8cb1f02a3097c0a8c55f02a3289c0a8c9a502a320cc0a8c15106a3192c1a8c07506a307fc1a8cb5706a31d2c1a8c76306a3234c1a8c35106a725cc1a9c3df06a70dac1a9c26f06a727b41a9c93116e10d464198351951e0d4656f83518b520d46327835195ce0d463f98b5a85f3272c17cc47d0ec506fe0df82f585c62d720dfc143037f0d940dfc981037f08340dfc07f037f2a3c0dfc667037f08940dfc4ff037f08b40dfcb3f037f01a40dfc075037f01c40dfcb67037f2d5c0dfc99f037f26940dfc9ab037f05440dfc1bf05eb164c17ac2c116b906fe25581bf88ee06fe04681bf96d206fe15d81bf951e06fe33381bf8abe06fe3b181bf88ba06fe46981bf879606fe17a81bf92e606fe1ef81bf86d606fe5ae81bf908e06fa17ac47b05eb211c17acb5d037f071c0dfc1d70d4501fe1b2807f951e01fe5b2807f857a2da200bc143002f0d9400bc981002f083400bca8f002f199c00bc2f5002f01fc00bc351002f2d9400bc477002f105c00bc2f9002f132400bc4cf002f2d9c00bc017037f26ac0dfc151037f192c0dfc9d5037f02340dfc071037f06fc1a9c42b06a711741a9c3cb06a7061c4e941bf88f606fe42381a2802f0d9400bc07f002f0d4400bcb65002f050c00bc981002f105c00bcb69002f2a3c00bc667002f083400bc4c9002f133c00bcaf5002f2d6c00bc9e5002f0be400bc573002f11dc00bc2f5002f12ac00bcb2b002f005c0dfc42b037f25ec0dfc45d037f234c0dfc3cb037f0f4c0dfc1bf06a72d5c1a9c07506a701141a9c7cd06a7054c1a9c01506a700ec1a9c08d06a70e0c20641bf96ce06fe15d81bf8ea206fe1eb81bf865206fe1ef81bf86d606fe3ed81bf93da043200bc477002f0bd400bca8f002f199c00bc7ad002f2dc400bc43d002f111400bc1bf002f2d5c00bc075002f011400bc01706a506fe54781bf8f5a06fe5b881bf837e108e56f842388f6) (q (ReplayFast.packedGroup 6 0x2d9405eca85017b1d0c05ec721017b28dc05ec7c7017b192c05ec911017b01ec05ec07d017b28f405ec7b5017b2d9c05ec643017b0fc405ec205017b041405ec8a9017b267c05ec66d017b17d405ec3df017b09a405ec101057d02ee32580bb829a02ee13e80bb82b602f2009c42900271c84009ca3700271f1c009c01301771d1405dc73501771d0c05dcb570177064405dc0bb01a3090c4fe40bb847202ee06880bb817622fa11cc0750c95064600981918e8606465ab81918e6a06463a2819196ba0646214819188ba0646507819188c6064651b81918f8e06462cd8191867e06465b8819193260646222819187162942009cb5d00271c84009c0130323003407f40138956004e5478013902e004e405801396ba004e3e38013946e004e214801388ba004e5078013948e004e23180138e42004e28480138912004e2cd80138642004e0c8801380f6004e531801389aa004e419801380262b020c8c64b0323064411cc27d0179087611c821d96ba08761e3821d9036087610e826f910e09be247826f886a2222109c1910427192432541918246053208bc57512c9028e00b80a38852028e0518117908e045e5b281179272045e0308117802e045e24f8117822e064641c81918f9606465478212822f28d408bcb67022f01f408bca7f022f2aec08bc86105e9028e5b280a39406028e03080a384de028e5b280a39272028e0ea80a38146045e08b819186222d5a08bc19116cd028e03080a3802e028e13780a39272028e0ea80a3951e028e33380a380fa028e51f80a38f96028e0e780a3838e028e32580a382a6028e08b80a3803a028e02380a284df28d4137c99505f1084e5b28213908e084e0ea82138a9e084e5ab82138c2a084e48e82138956084e3338213842609be5b3826f88f209be454826f84de192a109c017042701f4109c2ed0427011c109c0350427084c1a8c11702a50c4603a83118a9e0c4632583118f9627f217ccabb05f3218417cca8f0ccd0bd60b782f584522d72137c8eb04df1e34137c26f02090bb60b581d0842701f4109c64b0427028c0a9420d941e15920ffc17b03ff1cf40e341d5848e20e2080c9ef07c5028e00b80a38852028e11280a3845e028e42c80a38996028e26880a38076028e58f80a388ba028e37780a38792028e57c80a3830e028e05380a383aa028e28180a39316028e52f81ce80ff2be41dc4061802e0186547806180c201fe062807f818201fe05a807f817e01fe061807f901601fe408807f96ae01fe0bd807f8e9601fe39c807f93ee01fe03f80a38856028e56880a3814604065b28101847604061238101917e04065b281018856040651a810193962d9a051c9770147118c051c72301472dc4051c63701472954051c91b01471d4c051cb5d01470c84051c877014720cc051c3c70bd101fe00b807f80c201fe060807f818a01fe05f807f96ae01fe4fb807f951e01fe405807f8e7201fe3a5807f82f601fe061807f816a01fe03f80a3885a028e11d80a3848e028e45f80a3885a028e51a80a393962d9a03fc01700ff030403fc0c500ff02fc03fcb5700ff27dc03fca8f00ff202c03fc73900ff05ec03fcb6500ff01fc051c8610147028c080c27b02032d94080ca0302032b94080c17b020304040ffcb6703ff10540ffc8a903ff17dc0ffc1c703ff23bc0ffc16b03ff24740ffc26f0f1904060bd810190b2040648e8101964e04061c0810187862122051ca0301471504051c1c70147040451f407f951e01fe501807f95ca01fe12382f480c3005c030c96b00c3005c030c1c300c301fc030c42b00c3028c030ca8f00c32d94030c96f00c30c44030cacf00c3118c030c1ff00c30834030c21300c31f2c030c62f00c3043c030c10900c32d5c030c04f00c30184176c2ed05f32d9c17cc47905f322a417cc64b05f3131c17cc07b13e90bb604882ed815a0bb603e82ed967e0bb633b82ed88fa0bb626582ed89a20bb61d782ed8c520bb651e82ed845e0bb648382ed80760bb629c88c084272d94109c20d042710ac109c1c3147d083654785e083ff005c0ffc1c303ff01fc0ffc42b03ff2d940ffc46303ff2b3c0ffc31103ff25bc0ffc0a303ff27240ffc45703ff043c0ffc04f03ff07fc106c7cb041b153c106cb57041b0834109cb67042711e4109c8a90427192c109c8eb042701ec109c78d0427084c176c7dd04df0e143f3420d88fa0836356820d89ea28f20ffc9c9147d070e50181c392d62d9203fc01700ff25ac03fca8f00ff2b9403fc0a300ff005c03fcb6500ff01fc0e1c1c303ff07fc106c7cb041b153c106cb57041b2a14106c429041b0c44106c7df041b0424106c20d04df2d9c137c04f04df216c137c80b04df2cfc137c8e704df22b4137c5eb04df134c137c94b04df2474137c2ed04df097c137cb3b07bd07fe5b281ff802e07fe05181ff80fe07fe0e181ff885228fa0e1c861038728d40e1cb67038701f40e1ca8f038705ec0e1c1ff101501fe00b807f885201fe00b807f814601fe03f81c38f96070e2a781c396ae070e4e481c3951e070e57281c388ae070e02781c3841a070e0e1826f862209be48e826f8fbe09be1c0826f96ce09be424826f954209be1e1894a838705d40e1ca8f038704140e1c817038708940e1c22f0387095c0e1c1c304df09fc137c4f304df13b4137c53904df) (ReplayFast.packedGroup 6 0x9440a4c74b02932dc40a4c63702931cb40a4c2470293238c0ff40b3820a02ce00980b3817a02ce33380b396ba02ce17180b38b8602ce2e480b38b9e02ce15880b396e202ce59380b395ce02ce0a480b38166064612381918f96064611d81918a9e06465b2819196ae064654281918e7206464248191931e06461fa8191926606465b3819180fa064659f8191957e08ba059c42901672d74059c2e301671224059c59b0167163c059cb350167192c059c91101672d6c059c6bf01671cb4059c7c101671e7c059c07101670464059cb650167283c059c77901670134059c23b016711bc059c46501670e44059c0b309f505263338149895605265ae814985c605260608149817e0526061814982060526408814996ae05261288149878e052639e81498e96052631b81498292064612381918bee06460ff819184760646423819182d606465b28191923a064603e86a6829312240a4c58f02930c840a4c0d1059904162148105817a04162558105802604165ae810585c604164058105902e041608a810581820416510810589de041650981058aa604164bf81058dee04161878105820a052609f81498af6028a09fc5c3027f173c09fc13f16e1041625581059016041606081058cce041617181058f9604164ec81058a9e041611d8105820a2d9209fc489027f163c16f40bd802602f65ae80bd85c602f621480bd80c202f60b680bd8b8602f62e480bd96e202f658f80bd964e02f618780bd95ce02f631c80bd96ae02f629a80bd8a7a02f608a80bd82f602f639e80bd8e9602f639c80bd909202f605e813f8c6e04fe2a3813f8a3a04fe551813f96b604fe14a813f848e04fe43b813f91fe04fe2bf813f8ed6073a08ac80b022b205c08ac0c1022b05d408ac25704fd04165ab810585c604164058105902e041636981058bde04160828115856a04561118115916604560a9811587be045609f898682030a5c0f840bd8c6e02f65ae80bd85c602f615880bd964e02f657380bd817a04061238101847604065b28101931e0406499810196ce040603e810184520406112810194b60df205ecb5d017b0b8c05ec5e5017b1f0405ecb65017b013405ec69d017b042c05ec8570391004e5ae8013817a004e3a180138e6a004e3a2801382f6004e54780138e42004e51b80138f8e004e0098101801a04060808115829204560a981158246045608c8115823a04560908115832204565ab8115807e04562d28115868e045608a8205890e0816231820588ba08161208205849208160108978832317340c8c5c703232dc40c8c51d128105263a1814980ea2d5a080ca8f0291004e0098101951e04063e38101817a04063a1810196ae040639081018202064610281918322084e32582138b8a2112102c687040b10945b241918e86064603a8b5682032a3c0a440bd817a04063908101820206460c8820596ba0816006820584860d1a0c8c0bd03232d740c8c00d03232a3c0c8c721032328dc0c8c7c7032317340c8c13703231b7c0c8c97f14c504de0b68137856204de26a881682032a3c0a440fb826e0e4a05ec7c7017b28dc05ec721017b004c05eca8f017b142405ec489017b0c8405ec191017b02f407dc10101f703ec5b8419196ba06463748191832208161e3881681f7052407dcb5d01f71f1c07dc48901f70c8407dc60701f7244407dc67701f701ec07dc07501f7080407dc11d01f7048c07dcb6701f72d5c07dcacb01f7169407dc5a301f7283c07dc46301f7135407dc2cf01f71c8c07dc81301f7205c07dc27301f7092c07dc41b01f712ac07dc66d01f72d6c07dc0fb040b22e4102c375040b249c1bc410196ba040654781018f8e04063908101891204061908101946e040628481019502040608081918dda0646377819194c606465298b2a82031f1c080c01302032a3c080cb5d02031224080ca8102031c84080c321020302f4080c149020328dc080c607020319dc080c911020301d4080c21b02030804080c11d02032d5c080c2cf02032884080c27f0203142c080c5ed0203278c5b240bd951e02f65ae80bd8a1202f651b80bd82da02f615880bd902e02f626a80bd94c602f610080bd8dda02f60a4860680ef0ddc5614013802601de51b80778f8e01de5f380778b9e01de2e1807796e201de2c7807796b601de03b80bd8e8a02f639a80bd8e7602f63a180bd8c6e02f619f80bd92e202f62f280bd96ae02f63e080bd941e02f65b280bd808a02f60e480bd871e02f61aa80bd8e1202f600480bd93da158203bc077017b1f1c05ec013017b173c05ec5c3017b2dc405ec58f017b2d6c05ec5c9017b2f9c05ec16d017b1c8405eca37017b142405ec489017b0c8405ecb5d017b1c1c05ec0d1017b02f4080c1090203013c080c19102031e6c080c101040b13d454f41918dde06463768191964606465318a52820305b4080c2130203199413140d18a262d6a05ec0bf017b2d5c05ec0c3017b2d7405ec649017b1c6c05ec15d017b298c05ec20113ad01de3e38077802601de2e780778b9201da009c42900272a3c009c013017b211405ec149017b25ac05ec109017b043c05ec04f017b2d9405ec939017b052405ec721017b1f1c05ec45d017b118c05ec0bd01a31424068c243061902f65b280bd96ae02f651b80bd8f8e02f605e80d1894611e205ecb57017b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ce0f2817383ba05ce0f3817380fa05ce3a58173909205ce2cc817396ce05ce31b817395ce05ce2868173965605ce48c8173933e05ce487817387be05ce11181738ef6158a0a8c7cb02a3091c0a8c95902a305ec0a8c2e302a315f40a8cb2702a32b9c0a84171816605c615e817196ca05c65ae8171878e05c61288171856205c61718171842605c626a817183ca05c60f38171823a05c637b8171849202760bd809d800e0276482809d8e7e02763a5809d954e02765ab809d96b6027603a809c823b2d9408ecb5d023b0b8c08ec2b1023b084c08ec65b023b1d5408ec123023b079c08eca01023b05ec08ec0db023b079408ecb65023b077408ec599023b001c08ec369023b1d2c08ec54b023b0bfc08ecb57023b01141b940db8026036e5ae80db85c6036e15880db8426036e32d80db8282036e3aa80db8d5e036e31b80db8436036e0fd80db8472036e49d80db823e0b32038cb5d00e30f1c038c25100e305ec038c2b100e302cc038cfcd00e30b8c038cce700e3036c038c24700e31f2c038c7c300e31f3c038cd8b00e301c408ec069023b030c08ecb71023b0f0408ec5bf023b3f7408ecb1f023b2c9c08ec25f023b235408ec11d02e313540b8ca0102e3196c0b8c1d702e3048c0b8c11902e316940b8c56502e3191c0b8c17102e729cc0b9c3c302e711ec0b9cae102e712540b9c29502e70b0c0b9c38102e72c240b9c64f02e71fd41f441718fba05c648e817196ca05c64238171903205c61e98171879605c608881718c12073208ecfb1023b171c08ece7f023b17ec08ec17b023b004c08ecdbd023b2d7408ec7b7023b00c408ece17023b18ec08ec2e3023b392408ecf71023b0c8408ec319023b165c08ec89d023b2d6c08ece1f023b3e9c08ec6ef023b1f6c08ec86f023b231408ecd19023b192c08ec911023b185c08ec883023b01d408ec123023b04740b8c2ad02e32d9c0b8cefd02e310040b8cb5702e316940b8c22d02e326940b8c2d902e31d2c0b8c3df02e32dfc0b8c3f302e305c40b9c17304c5030e12380c382f6030e00980c385c6030e06181ef8c6e07be4ac81ef87c607be57381ef964e07be59581ef90b207be2df81ef96ce07be2ce81ef935607be11486f281870da4061c74b018729f4061cb57018700fc08440b585c602d659380b5965602d62be80b58dde02d611680b5855a2442038c0db00e3091c038cce700e32d74038c3c700e30944038c17b00e30ac4038c0b300e3004c038c2e300e302fc038c0b500e3030c038cb5700e31d2c038c07103df196c0f7c2cd03df048c0f7c14103df0fcc0f7c41103df08940f7c57d03df2c7c0f7cb2703df097c0f7c1ef04d32dc4134c64704d3145c134c95504d31f6c134c84904d30f7c134c3c304d32694134c7dd04d32d9c134c80316c907be57381ef92ba07be1f181ef94f611c2038c0bf00e32d5c038c74b00e302d4038c0c300e324b4038c7cb00e3362c038c7cf00e31f0c038c24700e305ec038c2b100e302cc038cfcd00e3004c038cb5d00e31edc038c63b00e30b8c038ce4900e33dc4038cdbd00e30c84038c33500e314dc038c89d00e339fc038c2c900e30794038c1dd00e309a4038cb7100e30f04038c5bf00e30c64038c31f00e33f74038cb1f00e32c9c038cb5b00e3387c038c8d500e31bbc038c95500e33464038c6d500e32124038c07d00e301c40f7c3c303df2d9c0f7cefd03df08a40f7c9a503df2d940f7ced303df0f640f7c42503df07bc137c3cb0ac909a63a582698f9609a6123826982f609a600982698c6e09a6495826996ca09a64e38269954609a6424826995ce09a6593826990b209a65b3822992661f7206dcb5d01b70f1c06dc25101b70ac406dc0b301b70b8c06dc21301b7135406dc65b01b7079c06dc12301b708a406dca0101b7169406dc0db04d32dc4134c5bf04d31594134cb2704d3283c134c83904d31cb4134c37704d30da456140db84d2036e19c80db9576036e0f980db8912036e2c780db8c96036e5ad80db8dde036e06d826f965609be5b2826f9662271a134c01304d30924134c73f04d31d2c134c54f16ad092600982498c6e092610d82498472092659f8b668483271c5b242398a3a08e619f823987c608e65738239923208e64868b2a8453004c114cb5d04530b8c114c2b10453084c114c65b04531abc114c17b045302cc114c0bf0453030c114cb5704531d2c114c2cd04530504114c411045307ec114cb7104531494114c56504532c9c114ca0f04531d3c114c0770e5907ee10d81fb844a07ee19c81fb848a07ee19f81fb8b1e07ee50781fb83f6119210dc57d04372c9c10dc51d1261084e1908213866a12220a9c50d07bd0486054819080d30b8c034c069024304840a9420580c62bc20c8c463032311740c8c0ad0323024c5b94149906605262a48b268097012c0a4c88516e5041617181058642041629b81058e060532069c0d3020b17a4082c935142d02f62fc80bd856a0e32059c429016702f4059c01301672d74059c2e30167199c059c105016702cc0a4c463029311740a4ca0f029302b40a4c1490323028c0c8c9dd03230f4c0c8c09103230644102c7cb040b1de441c4191809a06462548191847606460e48191804613ea0a4c4ab029303040a4c0bf029302d40a4c0c30293040c0a4c81102932d5c0a4c7230293) (ReplayFast.packedGroup 6 0x30e4cf80c3921e030e38280c3937e0f7a05ac0b3016b004c05ac017016b0ac405ac071016b02f405ac805016b2d7405ac90b016b030405acb65016b271c05ac64d016b1a1c05ac96f016b280c05ac977016b146405ac62f016b2d5c05ac74b016b1ce405ac0b50187030c06dcb7101b72fac06dc56501b716bc06dca0f01b718b43ee40c396ba030e06080c39216030e5b280c38d0e030e31780c396ae030e39c80c38e96030e00980c3802e030e06185e4816b1ce405ac74b016b004c05ac017016b05ec05ac321016b0cd405acad3016b084c05ac89d016b030c05ac0b501b72dc406dc5bf01b7083406dc25f01b70dac1ef40bd80e202f605980bd802602f600b80bd82da02f640b80bd84ae02f615880bd96ba02f617180bd82ea02f606d80bd96e202f60a980bd848e02f63e580bd817a041615e810596ca041608281378f6604de09b81738cb605ce357817383ca05ce0eb8173823205ce3aa81738b3205ce2b2817387a605ce1e5817396e605ce01c81c6820b004c082c017020b16fc082c25f020b2c7c082c5c7020b0b8c082c321020b0c64082c703020b2d6c082c9e5020b1f6c082c3df020b2694082cb67020b01f4082c1050ced054e05981538026054e00b815396e2054e2df815384be054e59381538b8e054e038815384ae054e158815396ba054e17181538426054e24481538a12054e12a81538cb6054e11a81538246054e0a98173857a05ce5b2817380ee05ce3aa817386ce05ce3ec81738aca05ce22a817384ea1a3a0a9c90b02a716940a9cb6502a7083452e40db80e2036e00980db82ea036e05980db802e036e0b680db902e036e5ae80db85c6036e06d8153848e054e3e58153817a054e15e815396ca054e0a9817387de05ce3ec817384da05ce5ad817393a605ce4a7817396ce05ce0b981ef826e07be0f281ef8b3207be0bc81ef8ef607be022839882e705d40b9c32102e70cd40b9c70302e722740b9c26702e70e640b9c6b302e727a43bd41538166054e009815396ba054e171815380e2054e06d8153817a054e15e815396ca054e3e58153848e054e4ac815382ea054e00b815382da054e40b815384ae054e158815382a605ce3d98173826e05ce32d81738d5e05ce0f2817383ae05ce0918173823205ce3aa81738b3205ce025817382e205ce573817387c605ce0038173920a05ce57a836e82e32c9c0b8c02b04fd012e21b804b838e012e01c804a82a7004c0a9c17502a705b40a9c81702a7095c0a9c2b102a72d740a9c32102a70cd40a9c70302a722740a9c26702a72d5c0a9c15302e3185c0b8c0b502e32d9c0b8cae702e30aec1f141538026054e19081538e06054e133815396ae054e0ba815396ba054e17181538a6e054e08281538592054e03d815380fa054e0f2815383ba054e0f3815396ce054e2cc81538576054e0e381538c6e054e1f18153809e054e57381538bde054e5958153921e246205ec7cb017b091c05ec013017b005c05ec16d017b205c05ec90b017b030405ec115017b2d9405ec54f017b00ac05ec64d017b1a1c05ec96f017b2c7c05ec25f017b115c05ec97f017b013c05e40db80e2036e00980db82ea036e05980db802e036e0b680db902e036e12b80db8562036e5ae80db85c6036e10980db826e036e32d80db8d5e036e0eb80db8246036e08c80db82a6036e15e80db94ca036e5b280db8eaa036e06d81718fb205c63f2817182e205ce13f8173805605ce58f817384be05ce1ef8173935205ce4d281738c2e2d9a0b8cb5b02e310dc0b8c0d302e30b4c0b8c46502e306544d840db80e2036e12b80db8026036e5ae80db85c6036e05980db802e036e15880db8426036e32d80db857a036e5b280db8246036e0f380db83ca036e0ba80db82e2036e2e680db8056036e2c780db84fe036e06d817396b605ce21b8173800e28ca0b8c95902e32c9c0b8c25f02e32b9c0b8c5a902e30f8c0b8c97b02e3001c0b8c90502e3193c0b8c54b02e314640b8cb5b02e3065c3ce415382da054e4858153822a054e5b281538056054e4e381538d7e054e5968b2680e302cc038c01300e3005c038cb5d00e305b4038c81100e30f1c038c80b00e30944038c17b00e30ac4038ce0700e302cc038c2e300e301c40a9c2bd02a72d940a9c17102a72dc40a9c5bf02a7171c0a9cb1f02a7097c0a9c07702a7091c0a9c7cb02a7054c0b9c06902e705cc0f7c4d503df196c0f7c1e503df07740f7c1d703df04640f7c75503df16640f7c56503df0f4c0f7c3cb03df2dcc0f7c039038d05ce1908173863205ce381817396b605ce30b817393ca05ce234817396ce05ce4d283de82a70af40a9cb6502a72d740a9c3c702a7004c0a9c2e302a7054c0b9c6af02e713540b9c65b02e707940b9c1dd02e7075c0b9c11902e71d540b9c14102e716640b9c56502e708940b9c3d302e70f2c1ab41538026054e18c8153820a054e5ad815380ea054e03e815393ca054e234815396ae054e0a98b6680ef16fc03bcb2700ef0ac403bcb5d00ef0b8c03bc21300ef196c03bc75500ef200c03bc56500ef191c03bcb6700ef1a3c03bc83900ef22ac03b4171816605c615e817196ca05c6128817182f605c60b68171802605c65ae817185c605c6532817192b205c60b88173848e05ce0a88173839605ce1168173844a05ce1bd817396ae)) (q (ReplayFast.packedGroup 6 0x28bc059ca230167170c059cb71016721dc059cb5b01670914059c98b01672a3c059c0b3016b14ac05aca03016b02d405ec845017b2d5c05ec739017b212405ec637017b0fd405ec547017b2a8c05ec37f017b266c05ec8d9017b283c05ec485017b245c05ec3b9017b0d6c05ec199017b06a414c40b5931602d60bd80b58b8a02d64be80b5829a02d62a380b5856e02d642480b594361572059c4890167170c059cb71016721dc059cb5b01672d74059c1d701670774059c16d01672d9c059c07d0167148c059c13f01672044059c3c701671e74059c78301671574059c1950167037c059c18101672be4361409d82da027601c809d945e0276511809d96ba0276171809d813a02ce05980b5951e02d640b80b592aa2612059c16d016728d4059cb67016728bc059ca23016707f4059c5cf0167170c059cb71016721dc059c58f01672a84059c80b01672054059cb0f137502760b6809d80ee02765b2809d8072027651a809d96ce02760fe809d96ba0276171809d96b60276383809d813a02ce54780b3901602ce15e80b3938e02ce55080b3939202ce28c80b3842602ce24180b3835a115a04ec16d013b2d7404ecb5b013b1c1c04ec013013b0b8c04ec039013b07f404eca35013b2d9c04eca8f013b202c04ecaa1013b084c04ec07d013b05d404ec863013b165404ec1dd013b151408a4077807201de51a807796ce01de009807780fa01de511807783fa01de5ae807785c601de4e58077927601de3298077879a01de4018077869601de5ab807788ca01de03b809d82f60276424809d87ea266a03bcb7100ef05b403bcb5d00ef0b8c03bc077013b21dc04ec09d01671224059c9c507f902765b8809d90ee027651a809d96ce02760fe809d94e20276550809d9016027640a809d953a02763ed820480ef28d403bcb6700ef01f403bc1fd00ef0f3403bc3b900ef055c03bc65300ef24ec03bc34f00ef05b403bca2f00ef288c03bcb5d00ef0b8c03bcb5b00ef1c1c03bc077013b2a3c04ec80b013b205c04ec959013b271404ecaa1013b0f8c04ec213013b142404ec26d013b124c04ec9350a5901de5ad80778dea01de2e7807782da01de5ae807796b601de383807785c601de5478077901601de5508077842601de2e2807781a62ae201cca8f007101c62a4859280d3047c1c7404b9ec6012e4ad8f64807302cc01cc0130073005c01cc2b1007301c401cc0bd0073201401cc7fd007305ec01ccb5d00730b8c01cc0b500730af401ccb650073030c01cc09d00732dc401cc5bf00732c7c01ccb270073097c01cc0770073091c01cc7cb0073012c01cc97f007300e4034c24b00d326bc034cb5b00d301d4034c07d00d32794034c95500d32d5c034cb6700d32124034c50d00d3289c034c3d700d31a14034c3df00d32444034c12500d31d54034c66100d3191c034c5e7122900e65ae803980d200e617180398f6600e632d8039859e00e608c80398eaa00e60f2803983ae00e62b280398b3200e61e98039879600e65b980398072071a03bc0b300ef004c03bc01700ef027403bcb7100ef16fc03bcb2700ef171c03bc0b500ef0af403bcb6500ef02f403bc07100ef2d7403bc2e300ef166c03bc26700ef2d5c03bc73900ef01dc067c271019f092c067c911019f2d6c067c755019f2554067c647019f06fc424409d81860276059809d816a027615e809d96ca0276009809d802e0276158809d817a02760bd809d80e202765ae809d813a033e02580cf819e036e2be80db820a0542067c959019f05ec067c2e3019f072c067caa1019f2d5c067cb67019f2124067c50d019f2b9c067cb2b019f05c4067c99f0e31012e3e5804b848e012e5ae804b85c6012e138804b8d5e012e32d804b859e012e491804b8246012e08c804b8eaa012e0a0804b83ae012e0b5804a813b030c04ec0b3013b02d404ec2bd013b2d9404ec071013b02f404ec7fd013b2d7404ec2e3013b033c04ec0db013b092c04ec5a1013b027408ec02b020b1ce4082cb57020b292c082c5bb04cd036e5ad80db90ee036e45180db8f5a036e3528394813b256404ec2bd013b2d9404ec013013b005c04ec2b1013b2d7404ec2e3013b092c04ec5a1013b0b3c04ec02b013b079404ecb27013b2b9c04ec3e3013b212404ec369013b027406dc2ff01b72d5c06dc33901b707d406dc5d301b705f413340cf8186033e05980cf816a033e15e80cf8026033e00b80cf8562033e05e80cf80e2033e5ae80cf85c6033e06780db84e2036e5ab80db859e036e39c811c818702cc061c0b501870af4061cb650187004c061c017018701c4061c0bd01872014061c7fd01872d74061c2e301870c84061c33501871c0c061c26701872d5c061c0c301b72dc406dc5bf01b70c6406dcb1f01b72c9c06dc25f01b72d6c06dc95501b7212406dc3d701b7030406dc91101b7185c06dc97f01b7049406dc75501b72d9c06dc64701b7269406dc91501b70e2406dc68501b7179c33040c396ae030e39c80c38e96030e19a80c38642030e44e80c38e1e030e10980c38f9e030e3e180c395a6030e15e80c396ca030e40280c382f6030e00980c385c6030e4ac80c394ca030e31b80c382a2030e42480c39542030e11680c386f6030e00480c395ce030e5b380c383ba030e0f380c38b32030e59580c39232030e4d280c38ef6) (q (ReplayFast.packedGroup 6 0x2a65ae80a9802602a65ac80a98e2202a621480a98aaa02a61f780a9906602a613b80a989ea02a654b80a9821202a627880a98f7602a602380a996ca02a65b480a9856e02a616980a982ea02a647b80a9839e02a629a80a98e2202a621480a9821e02a65ae80a988ba02a623180a9817a02a61e480a9812202a605482d996e60b664a4811c81532d74054c1d7015302a416542d396ae0b4e00982d396b20b4e36f82d3946e0b4e3e382d38c7a0b4e39b82d38f6a0b4e37384c0856f004c15bcb59056f1c4415bc429056f042415bc7bb056f2d9415bc2b5056f2da415bc247056f10a415bc535056f206415bc939056f0dfc15bcb35113d07ae5ab81eb96b207ae33e81eb87be07ae4dc86fa815b13b4056c013015b2d64056c711015b10a4056c555015b2d5c056c2b5015b2ba4056c713015b1c34056ca97015b2da4056c239015b0adc056c637015b28bc056ca19015b284c056c6e7015b1bac056c2d3015b091c056ca75015b29cc056c175015b08ec056cb65015b22bc056c1eb015b013c056c14d015b071c056c533015907ae5ab81eb91d607ae15f81eb8ac607ae0f582d98ace0f7a169cb6905a728bc169cb6705a710a4169c3d105a714d422e42cd85360b360d6810a856f13b415bc429056f13cc15bc277056f2d7415bc2b5056f2b9c15bca97056f2da415bc239056f2d9c15bc2b7059b14d422e42b796d20ade50782b7879a0ade5b282b7856e0b360fe82cd946e0b3651782cd87c60b360ba82cd87ea0b364f782cd9592153215bcb69056f263c15bc9fb12390ad615b82b485832da4160ca0f05830f34160caab06fd0ad600982b596b20ad627b82b593520ad64d182b588520ad616082b5856a0b3629a846285832d74160c01305832d64160c711058310a4160c277058313d4160c4f305830c84160c725058321dc160c4cd05830344160c2c116b50ade00982b796b20ade5ae82b78e220ade21482b784ee0ade27a82b789e60ade15b82cd86420b3639282cd90ee0b3606882cd96b60b3626682c18a960b060ae82c18e92259a15bc4ed056f2a5c15bcb27056f2da415bca7109110ad627a82b594aa0ad639482b588a20ad60c082b58b5a0ad62d382b580060ad6541824e855b2da4156c999055b2c0c156cb7d16c909be426826f8d622d6a134c9a91061099e5578ae484c7112c4a441c58852117205ec711017b10a405ec0bd08c506ae0e281ab83560f8212ac0d9021d092658188508473004c11cca2716b108d657c821b889e118a106c45f041b113c0e542059d9624020fdcb0716b507be39f84ba83972be40e5cb730397112c22f41bf80f206fe5ab81bf8e2228320c0c42903031c8c0c0c5c308c5030616e8b14815b10a4056c0c7015b2d5c056c615015b28ac056c45d015b283c056c619015b091c056c93f015b0304056cb59015b0604056c04f015b2da4056c1c7015b127c056c4a5015b118c056c0ad037f02440dfc1cb037f06fc0f7cb6703df28d423c41cb85ba2d720dfc07d037f25240dfcb9d037f07641164181848e06064f0818196be0606174858a82fb196c0becbbf058d05ce5348b6682e31c240b8c16f0bed05b6406836082d700fc08441538856054e2148153884a2cba0a8c1fd0bb10536027814d8d6a04220a0c4a9039104fe38481c8826f05bc2a64125951e205a091ca97024700ac405411d83c608ba08dc02b1021046608d87ea822b0f343ca41058a22203a06dc81d15c1004e0098b6881a7004c5b440cf82f6033e0ba880a8187207c70f40bf80262da205eca3d021d02ee21580bb885211ea05aca23016b06fc34f40b3940e1b5a051c4030449027659b8b7080fb0bb40e3407792d601de2b7823a80c31f64030c739102900e60bd803982ea205200bc847002f283c41c40138026005e21580178852005e23d80179406005e2128b64802700e4009ca3500272d9c009c013002f01f400bca23002f2d7400bc2e3002f01dc00bcb65002f027400bc01700c30184051c4630147028c059c0b3016b05ec05ac861016b218c05ac595016b091c05acad3016b077405ac98b016b2a3c05ac243016b02d405dc4890177171405dc0bb017b131c05ec251017b20743c740b5848e02d60fe80b596ba02d612180b58b8a02d60a680b5856e02d616080b5926a02d62ae80b5859a02d609380b5823e1212059c01301672d74059c2e301670274059c061016712ac059c0770167028c059ca8f01670304405409d80ee02765b2809d8072027651a809d96ce0276009809d80fa0276517809d944602760fe809d96ba0276171809d813a02ce0bd80b390c202ce43180b3889a02ce12380b383ae02ce05980b5951e02d650180b5857a02d64e380b5816a02f65ab80bd817e02f623e80bd823202f624580bd817a030e24380c386ba030e08880c38042030e51e80c395f2119205ec039017b288c05eca2f017b027405ecb5d017b0b8c05ec17b017b218405ec247017b02cc05ec077017b2d9405eca03017b2a3c05ec9c7017b02d405ec03f16ad02d654780b58e7202d642480b58e9e02d655180b5941e02d62b28b70816700e4059c01301672d74059c2e301670274059c17b01672184059c3390167091c059c4890167218c059c1d701670774059cad3016728d4059cb67016701f4059c595016707f4059c44d016701dc059cb650167) (ReplayFast.packedGroup 6 0x9ce70b827390de09ce4418273880209ce007827390f209ce43e82739d9609ce44b8273840a09ce23682738bba09ce362827399fe0fe2133c27504cf0e0444542638cc6287a12ac30916b9020e04182188493173c124cabd0a1107b67b8846683c30ec423241db90fe39220e5c2dd0397152c3e2410583da04160f0898a81ff2d9c07fc46501ff055c07fc3b901ff0eec07fc07b01ff1b4c07fc9c10925035e5b380d7935629aa056c9b90d71029e39d874681072d64041c9a9010719cc37c401d96d2007600e808384ee020e27680838026020e5ac8083952e020e11c808396ce020e05680838e22020e44a80839126020e2e780838852020e08280838106029e0fe80a79446029e51780a788ba029e21480a78b9e029e50780a7879a029e1e480a7879e029e5b280a788c6029e06b80a781fe029e12180a782ea029a06bca0901af010c06bc0ff01af155406bc24301af05d406bc8e901af024c06bc9f101af279c06bcb5701af1dfc06bc03501af1ccc06bc10b01af0ef406bc0e51069029e04980a7927e279a041c10501072a5c041c4ed01070074041c0ad0107004c041cb59010710a4041c5cf01072254041c23901072d9c041c2770107284c041c083014f1b9c053c1c5014f118c053c017014f03fc053c0cf014f090c053c093014f1f14053c0a701ad04162768105802604165ac8105815a041638881058852041600e81058b9e041644a8105952e041611c810596ce041636f8105946e04160e28105960604164d98105849204161e88105816a04165b2810593de04162aa810585a60f8a073c94716b902f62e783468107020c50940ad803a02b62e780ad815a02f613b80bd868202f605e80e7815a039e4a680e79146039e00e80e789da039e04980e78666039e54b80e78472039e5b380e784ee039e27980e78f8e039e0ba80e78f8a039e05380e781ae039e24f80e78a962d7206bc27701af2d9c06bc17501af1f1406bc01d01af173c06bc42901af117406bc1c701af00d406bcaf901af078c5ae40bd803a02f62e780bd8852118a056c01d015b173c056c321015b09dc07f408986420226391808996e2022643b80898e4a022649a80898ed2196a041c5cf010710a4041c9b301072c0c3a0401d96ba0076276801d952e00765b4801d847200765b3801d803a020e0418aba803b022400ec175003b0074056cb71015b020c056c277015b13cc056c7c5015b152c056c4cd113902265b48089952e02262768089803a02265b880898106022613b808989e602263e380899582022644d8089906602261908089899a02263928089859e02262a58b5c803b14d400ec083003b022400ec01d015b21dc44e401d815a0076276801d81060076284801d848e007613b801d89e6007654b801d8a4e00765b4801d847200763e3801d96ce00760ba801d8f8a007600e80bd893e02f62a58b5c803b142400ec7c7003b091c00ec7c5003b073c00ec1c7003b123400ec0a5003b007405ec89d017b0c8405ec5b1017b147c05ec0a9017b27ac51040ad810602b628480ad8f962da2044c083011309dc044c4f5011313cc044cb5b0113143c044c089015b02b405ec247017b02f406bc17501af137406bc27301af035c073c31916b9035e5ad80d783f6035e0c482a2817b13cc05ec4f5017b09dc05ec083017b2d6c05ec50f017b022405ec0ad017b1f2c5b440ad96b602b644d80ad864202b639280ad8f3202b614e80ad96ba02b618980ad8ab223c2044c08301132da4044c089015b1f1c28440a9889e098a044c0890153020c55d408982ea022604480a9864202a654b80a989da02a65b480a9847202a65b380a996b602a628780a984ee02a627980a98f8a02a605480ad84e607ea054c70901531234054c1db0a3d022644e80838152020e27680838026020e5ac80838112020e5b880838b86020e38880838852020e13b808389ea020e54b808396d2020e11c808396ce020e0c080838172020e12a80838212020e087808381ae020e0428083810602b602380ad913e02b65ae80ad864202b616880ad83ae02b60f181ca815302a4056c4ed015b004c056cb59015b0224056cb71015b1c44056c429015b09dc056c4f5015b2a5c056c247015b2da4056c239015b1f2c056cb67015b0604056c175015b000c056c0f9015b02e4056c255015b1f14056c23b015b0424056c10f015b259c056cb65015b011c056c0d7015b2d6c056c0ad017b284c05ec9a9017b268c05ec3df017b206405ec2a704cd02b60ba80ad8b8602b621480ad93d602b65ae80ad80d602b60eb81ca815302a4056c7c716d102a627680a9802602a65ac80a98e2202a627a80a9811202a65b880a9952e02a60c080a9817202a621480a98f7602a65b280a98aaa02a605480ad941e02b63dc80ad96d202b64f780ad93f602b616980ad816a0f8a054c08901532dc4054c4290ac9022613e808996d20226056808996ba02260548089802602265ac8089856a02264198089817a022609d808996b6022612580898e220226214808984ee022627a808989e60226087808981ce022653780898ada022659a8089859e022632d80898582022608280898112119205ec7cb16d102b627680ad952e02b65b380ad84722da2054c4ed01532a5c054c0a9015b2d9c056c23916d102a613e80a989da02a615a80a9815a)))) (q (q (ReplayFast.packedGroup 6 0x53e361814f805e053e058814f9292053e3e4814f888e053e3a488b4821b211c086ca050e6101162e38044819f211c235404596e201165ae8045801a01160678045808a04362e6810d8b9e0436086814f85ae053a152c4b7054b2c6c152cd7d054b364c152cdad054b1e8c152cda3054b139c152c2a5058733f4065414f8abe053e570814f965a053e3cf814f848e0d12086c0cf021b0fec086cb59021b0ffc086c5cd021b157c086c5cf021b26ac086cb67021b26a4086c9a3021b0114086cb71021b053c086cb5d021b0034086c339021b11ec086c47f021b0cdc086c843021b2564086c519021b0b0c086cb2d021b2d6c086c5cb021b1e7c086c395021b2254086c10d081b2adc206c6cd081b120c206c24b10210436314810d8cb20436112810d96ae043638f810c87ff033c1ffc5cd163d01164f6804593f201161fd804596b201165b88045829e01161f18045940601165b28045940a0116423804596ba011602283ff8cf60ffe5ab83ff84861872022c26d008b0b54022c243008909b6405826d84a22042022c629008b211c022c39b008b071c022c1cf008b0114136cb5704db2124136c0ff04db205c136c63f04db0d94136c7d904db2d6c136cab716cd053e2e686a081ff2d5c07fc73901ff205c07fc26d0bf1033e5ae80cf87f6033e5ac80cf83fa033e51b80cf946a033e51180cf96ce033e16b80cf87fe033e12180cf8cb2033e5ab80cf819e03fe07f814f86ca053e4f6814f878e053e424814f902e053e136814f873617e207fc5cf01ff0fec07fcb5901ff2d7407fca3701ff0b5c07fc1fd01ff28d407fcb6701ff196407fcb5701ff0ffc07fca2301ff003407fcb7101ff210c07fcadb01ff256407fcae101ff2d6c07fc3c701ff212407fc51901ff0b0c07fc70701ff205c07fc29d01ff1f9407fc26d01ff202c07fcb5b01ff2b6c07fc3d501ff2d9c07fc40d01ff173407fcb6701ff0ccc07fc2a701ff0f7c07fcb6501ff0fc407fc14f01ff0f3407fc0ff11e110364bd840d8b82103619983de87ff2d741ffca3707ff0b5c1ffca3507ff2d9c1ffc1fd07ff0fec1ffcb5907ff19ec1ffc65916ad0fee5ae83fb801a0fee17783fb80260fee121834487f310ac1fcc6b702110f5e5b383d79dfa0f5e47d82fe810f021c1ebc35d16b10ae633883d680eb01d415cc07905732d6415cca2716cd0a565938295963e0a5614a82b887b32bdc1ecc80b07af12ac5ac43c794460f1a1eac53f07ab10ac56d43c7945e0f8a189c31316cd0476033811c877b021421743a38c021aa21d0c6870b6d030e0618e208737013c1cdc84707371df40e343998f8e2da21cac7c716d10e4e25e8e48815b2684056cb57015b1484056c67d01590e3654b838d803a2b7a1c5c96f07170a9c1c5c5cb15e50e2633d83fe87072a8c1c1c9f315c90df6193837d865612b21bcc84f10150dde5af837785e2162a1bac70903a10dce547823886df0564231436b91f20d9603d83658c7a08921b0c4250fdd0d7e5af835f86420d7e44f835f96be0d7e3e38b6886bb33fc1aec82519f9064e24681938326073a1abc18f06af2adc1abc70906af1b0c1abc3bb06af0e6c4a44355951a0d564d48b1e86a72a341a9c9a916490d464bb8950869f24d43a4434188760d060ab8341887e254a19aca8b13190cce4d184ae862701e41af409d9eca02762fd809c8623037c085430f81aa0c3e15b83a0861b18443054309896e0c2658d83099afa0c266c983099b5a0c263db8b5c85f7220417dc4d905f7391c17dc86505f71edc17d43059d920c1676083059dbe0f520d2cb59034b1b040d242ff88660bfe25b82ff96360bfe6be82ff9b260bfe6d982ff89660bfe70b82ff90de0bfe25882ff9c260bfe43582ff89c60bfe20082ff96d60bfe70782ff90ca0bfe26c82ff83b62d8a17cc04705f3091417cc07305f30f3c050427396b609ce18b827381be0a820cac035032b06540e441ed886607b625b81ed963607b66be81ed9b2607b66d981ed896607b670b81ed90de07b66d681ed896207b670981ed90d607b627181ed880207b65b581ed9c1e07b643281ed89b207b64e781ed840a07b676381ed85d207b677b81ed8eca07b600781ed89ca07b643e81ed919e07b623681ed8bba07b613981ed99fa07b618281ed87f607b61ac81ed9de607b217acb6705eb0f3417ac3490d850bb65df822a85d33b74174cedb05d32ac476042e38c462d9a16fc2e513690956172825485b301e432b42b78bf60ade4d68b7084f301ec13cc24704f307f413cc7ab04f1087e190821f819a087e3a4821f9512039a05fc04f017f00fc05fc975017f2d5c05fc63f017f013405fcb65017f22a405fc563017f18c405fc807017f02fc10fc9ab043f1bec10fc21f056f2da415bc04d056f2d9415bc933056f17cc15bc415056f0cac15342b5884a0ad61e6845c8233237408ccb1b02331ffc08ccdb10233155c08ccd7d0233364c08ccdad02332dac08cce15023321ac08cc86d0233387c08cce110233126c08cc99702310a8e23a877e842f085c151c2210df509f65ae827d9c9209f63db88a484ef2d9c13bc3cd0ba509ce25b8273963609ce3ff82739b6209ce2ab82739c2609ce4358273910209ce4e782739afa09ce6c982739b5a09ce5b582739c1e09ce432827390fe09ce59082739d8e09ce76d82738062) (q (ReplayFast.packedGroup 6 0x5d405ec10d017b27ac05ec97b017b25cc05ecb1f017b209405ec84102f902de16b8b5c8167007c059c5c50167090c059cac701670c8405e4083803e020e2e2808396ba020e38880838e2e020e5b880838486020e2e38640803f091c00fc399003f1f2c00fc629003f06fc00fc9a3003f26a400fc9ab003f2d9c00fc083003f007c059c2bd01672d94059c92301670f34059c1df016702cc05bcb5b016f279405bc263016f0f7c05bcb5d016f19fc05bc2dd016f013403e40b396ce02ce55b80b392862bd200fcb5d003f1f2c00fc247003f007c059c629016725f4059c23b16c9007e041801f837e007e4d5801f96ce007e4d4801f9346007e3e5801f8c52007e123801f8e22007e059801f96b6007e342801f803e02de0e380b7809e02de35d80b78c3a1e0200fc685003f0e6400fc247003f127c00fc4a9003f129400fcb65003f152c00fc22f003f08ac00fc2b9003f0b5c00fc4cb003f1aec00fc421003f262c00fc615003f013c00fcb71003f2d5c00fc5f7003f170c00fc099003f007c05bc01b016f02dc060c3af159502ce04180b3837e02ce4d580b396ce02ce3e580b38c5202ce1cc80b3848e02ce38880b389ba02ce05980c1894a03060e580c18a96030611780c18456030615c80c185ae030626580c1956e030640880c1913a03060b880c18286030619080c181fa030640f82a08167020c059c1bf016726ac059cb6701671f2c059c62901670e64059c2470167028c059c4030165020e0df80839356020e5b380839352020e3e580838c52020e3e180838732020e12380838e22020e5ce808380f2020e035808380e6020e5ab80838cde020e06080838106040e148810388fa040e1348103858a040e180810385c2040e346810385e6040e5ad810395be040e11d81038852040e5b28103820604ae1ec812b902204ae136812b950a04ae5ae812b85aa04ae059812b8fee04ae3e2812b936a04ae3b7812b83ae04ae5bc812b860604ae08b812b96e204ae31b812b8ea604ae573812b909204ae4f78916822f170c1064103871a040e5ae810385ba040e2c38103936a040e08181c6810706fc041c01301071c44041c07b010726ac041cb67010701e4041cb57010719bc041c24701070e64041c7cb010726a4041c0c1010718a4041c71f0107020c08bc811022f2d7408bc6bb022f0b7408bc7c5022f077408bc1e5022f24ac08bc97d16c9030603c80c196ae030633780c1973a030631480c18e22030630a80c1809e030630980c1873603065b280c1834e03060e380c188a2030625380c18e3e030640880c181822d72059c1bf016726ac059cb67016726a4059c7cb016718a4059c7cf01671f0c059c3990167091c059c7110167004c059c2d901670b5c059cbbf01670b74059cb5701672274059c22b01670f64059c66f01671ce4059c321016701ec059c06b016701cc059c81101671ae4059c14301671c7c059c221016708dc059c4750167045c059c2c7016704ac059c6c9016702cc229c47d08a71854229c61308a511f64b986ba816709a4059c69301671a34059cb5b016702cc1504475934611d6123847594f211d653b8475878e11d622884758c2611d611d847596ca11d637187bc837f18a40dfc399037f091c0dfcb5d037f11d40dfc239037f2c7c0dfcb67037f07f40dfc1bf08f30bb4112447596ba11d63e584758c5211d61cc8475848e11c61728471802611c631a847180f611c61b5847180fa11c601f8b5688df0d1c237c04516d111ae066846b941e11ae5b4846b891211ae190846b8c8e11ae232846b96e211ae51e846b828e11ae392846b8e9211ae0ac817c88d31594234c361116d06ae5b881ab96b606ae0ee81ab8a9606ae0d584698a2a147a0d3c1c7034f069c0e844679b26119e6ca84679b16119e3ae84e688af0ae4408445581da115607c84558172259a1c9c4310727139c1c9c7eb0727126c1c9c80107250d1e121834688a71144229c77908a705ec229c84708a72d94229c04d08a72aec0e3445191ca2b6a227c2a70c990b661cc82d9848e0b6616c844f977e103a226ca8f089b11fc226c81d102506e638481b996b606e619081b9868606e643b81b9812a06e208dca970235112e123844b8946112e2b2844b923e0baa21bc56516e110d64be847a88232a5c208442f8d0e1172211c42515d9106e1de83dc83731c240dcc3e103732d6c0dcc3430371105e5b484179446105e41c8417941e117220ac1e3044d104621589d0881b0f8c206c84915fd0ffe45d884887f73f3420340d381a62da20c6cd73031b06346ba42e99d8e0ba21dcc95b10a90e5629e81c686830d045b3405180be01421c3c3990b89021e1448086868b20cc592430396b60c0e0cc876c85ff2d7417fc55b09290b565ad82d596ba0b5612e848e846b0c2417f420d846a083205ac0b516d1099e59e826680ab0b54181405180aa01420c9c161032508a61148b688677058c42943398856260a12ac25516b905f60be8b5c810f0a3404342ef8ffe0bbe3d0886681a7034c177c2ef16bd055e1dc815785ea055e0ab83dc821b1934086cadb021b04345b2433796ba0cde006833785ae0d1a177c01305df2a3c177c04505df090c177c2ef06750b0e1e682c3884a11720a7c037029f0384085404996ce01261e680498682012654380498092053e1c3814f8776) (ReplayFast.packedGroup 6 0xb52246c63f05a9122e37582d4890f1b9416a447d8dce0b5223ac71305a911c638682d488df1c4416a44578cd60b52229c66905a910d633d82d48273034c09c44218db60b52209c6c105a9103e36782d487c31b7416a43d38db20b521dbc0d30d710ebe06986fc82ef0b540bbc177075f19ec5ab4231806a08c6011810a81070b54041c231010708b4041c07901050e6e06986f8871b01145b440558486015643b805596ba01565b880558b8e0152176c07b05db05ec176c2ed06f5004e5b4801385aa004e547801280d3104c034ca2d00d301a408442bd809a0af61a182bd928a0af615e8b5a868f2bf41a3ca97068f210c5b840dd87ba037635580dd81ba0442180c5cd068d0546507815085c70b54171c429109d09ee1728b5c84bf24e45b44137803a09fa055c4290741028616a80a18cf6028619780a1865a103203ec06f00fb0f4c050400d801a01f6196807d867a01f61e38b68801b0b54006c27b001b003403ecb5f00fb2a2c03ecb6500fb27fc03ec30100fb001c03ec47b00fb10d403ec47f00fb114403ec62900fb10ac03ec51900fb01f4055c25f0157172c055c13701570b54055c38b01572044055cb5b0157050c055c7090157120c055cad303a101f616a807d84f601f6545807d96ca01f64ff807d801a01f65af807d88f601f6215807d88a201f623f807d96ba01f6180807d85c601f603e80ab848e02ae55d80ab83aa02ae56980ab891202ae5b480ab8f3e02ae38680ab927202ae179826680fb0b5403eca8b00fb18a403ec0ab00fb27fc03ec47b00fb114403e40ab85aa02ae54580ab93fe02ae055838d87120e363a2838d96020e365b3838d96ae0e362f8838d818a0e3603c883e85c709ec171cb6505c727fc171c43505c711ec171c42b026f2da409bc555026f2a145ab407d85aa01f6172807d952601f6314807d800e01f60d3807d83a201f603e81378a9604de09b82e38e120b8e03d82e38f8a0b8e50a82e396b60b8e5b382e387160b8e45382e38526249a13dca9304f72d9413dc01b04f7003413dcb6904f727ec13dc32d04f70cf413dc3c70133091c04cc09904f7172413dc5c304f7122413dc79f04f72bec593409996d2026613d81d480370b5400dc00d00370c0400dcb6500370cb400dc32f00372d7400dc38d00370b9400dc2dd00372efc00dca9b003718a400dc1d100370edc00dc2e30037212400dc7450037071c00dc2d500372d5c00dcb5f003718a400dc98b0037026400dcb69003708e400dcb67003701d400dc40f0037006c1cdc3af03890b8e16a82e383a20b8e54d82e389760b8e06282e38cf60b8e5ab82e38c3a0b8e42382e393160b8e5b482e387360b8e04c82e287b318741ecc09913150ede16a83b795360ede18083b78c520e521c6c2d5071b0c041c6cb65071b001c1c6cb5d071b2a4c1c6c387071b18a41c6c1a7071b071c1c6cb69071b152c1c6c3e1071b211c1c6c099071b0edc1c6c745071b0e341ecc7c507b32d9c1ecc5c9144d0ede19683b7867a0ede1cd83b796ce0ede3e283b7897e0ede36383b796ae0ede2f883b780f20ede1b1801a8737229c1cdca310be10e3616a838d86020e36006838d95260e361c3838d800e0e360bd838d834e0e361f0838d812e0e360c5838d96ba0e362a5838d96d20e360e3838d96be0e36196838d865e0e36424838d8e8a0e365ab838d94b60e363e2838d823a0e36037838d96ce0e3611c838d83720e36381838d88520e36084838d82420e3633c838d88c60e36064838d947a0b421c3c1d1070f07241c3c49f02dd00365ae800d85ae0036549800c866b091c19ac243066b227c19ac877066b06045b8430383c60c0e0eb830395f20c0e30d846086032d94180c03f06032d5c180ca8516d10bce2e482f38b7e0bce5b08b7085c3034c68b42d596b2034a162c009081908a63168228858721dc58242bd8f220592140c599039109de0d3827783a209de04b87e084d32d7c134c3990911098e0a1865a82cb24ac0b2c16515e908ae0f2872683bf3aec18241bf8fe221a20d5cb670357134c13b4171919a2d5a095cae3096102060408b68821b2ca4086cbff02350036086800d868e00360068b5c821b01145b44103870e2d7a07ecb5d01fb2a3c07ec2d701fb003423740c196ca030650180c18bb603062ea80c18ba203061e380c196ea030648e80c18502030652780c19206030619a80c1915e03062f188ea817b271c05ecae1017b2d9405ec847017b28140d1404982ea01265b3804993a601260d1804986c2012655b8049831e012205bcb67016f0edc05bc3bb016f0f244a440838f7e2d5a00fc045066d004e00f8013958e004e2e280138642004e00980838b9e020e0418346816726f4112408385ae2d72009c013010726ac041cb670107007c041c5c501070af4041c04501070b0c5b240138106004e00f80138b8a004e1218013958e004e19080138e22004e00980b3816e02ce02280b396ba02ce15c80b38df202ce03d80b3816602f61ec80bd88ae02f613680bd82f602f61bd80bd8f5e02f60a180bd93d602f611780bd963e02f626780bd8ae602f623880bd8fae02f60d580bd83de18da059c7110167004c059c08301672d6c059c01f01672b1c059c5c5016702dc059c0b3017b2d7405ec2b9017b1be405ec07b017b1bfc05ec243017b0c8405ec24b017b))) (q (ReplayFast.packedGroup 6 0x55609b81558b2205560bf815583c205565488155828a17f209bc54b16b9028e54780a3902e028e35088488133013404ccb6501332da404cc0fd0133019404cc247013301fc04cca03013310a404cc23f013305d404cc03f01332d5c04cc4f30133011c04cc0350133095c04cca8f0133205c04cc7430133122404cc72501332dc404ccb5d013302fc04ccb670133118c04cc0990147045c051c0a9014707f420a407f8b8601fe54a889e80cb05d4032c13700cb02e4032c0cd00cb01fc032c0f500cb0194051cad301470cd4051c1ad054101960ba8065951e019603280a38b92028e5b480a38472028e5b380a385f2028e2e180a396e2028e09b80a381fa028e21480a3806a028e07a80a396ba028e05181558b1e0556109815596b60556150815581a205560c781558e9205560ae815583c605560a2815588ca055657c81558252057a051c175014704dc051ca8f01470194051c5c901472da4051c23901472d9c051c2f9014700d4051cb5d01470e64051c7c50147078c051c1d701470514051c0f5014710a4051c4650147283c051caf90147028c0aac74902ab04a40aac15f02ab0abc0aac43902ab0eac0aac3ad0449028e0ba80a3826e028e00e80a3951e028e03280a38b92028e5b480a38472028e5b380a385f2028e01a80a38b86028e06380a3809a028e5b280a396ba028e1cc80a38f8a028e0f180a383ae028e0a280a38f96028e0f280a383ba028e4c580a3839e028e07a80a396e2028e35080a3818a028e21480a387e6028e051815582aa06a64f581a983c206a62c881a98a9606a60de81a98376102a0aacb6902ab2d5c0aaca8502ab0ccc0aacb1f02ab263c0aac49502ab1ce40aac69b07bd028e0ba80a380ca028e5b480a38f96028e54780a38b92028e2e180a3826e028e06380a396ae028e02680a396ca028e54280a396ba028e11c80a396ce028e1cc80a38f8a028e0f280a383ba028e4c580a3839e028e07a80a396e2028e35080a38852028e03d80a384f2028e0518155816605564c7815596b605562668155837a055620f8588828b2a440a2c749028b110c0a2c44716e501fe0ba807f951e01fe032807f8b9201fe5b4807f847201fe5b3807f826e01fe066807f817201fe07e807f885201fe0a2807f82aa01fe03f81a996ca06a61e681a986c206a620481a9811206a624481a991622e0a03fc17500ff04dc03fc06500ff051403fc15500ff2da403fca8f00ff172403fc5c300ff2dc403fc6a100ff031c03fcb5700ff10a403fca8500ff2d7403fc07f0353071c0d4c1ff0353074c0d4c7cb0353010c0d4ca09054501fe214807f80ca01fe009807f821601fe0ba807f951e01fe2e4807f96d201fe11c807f96ce01fe17c807f826e01fe066807f817201fe569807f866a01fe11f807f81a201fe5ad807f8e9201fe188807f835201fe070807f82ba01fe0fa807f83e601fe0f1807e82ab2a3c0aac5c902ab2da40aac23902ab2d9c0aac5c302ab2dc40aac0c702ab2d5c0aac0cd02ab02e40aac17502ab12a40aac49f02ab12940aac52902ab2d940aaca8502ab05540d7cb5d035f072c0d7cad3035f0cd40d7c1af126d0556254815596ca05561cc815585a628e20a2ca8f028b17240a2cb69028b08e40a2cb67028b05d40a2c0fd028b09240a2ca5f028b2aec0a2c1c7028b069c0a2cb5d028b12940e54065828a01965b3806582ea019609b8065818a0196063806596ae01962468065819a019600e8065885201962478065869e019625080658a860196032815596ca055606b8b6880cb004c032c42900cb1174032c04d00cb1d7c032c10b00cb01940aac23b02ab0554289c36f0a272b4c073434f89520d3e5b2834f81ae2da20a2c175028b04dc0a2c0fd028b0d3c0a2c39902890d3e066834f81720d3e214834f913e0d3e0c0834f86420d3e231834f96e20d3e044834f90ee0d3e1b7834e828b05d40a2c247028b0514289c49f0a271294289c1cb16b905160ba8145848e05163e2814596d205163e58145803a051617c8145826e051606681458172051621481458a8605160e38145839e051601a814583760516052814581660516035814588c605160a285138f4e144e3a4851382b6144e0c8817c813705d404dc24701371f1404dc09b0a2723dc5ae4511848e1446121850887272d7c1c9c3990a110b86170839285ab189c16a437986f20b52081c10305a9119e170846686d70dac16a436591f20b52069c36505a902b606980ad815a0b521c4c38905a90a9617082a487af0b841eb438b87160b52287c82505a907ae06981ea834b034c0d2421781a6085a06bc0d705a907b617081ed83da0b521a9c35305a90d561aa82d482e705cc16a423585c208d2156c2ad05a90466170811886130b8418440bf817e0b521aec35d05a90cce19982d48a1b289c16a44e785c2139a20ec2e10839142e1708b1a893b0b8424e45078b0a0b52281c97505a913fe4ce82d489f7034c31a44f78c420b5227ac0d313850866069821889e719ec16a44f190be0b52277c77505a913b64cc82d489b3212c16a44c78cfa0b52260c6bd05a907a617081e8896b0b8425a43ed81a60fb225fc5f305a912ee31482d48973213c16a44af90420b52256c62705a912ae2e582d4894f148416a44a181a61bea24cc64505a912564d482d48927268c16a448f9356) (q (ReplayFast.packedGroup 6 0x1b60fe806d80da01de21480778b9201de03b809996ca02661168099844a02661368099878e026606b809987ea026622e80998762026619d80998a962d7204bc073012f2c6404bc06d012f07f404bc09701332d9c04cc079013312ec112409780e6025e51a8b6880e70074039c073012f2a3c04bc2e3101502562c180958b02089203fca5712ad01ce0bd807380fe01ce036807396ba01ce1728073812a01ce274807397e601ce2c080738a9a01ce23c8073845a01ce1fa807382ce01ce016807383ae01ce2148073812e01ce0c2807380e602665ab80998e7a0266424809985be02660d3809989ba02660e78099806a02665ad8099837202662318099841a0ee204bc06d012f01fc04bcb5d012f025404bc581012f05ec04bc2ed012f2da404bcb67012f123c04bc099013502565ae8095812e025604a80a396d2028e17280a382f6028e03f80a380da028e03d80a386f6028e11780a389a6028e26780a38a96028e5b380a387ea028e03280a38f96028e4b480a38786028e159872c812b172404acb69012b10a404acb5d012b025c04acb17012b20cc04ac2e5012b05ec04ac07f012b01b404ac0a3012b134c04ac4c9012b026404ac23b012b2d9404ac0d7012b2d5c04ac11d012b187404ac8cd012b00fc04ac98b012b01bc04ac387012b062c04ac121012902665b3809996d20266159809981321caa051c5c90147025c051c83301470b942c9409b85ca026e116809b83ca026e0ee809b85be026e30e809b9256026e5ab809b82e62d9204bc5c9012f025c04dcb7101372da404dc429013705ec04dc07f013701b404dc2e50137026c051c22d01470794051c1dd0147075c051c479014700b4051c0a3014f0614053c073014f2d5c053c73d014f1d2c053c739014f24ac053c637014f164c053c2df014f2d94053c1c7014f150c053c7dd014f00d4053c459014f283c053c95b08c1028e5b480a396ce028e54784be8137134c04dcb6901372d9c04dca8f097d025e04b809b89a6026e5b4809b96ce026e54784be8133163404cc7e301330f144b440978a92025e2de809785ca164a03fc06d00ff01fc04bc09701332d9c04cc3990133045404ccb690133029c04ccb650133172404cc429013324e452340978732025e4b180a680ff10a403fc5c900ff01fc04bcb65012f096422e407f96d201fe1cc807f803a01fe07e807f822a01fe5b3807f893201fe531807f891201fe190807f951e01fe409807f897e01fe419807f96ba01fe17284d480db0074036c5c900db10a4036c45d00db283c036c24700db2da4036c07f00db2d5c036c43500db01b404bcb71012f025c04ccad5013309b404cc0a1013327b404cc3c7067d025e5b480979072025e1bf80979632025e517809784da18da036c07f00db2d5c036c01d00db2b4c036cb6900db2d74036c2e500db1724036c42900db1174036ca0f00db118c036c54900db025c036c09900db164c036c4eb00db0434036c72300db050c036c06d02f9026621a8099848e02660fe809989a602660fa809995520266396809996ce026626a8099891e02661ff8814812f091c04bc5c9012f004c04bc429012f118c04bcad3012f025c04cc723013313ac04cc5930133070c3284097877a043a03fc5c900ff004c03fc42900ff118c03fc07f012f2dc404bc60107b501fe00e807f95a601fe5ae807f85ca01fe2e4807f802601fe214807f848601fe123807f88c601fe2c7807f96b601fe33c807f8c5e01fe062807f819201fe2a8807f828601fe547881080cb01ec032c36b02e1011e0c08b70803b0074023c2dd16b90076009801d803a011e03280478852011e1388108803b019400ec257003b05d400ec429003b0074023c035008f00fc023cb57008f13cc023c099008f01fc023c097008f2dc4023c09b008f011c051c1b30147150c051c1bb01472a3c051c81701471d0c051c7c5014702cc051c4630147029405440478136011e04b804796e2011e04c804782ea011e01f804796ae011e2798047808e028e01a80a380ca028e12b80a38852028e54780a389e2028e40b80a3839e028e3a180a3893e028e25280a38f8a028e4ef80a383b2028e0168116813702fc5b340978132025e0ba8097807e025e5ab809789e6025e032809781fa025e39280978912025e04b809b8136028e5b380a3891a028e3c580a38eee028e1a781ce8137025c04dc0fd0137019404dc725013709a404dc4890137026404dc17501372da404dc09b014729bc0e7409781fa025e03280978e4a025e134809780fe025e04c8097809a025e5b2809784ae025e0ba80978852025e00e80978366025e04b80a38a86028e0cf80a38a32028e14280a396b6028e41d80a38ed6028e3b080a3814604de3f0813784be04de116813796d204de09b8155940605561e38155800e0202051c065014710a4051c07f01470074051c1b30147150c051c28501472d6c051c25701471464051c725014720ec051c76b01470194051c03f01472d5c051c4f30147095c051c0a316d101fe04c807f82ea01fe00e807f807e01fe5ab807f809a01fe5b2807f808e01fe01a807f80ca01fe12b807f81fa01fe214807f8b8601fe03f8155802605565b4815596e205561cc81558f96055606b81558e4a055604d81558f8a05560e78155814a05560cf8155816605565ce815580d6) (ReplayFast.packedGroup 6 0x33c028c05101332d9404cc88f0133026c04cca9701330bcc04cc16b08c50146036805182a601465b4805182ea0146024805196b601460548051848e01460678051810a014605c8051819a01461a3809a80930214024c0b900930334024c0c500932da4024c15300930bdc024c46f00930264024ca8f009302ac024c05100932d94024c04d009328b4024c0490167042c059c0ef01671234059c48f016712fc059c4a1016720cc059c13501672d74059c0e701670b24059c28701670774059c1e5050101460a9805180da01465b4805181320146547805188de0146042805181560146066805182ea014617b805181fa0146501805181ae0146269805185f2014605980518c0201465b8805196c20146028817188c605c622e817186de05c621f8171887605c6051817184b205c65708171913e05c628c8171848e05c649f8171845a05c6112817193ce05c6016829e80a32a3c028c0ab00a3280c028c0b300a31804028cb7100a32d84028c2f900a3134c028c0cd00a305d4028c2f700a303f4028c46f00a315ac028c47f00a31464028cb5d00a301440b8c10b02e30c440b8c0e102e305c40b9c46502e710ec0b9c0a302e712240b9c26902e7091c0b9c5f702e7180c36b417185f205c61e4817184b205c656b8171853e05c6035841480a303d4028c03500a30b34028c29d00a301440b8c35f02e30c5c0b8c60302e32be40b8ca9108c902ce17c80b389a602ce54780b3819a02ce0ba80b385ee02ce07e80b388de02ce3a480b391e202ce54380b38d9602ce01a80b396e202ce5b080b388fe02ce28c80b3859a02ce14d80b3853a02ce0cb80b3831e02ce1af80b3845a02ce0598171805a05c60a2817188ca05c657c8171862e2d720b6ccff02db0d740b6c3e106a101262128049829e01265b38049809205b6269816d86c205b61e6816d847e0d0204cc271010b01b4042c46f010b1eec042cb65010b2a3c042c08501332dc404ccb6101332d6c04cc09916b90216036808588de02163dd808596ca02165b4808581ae02160ba8085951e0216042816d815205b65ad816d81322d72042c5bf010b134c042ca03010b0bdc042c247010b0e64042c225010b2b6c042c0ab010b10bc042c3b1010b02140b6c46302db0fdc3914167951e2b6a0a9c4ff02a7054c0b3c0cd02cf13f40b3c2f702cf16840b3ca8f02cf095c278415396d2054e237815389fe054e3e581538152054e5ad815380da054e0b3815381fa054e536815382a605b6190816d82da05c64788171950e05c60b881738a3205ce0da829882e32a3c570416d88de05b6054816d96b605b622a816d85ee05b6300816d951205b65b8816d811205b6232816d941e05b61bf816d907205b659e816d95c22c620a9ca8f02a505ae391816b96e205ae553816b95c205ae56e816b962205ae1558a5882cf28145b4415f807e1bc204dc0fd0137026c0afc7cb02bf28140afc13b02bf2dc40afcb5d02bf16fc0afc07102bf02ec562409b80da026e07e809b951e026e25d809b817e026e5b8809b8b7e026a05fc59f017f210c05fc247019d026e547809b82be026e0fe809b89a6026e5b3809b897e026e247809b96ce026e036809b92aa026e009809b8a4a026e055809b91a6026e4c9809b813602fe0aa80bf96ae02fe01f83a2813702fc04d415f96ba01c6172807082ab10d40aac06102ab25b4206413794f204de53b81378f9604de12381378bee04de4e98137809e23aa090c16d080904563a18115886a202a086c5e5021b18dc086c7c1021b2d94086c34d021b0104086c3cd021b10941c740eb96d203ae32680eb940603ae21580eb907203ae507845c81d3170c074c5cf01d32c9c074c6bf01d32dc4074cb35091102a605480e981fa1222054ca8f015321dc054c34301510156451805580aa1422054cb7101530bdc054c0a901d32da4074c01301d302ac074c60101d316fc074c01d01d31494074c74901d3230c074c10901d301dc074c81901d313f4074c6510b2502a65b880a996d202a60558564814f10f4053c445014f186c053c749014f0424053c011021d010e1b38043867a010e0098043848e010e0a9804381ba010e054804396b6010e2bc80438086029e5b280a68087282c021c04301d31dfc074c55513b502a600980a9848e02a628880a982a602a605480e981ba03a607580e9818a03a606380e996ae03a639980e9838203a608580e9950e03a6074810d800a0436053810d96ca04364b0810d94160436021810d854e04363bf810d8bb6043634d810d84c20436210866081d7004c075c15301d7070408440dd84da037625680dd818a03760b58b5681530074054c2e304d9029e00980a782a6029e05380a98ebe02a612180a9848e02a624480a982a602a605480dd96b6037643b80dd8aca2dc2054c15301531d7c054c56501532dc4054cb6901530074054c2430153091c054c48901531a44054c1b10f31029e13680a789fe029e06282e681471154044409b8e920422042c0b9010b083c042c02b010b021413f409982ea02660158586812f103404bc71d16ad01de190807791e201de5ad8077868601de161841a80e703ac06e406d80e601b60368077946e2da2036c06d00ef0b945ae406d96d201b6039806d963201b600e806d812e01b65ab806d886a01b6405806d82f601b6256806d8026))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c02bc44b00a100d600980358156042a016c013005b00d4016c029005b2d94016ca03005b042c05d40259406009607e8025913a0096042809a802f004c00bc429002f015c00bc0b9002f0f0400bcb71002f00a400bced1002f2d9400bc0b3002f038400bc021002f008c00bc025002f004400bc0e3002f036400bcb5b002f387c00bceb9002f004c00bc429002f042400bc5c3002f03f400bc017005b0314016c01d005b07bc016ca09005b1f2c016c429005b105c016c02d015b1aac056cb57015b1cf4464401781fa005e73f80178026005e21480178b86005e22e8017941e005e0848017818a005e6738017896e005e28580179ae6005e6be801785de005e2fd80179ee2005e00e80179c0e005e0078017815a005e6c580178392005e18480179b26005e4238017894a005e08280179b66005e7d8801790a2005e58e80178962005e6de80179c2e005e709801796d6005e437801790d6005e707801789ca005e271801785f6005e432801790fa005e2008017939e005e0ed80179196005e10280179d8a005e59080179db6005e76080179dee005e18280179dae005e77980178a0a005e05e8017802e032651780c98302032618380c98192036e46280db892e036e43480db85c2048205ec01d017b17dc05ec17b07f902e600e80b9802602e621480b9816602e607080b9804602e600880b996b602e608480b9818a02e607e80b98b1e02e62fb80b982f60ff2059c035021500de0aa84be80531094014c013005300dc014c02901672d9c059c14f016712e4059cb5b01672da4059c7cb01672814059c373016703f4059c06d0167026c059c085113d02b60368fdc814b3d94052c4411ec5016e2fd805b852e2dc202bcccd00af0394667404786560eba01bc037008f00a4023cb67008f12e4023c14f008f08c4023cb5b008f0504023c1c9008f211c023cb69008f0dcc023c04700af17dc02bc5310135011e0548047810a026a014c0fd0053108c014c013005300a4023cb5b008f10940a740298052011e2128047879a011e5b480478f96011e09d8436805300a4023cb69008f2ee4023c04700af004c02bc03700af0f3402bc42500af2a3c02bc23100af053c02bc5b500af2d6c02bc843086d012654780498cfe012623d804984da0126228804992aa01261e38294805300dc014c0490053011c014c02900af211c02bc03700af004c02bc05700b705d402dc16700b7074402dc42b0461015e02b805b83a2016e02d80a590222a3a02dc01300b70ff402dc7fb00b70f54118405782f60ff2014c02900af06545ad4029806e00a60d18029809200a6023802980b600a602b802980a600a601e8029951e00a61368029897600a60e68029805202961e680a5884a02961d280a5872e02964e380a5869a02961a580a5955a02965ab80a5858a061a024c0c5009310d4024c1770f51011e0098047806e011e2168047808e01261188140808f2da4023c7cb008f004c023c42d008f0f34023c0fd008f227c023c04700932d6c024c877009315945b84047885a053a016c0f9005b0354016c7cb005b04ec023402b805600b65b4802d802600b60168049809202965ab80a5818e029654780a5815618ba016c01d005b2da4016c013005b0bdc016c0fd005b17fc016c175005b02b4016cb57005b031c016c03f005b257c016ca8f005b1424016c5f7005b0e4c016c89d005b1444016c277005b195c016c22d005b0c84016c725005b02f4016c02d014b01bc052c0a501672dc4059c519016716fc059c1130167008c059c2830167186c059cb5b01670d0c28d40ad957602b605980ad96d202b60ba80ad85ee02b604d80ad815a02e61cc80b9845a02e65ae80b983ca02e65ad80b996ba02e612580b8815b05d4056c4f3015b2da4056c4d3015b133c056c4c9015b0d94056cb67015b026c056c39b015b2d6c056c709015b036c056c247015b248c056c5f7015b18ac056cb65015b013c056c03f015b24cc056c8a9015b0afc05640db81fa1422066c42708a102e617b80b981fa02e64af80b9818e02e65ab80b9809202e644e80b9803a02e65ad80b9817203360b280cd96ca033654780cd85ee03364af80cd818a033606380cd96ae033602480cd86d603361db80cd819a036e5ae80db8642036e10f80db81de036e1b880db8a32271a05cc2f70173257c05cc0c701732d5c05cc049017303f405cc50901731f2c5b440b381fa1422054c89f01f9026618480998866026625b80998a1602666be80999b2602666d9809989620266709809990d6026617d8099939e02665b580999c1e0266432809983b6026659080999d8e026625980999c2e0266437809989c602662008099840a0266007809989ca026643e80999d96026644b809988da02665ae80999c92026613e80998f6e02660f6810080a3054c028c0cf00a1021654b808581b6046a028c04900a310d4028c06100a301b4028c09b00a32a5c028c11b00a31044028c95500a3210c028cae100a309ec028cb7100a30dac028c60100a31494028c3dd00a30fc4028c64f00a3124c028c4a100a30cac028c3c7165501260a9804982ea01265b48049809201465ad8051815201461238051819e014602880858822026a028c06d00a3054c028cb6900a30214028c0cd00a302e4028c04900a32d6c028c17500a302a4028c24700a3) (q (ReplayFast.packedGroup 6 0x1fe01f86f080cf2d7c033c24700cf014c033c59f00cf2dc4033c0ad00cf015c033ca9700cf0044033c24500cf08fc033cb6900cf2554033cad300cf2d74033c07f00cf00ac033c32500cf0b94033c067010b10d4042c123010b046c042c26d010b1d2c042c4d5010b078c042c61b010b0834042c5b3010b117c042cb67010b18b4042c3230d1d019e5af8067848e019e029806780ae019e54b8067815a019e5dc8067848a019e11f806795a6019e03f8067864a019e2cf806796e2019e008806796ae019e01f80678066019e30d846280672d5c019cb5d00670b94019c0670067078c019c2cb00671354019c033010b1e1408d407f96be01fe5b4807f802601fe054807f92aa01fe286807f96ce01fe03f808595c2021620b8085903a021605c808596ae02162aa8084817310d405cc849024902ce09780b395c202ce22680b3903a02ce4b480b3902202ce23e83be815b015c056ca97007902264238089903202265018089874a02260848089821602260a5874880af2d7c02bc05701132da4044c013011300b4044ca8f011300f4044c46301130224056c109015b00d4056c1470e9102265b4808996be0226123808980a602260098089951e0226026808996ca02260758089945e022640c808988fe022628c8089807a022620b808995a60226244808980ae022601680898aaa022625c8089835a02265ab8089811202b609280ad903a1e72044cb6901131ce4044c84901131d3c044c9550113283c044c24f1439015e029805780ae02261238089951e022601e808596be02165b48085951e02161b9808596ce021603f8085856a02165b2808581d60216517808588ba021625c8085941e0cc203fca0300ff0ad45b2405780ae01fe5ad807f96be01fe015807f951e01fe01e807f88ba01fe5af807f848e01fe029807f802601fe01e807f805a01fe507807f96d201fe0af807f86f201fe5ab807f897201fe3a5807f8e7201fe3a7807f940601fe4f6807f96ca01fe206807f878e01fe276807f8d1e01fe1e18b2a80b303b4565405796be015e04d8b6880ab33fc02accfd00ab04cc5ae405396be014e0298055805a015655d805588de015602a805796ae015e1ed846280ab091c02acb5f00ab007402acb6900ab122402ac05900ab09d402ac02d00ab014c02acabb00ab015402bc05700ff2b4c03fc47500ff11c403fc2e300ff08fc03fc24500ff01b403fc01100ff2a3c03fc81100ff0de403fc50d00ff09b403fc07f010b2d9c042c2b5010b0834042cb65010b0f9c042c30d010b2dd4042c647010b02d4042c849010b0e9c042c385010b27bc042c8eb010b179c042c6050439016602a8059848e01665af8059803a0166569805985c6016611f8059848a0166029805980da01660168059951e01665b480598022016640880598a1a01661368059828601665b38059856a0166106805996ca016635f8059878e0166156805993de01661a2805986fe01660be8059941e01665ae8059825a287202bcb5f00af007402bcb6900af122402bc46f00af01b402bc58f00af2ce402bcb4700af2d6c02bca8f00af1c7402bc37900af1a8402bcb2500af2d5c02bc2ad109101565af8055803a01565b4805595760156237805585c60156029805580da01560168055848e01565b880558b1e01565ad80558e3a01565ab8055951e01561fe805586e60156350805584da015604b80558e9601565b380558c6e01564f68055856a01561bf805592722d92016c053005b00b402ac15908c500b6002802d96be00b6123802d805a015602a8057887a015e0ad805796e2015e284805795a6015e0be805780a6015e547805788de015e0a1805780ae0166171881080af2a3c02bc81100af031402bc4ab00af10d402bc10900af2a9402bcb5700af0104120405588c6014e547803c805b2d7c016c0d5005b03e4016c01d005b091c016c053005b2d6c016c489005b21dc016cb71005b1c8c016c993005b10ac016c425005b00b45b2405396be014e5698053848e014e244805381f2014e06a80538022014e1228053847e014e5ae805385ba014e12580538112014e32d80538252014e098805396e6014e23b805388c2014e5b280538792014e3c98b66807b02ac5b4402d848e00b6244802d8cea00b628c802d8e022b72014cd75005335cc014c18d034100965b28025871e00961c88025869606da008c01116d1008e062802385720442010c4b70043142c010cd7d00430c24010cd93004336cc010c2fb004312c4566401787162b92008c02900232d94008c3e50023014c008c03d00230164008c0170023280c008c013002300b4008c0e100230084008c02300230044012c0e3004b0364012c0e5004b2d6c012ca8f004b210c012c687004b2554012c64d004b2b84012c4bb004b2dc4012c519004b009402ac50d00ab2d9c02ac05700ab17dc02ac0a900ab21cc02ac81d00ab0154042c3f9010b0c84042c875010b11d4042c0c5010b031c042c749010b029c042cb5d010b2d5c042c005010b1564042c44f010b16bc042c565010b283c042c0c1010b0dfc042c661010b298426040578092015e0628057886a188a012ca03004b210c012cb71004b1934012c955004b00ac012c09b004b0e2c012c005004b0f74012c127004b041c012c019004b10d4012c061004b035c012c02500af) (ReplayFast.packedGroup 6 0x2e005801785ba005e16b801796be005e40880178286005e136801796d2005e06a801783fa005e0558017963e005e247801796ce005e59380179066005e00b801b8946006e06c801b8152006e44f801b88ca006e5b8801b96b6006e190801b8d42006e28e801b80d205f200bcb5d002f002c00bc2dd002f0b5c00bcb5f002f204400bc143002f09b400bcb69002f07f400bc0ab002f085400bc209002f2c7c00bc48f002f2d9c00bc4cb002f125400bc493002f1f2c00bc0cf002f00a400bc23b002f2d9400bc01b002f026400bc64f002d026611d809996ca02665b48099819e0266265809989a202660fe809996b6026620180998e12026629e80998a5e026624180998632026649c808181022dc2014c045005307f4014cb1f0053123c014cb670053132c014c4d1005324bc014cd8b00532d74014c00b00530b74014c2d700532044014c143005339fc014ce0700530854014c20900533bfc014c4950053124c014c0bd00533dc4014cb6900530354014cce7005336f4014cfdd00533f34014c04900532b84014c45100532d6c014ce2100531464014c35d00530594014c7090053032c014ced100530744014c4830053139c014c03f00530c64014cb7100530264203400b83fa002e47a800b96d2002e055800b963e002e24a800b8926002e0058029803a00a64058029902200a60bd8029805202fe5ad80bf8cfe02fe32780bf815202fe12380bf8f9602fe11d80bf819e02fe5338b64815307f4054cb1f0153123c054cb670153128c054c0d90153031c490402981aa00a60fe8029964e00a6419802991ea00a60058029803a00a64088029828600a6405802982f600a61368029808a00a65b48029815600a658f8029891e00a65b3802989a200a65ae8029805202a625180a981b202a62b680a988ca02a65b880a982fa02a635080a98a3a01a60ad80968053091c014c7cb00531f14014c4dd0a95002e06a800b83fa002e593800b91ea002e022800b96d2002e055800b8022002e673800b963e002e24a800b8926002e05e800b896e002e285800b891e002e5b3800b973a002e265800b89a2002e77f800b9ee2002e6de800b96ba002e3db800b8062002e306800b9c92002e7ee800b9f9a002e05f800b96b6002e710800b8052002e43c800b90ce002e6d8800b8aae002e70c800b90de002e441800b801601a60548069848e01a63e58069803e01a646680699b1601a673f8069897601a617c8069939a01a63848069880201a63e2806980d2036e0e780db8192036e0eb80db83c6036e1ef80db86ba036e0ce80db8096036e2ee80db9532036e06f80db95f2036e1ce80db8aca036e24e840681532da4054c0a901b7036406dcb7101b72cd406dc7d701b71e7c06dc7c101b7206409f40bf83fa02fe47a80bf96d202fe05580bf963e02fe24780bf96ce02fe05f80db8152036e06c8682817f07f405fcb27017f20cc05fc8f5017f011405fcb69017f02ac05fc011017f2c7c05fc48f017f2d9c05fcb9d017f132c05fc4d1017f2d7405fc247017f1f2c05fc01f017f12ec05fc2f9017f273405fc7c5017f033c05fc0bf01b7064c06dc1d701b7078c06dcae101b72dc406dc61b01b7146406dc5af01b70c7c06dcaf90ac90366251856481ab2d7406ac01301ab2d7c06ac2d701ab0e3406ac2430b15032644b80c9919e03265588ec880d31144034c84700d3071c034c81916d10116051804580d201165b48045808a0cda063c38d08b9028e05180c78dbe2da2051c0a3018f2b045b440a38726028e23e80a38146031e40580c78916031e5af80c78732031e28380c796ce031e58980c78946031a051c393014711f4051c0c901472d7c051c3990147141c051cb6701471ec4051c4a30147028c06ac11501ab09b406acb5701ab035406cc56501b32dc406cc10d16d103560558b688147028c06ac0ab16d1028e5af80a3803a028e3d880a3964e028e41980a38732028e28380a396ce028e25180a3913e028e19080a38206028e2b280a388ca028e5b880a38b3e028e5ae80a39662028e39280a396b6028e16e80a3938e028e16780a3814603565b280d58402035610182f481932d7c064c39901930e4c064c1030193141c064cb6701930cbc064c32d01932904064c3d101932c7c064cb270193122c064c47d01932c04064c0c70193183c064c36901932d5c064c2eb0aa9031e41980c796be031e1cc80c7913e031e19080c794c6031e5ae80c785ba031e16780c78e4a031e5b880c78aca031e0558b68817b1a6405ec99716b502b61b189c080d3141c034c24300d300b4034c10300d3082c034c21100d307dc034cb6900d328dc034cac100d30ac4034c03d00d3091c034cb6700d32da4034c4a300d32d7c034c23f00d30044034c05700d3227c034c56500d31194034cb7100d30d04034c59f00d32cd4034c70b00d32d6c034c79f00d31afc034c7c100d32064034c06916c9019e5b28067895211ca02bc24700af2d7c02bc2130059014e2ef849c805b014c016cb5f005b2da4016c247005b1424016c013005b00b402bc05700cf02b4033c067017b2d6c05ec0b9017b013405ecb65017b2b4c05eca97017b206405ecae1017b24e405ec0a9017b0dfc05ec471017b114413340b9934e0422042ca05010b2564042cae1010b0f1c042cb31164d01fe5ad807f8026))) (q (ReplayFast.packedGroup 6 0x23640ef404381fa010e02280439b7a010e5ae80438f6e010e00d804395c2010e1238043913e010e01e8043905a010e70f804381aa010e27780438a16010e17780439b62010e2ab804385d6010e00b80439052010e2aa80439056010e5af804390e6010e40e8043955a010e7e680439fba010e5b480438052010e1e0804391aa010e016804396e2010e5f580438a22010e02b80438a32010e228804395b6010e023804384a6010e012804386fe010e5078468804b03f4012ce7f004b0114012cdbd004b2d74012c7b7004b00c4012c60d004b3924012c879004b21f4012ce19004b21bc012c883004b1004012c0c9004b2d5c012cd75004b333c012c02d004b2dc4012cbeb004b17ec012cfb1004b2d7c012c475004b11c4012cf71004b091c012c50d004b3bfc012c0d5004b339c012c647004b02d4012c1d5004b0f1c012c043004b177c012cd8b004b10c4012c309004b139c012cb6b004b1fac012ce15004b126c012c86b004b3844012c881004b2194012c9cf004b21fc012c205004b2c84012c46d004b0ba4012cec7004b05a4012cef7004b1d94012c049004b2c94012c345004b16bc012ca61004b2174012c02500d325dc034c35d00d312d4034c4bd00d307c4034c76700d33ba4034c32900d30bfc034c2a700d32c34034c8e100d100965b28025879a009602680258b320092034cb5700d3131c034c28b00d31984034c33900d31084034c41300d31304034c30d00d31814034c8d703d501262498049892a012623e804987c201261b0804987be01260608660808f03f4023cb5d008f006c023cae1008f091c023c89f008f00f4023c0d5008f0bac023c017008f1554023cb57008f08fc023c2f9008f20ac023cb5f008f2074023caad008f2da4023c029008f00b4023cb71008f2fac023c511008f015c023c519008f1144023c2dd008f0044023c0470093191c024c1d500930f1c024c03b009320cc024c34500930d4c024c493009311f4024c3e1009322641ef403b96e200ee0be803b859e00ee2d7803b8076012604584de808f091c023c64706fd00f607e803d805a00f65b4803d805200f65b8803d97d600f65af803d8a2200f6238803d848e00f644f803d80ae00f600d803d95c200f6228803d84ce00f61bf803d941e11a2014c0fd0053091c014c89f00532d7c014c0570053006c014cae100531464014c0d500530bac014c0170053210c014cb3d00531c94014c37f00530a74014c483005311ac014c1ad0211007e5ad801f81be007e18b829c8003007c000cb5700030b74000c60300030044000cdbd000320cc000cb3100030274000cb7100030f04000c4e100032354000cb6900031f2c000c7cf0003362c000c4bb000308b4000c0d30003075c000cb7300030004014c029007b124c023402983ae00a61ce802996ae00a64bb802986ba00a646e80298a1600a67b8802985ba00a667380298f6e00a601880298c1a00a61538029817a00a60658029883a00a601380299b6200a62ab80299c3200a6448802990fa00a62ee8029898e00a60f48029834a00a66ca80299b5a00a65b580299c2a00a64388029910600a62008029819200a61db8029846e00a626c80299f6200a65ad8029833600a624e88c4803f060c00fc2d916d1006e00b801b81fa006e5af801b8022006e005801b81aa006e00d801f803e00a611f802996d200a62868029940600a65b3802996ca00a60448029879a00a61a08360803f12ec00fc01f0053033c5b4401f940a2da200dc0ab16d1005e00b801b807a12e200bc0170037202c00dc369003709b400dc01b003f091c00fcb69003f143400fc9ed003f2d9c00fc3e3003f0f1c00fc6a1003f2dc400fc03d01b1006e00b801b9016006e3bc801b82f6006e0678b68802f0bac00bc01700372d6c00dc4b9003701245b44017808a005e07e801796be005e00b801b8976006e5ae801b8016006e00d801f88f2007e73f801f9c92007e6de801f8f6e007e018801f8c1a007e703801f9c2e007e448801f90fa007e6c5801f8d62007e219801f9b62007e2ab801f81aa007e4cb801f99ce007e184801f96d6007e70a801f90e2007e441801f8802007e064801f9c1e007e436801f9102007e4e7801f95c2007e28c801f9f9a007e008801f9fba007e5b4801f9f62007e286801f80ea007e5b3801f96ae007e17c801f886a007e7b8801f9016007e136801f9022007e024801f8e96007e710801f8dc2007e432801f90fe007e590801f803e00a64ac80298d42103200fcb71003f0f0400fc5fb003f0c6400fc8d5003f1a2400fc79d003f231400fc0df003f063c5c0401b81fa006e5af801b95c2006e228801b85d6006e123801b80ae006e288801b913e006e25c801b88e2006e5b4801b905a006e136801b84ce006e1bf801b8f3e006e507801b878e006e4ac8436802f2da400bc0fd002f2d7c00bc451002f2b8400bc0d5002f0bac00bc50d002f297c00bc7cb002f29b400bcb67002f11c400bc0b3002f0c8400bc0dd002f099c00bc085002f0b0400bc56516e1002e5b4800b8016005e121801e8017002c00bc435002f2d5c00bc457002f07f400bcb1f002f11f400bc0c5002f123c00bcb67002f2e7400bc4cb002f124c00bcb69002f297c00bc511002f12ec00bc503002f15dc00bc623002f2d9400bc44f002f0f640e8400b96ba) (q (ReplayFast.packedGroup 6 0xf600b803d96ba00f6012803d85ba00f6005803d897600f6116803d83ae00f6301803d800200f6014803d828a00f65b4803d96e200f618f803d95f211a2014c04500532d74014c0250053005c014c2dd0053002c014c4bb005308b4014c1e500530774014c0d500532da4014c0fd00532d7c014c321005329b4014c92b00530034014c89d0053075c014c479005301ec014c01b00530bac014c5550053180c014c0110053043c014c14d0053023c014c4b900532be4014c0ff005300a401ec56516e100a64ac80298d420f8a000cf7100030114000cb5d00030094000c01700030b74000c00b000312ec000c22d00030794000c1d700030be4000c60300032da4000c50d0003006c000cae100031464000c2eb000303f4000cb5f00030044000c0010053210c014cb5b0053092c014c01f0053120c014caf900531c24014c46500530d04014c14500530dc4014c50104fd00067e680019fba00061e0800191aa00065b880019aea000600080299f5200a6014803d807600f67d888c480532da4014c0fd00532d7c014c7cb005100ee5ae803b808a00ee012803b802e00ee16e803b801600ee25d803b845a00ee0eb803b81aa00ee17c803b803600ee175803b8c0600ee053803b81fa00ee5af803b802200ee025803b83ba00ee0f2803b88f200ee2aa803b96d200ee570803b8a3200ee228803b95b600ee6c5803b925600ee5b2803b92ee00ee1ae803b807600f64aa803d96b600f6125803d803e00f657c8468807703f401dce7f0077392401dc045007736f401dcb5d00771edc01dc0310077183401dc433007736c401dc5570077386401dc891007721f401dc8dd0077142c01dcd7d0077364c01dcdad00772dac01dce15007721c401dc8830077100401dc0c90077143401dceff0077035401dc4650077283c01dc3ad00771f7401dc3c700773b9c029402996ba00a60228029804a00a600b802985ba00a60058029897600a6116802983ae00a606a802985f200a600d802985d600a6301802996e200a6053802996d200a61bf8029941e11a2000cb5d00030114000c0250003005c000c2dd0003002c000c4bb000308b4000c1d700030354000c2f90003006c000c2eb0003180c000cb710003029c000c1dd00030794000cb6900032b84000c51900031144000cadb000303f4000cb5f00030044000c381000300a4000c0010077095c01dc03500771f2c01dca71007724ac01dc00d00772c9c01dc14900770a5401dc3c3007700ec01ec3e3007b1fb414e403596be00d644f80358a1200d640e803588e2099a014cb5f00531f0c014c275113d000600d800195c200061c0800196ba00060228001804a000600b800185ba0006005800189760006116800183ae000606a800185f2000617580018c0600065b88001814e00060ee800183ca000623c800180f600062aa800196ae00065b480018a1a000677f80018a320006228800195b600067e6800181fa000673f800196be000672480019fba00060148001913a000628480018bfe00063e7800194e200064958001801a0006593800186aa00060a48001852a00065b280018786000600080358b5e00d62298035834a00d61f1803587d600d65308035843200d6186803596ea00d62ed80358ac600d646b86048053006c014cae100530e04014cb5d00530114014c0250053005c014c2dd0053002c014c4bb005308b4014c1d700530354014c2f900530bac014c60300532dc4014c0a700530774014c1e700530794014c479005301ec014c55500532d5c014cb6900531434014c51900531144014cadb005303f4014cb5f00530044014c471005311d4014c20d005300a401ac035007b227c01eca6d007b29c401ec92b007b003401ecb1f007b2c9c01ec2b1007b0a5401ec493007b0f8401ec3c3007b119401ec5af007b240c01ec2ff007b0eb401eca61007b2c2c01ecb09007b237c01ec7f5007b124401ec633007b0fa401ec69516e900d6415826680532dc4014cb5d00530114014c0250053005c014c2dd0053002c014c4bb005308b4014c1d7005303f4014cb5f00530354014c2f90053006c014c2eb0053180c014c475005311c4014cae100530e04014cb690053191c014c0a70053079c014c55500532d5c014c51900531144014c04900530d14014cb1f005316bc014c3c700532984014c85d00531ce4397402596d2009628680258036009657080258a320096228802595b6009606a802585d6009600b80259f9a009607e80259cfe00965af802599ce009602280259b7a00965ae80258f6e009601880258c1a009672480259fba0096123802580ae00962888025913e00967b880259f620096014802596e200961e080258bf6009646a8025807a00962778025955a00964168025903a009643980259056009641480258a16009670f8025999e00966ba802585de009643c80258aaa00966d8802590fa00965ab80258aae009670c802590de00964418025880200960648025808600964618025806a009606280258382009602680259b1600965b280259da20096184802582da00965b580258196009608c802589ce009644080258fd600964e7802589360096708802590ca009643f802596420096174802582d200960068025808e00963238025804a01a61f7874e808f3ec4023cfa9008f0dfc023c8c5008f) (ReplayFast.packedGroup 6 0x1d4023cb57008f12b4023c23b008f2d94023c811008f033c023c38b008f2b94023c64f008f12541a840438926010e5928043865624f201ec3b512790096000802581fa00965af8025803a00960228025897600965ae80258016009623c802596d2009603a802596ae00960108025901600963a580258a1a00965b3802580d6009617c8025902200960a1802584da009600b8025977e0096214802580220096012803d929200f608b803d88c600f65b8803d812600f64ad803d811a00f631b803d858e00f6419803d88b200f63a6801e804b1434012cb67004b0004012c3c9038900860008021885212e200bc001002f10a400bc4b9002f011400bc001002f005c010cb6700432da4010c0fd00432d7c010c01d004312ec010c4290043002c010cb5d0043202c010c26d00432044010c14300430084012c079004b0614012c2d9004b019c012c227004b1654012c02d004b015c012c5c3004b03a4012c1dd004b2dc4012ca2f004b0f1c012c637004b163c012c9ef004b1574012c37f004b283c189402181fa00865af80218002008600e802184da00860228021802e00865b3802196d20086405802196ae00863a580218dc2008625680219b16008640880218286008606a802185f2008677f80218976008673f80219c9200866de802196ba00863db80218062008630680219c0e008670b80219122008643e802180220086005802199ce00867ee80219ee200867d88021804a00861168021844e00861238021805a008602b80218a22008611f802180d6008644f80218b86008626a802182ba00860258021818600865b88021898600861a2802190de008619980218d4200861f0802191060086524802184de008667f8021880200861848021886600860658021819200865b58021804200f6273803d9c1e00f64e7803d84fa00f6432803d840a00f643f803d964200f6174803d9d8e00f65b6803d9dee00f6014803d918a00f63b2803d873a06fa012cfb1004b3dc4012c0fd004b2d7c012c001004b0074012c26d004b0114012c017004b2d9c012cb69004b202c012cb57004b1d2c012c6e1004b12b4012cd8b004b2044012c143004b0354012c2f9004b3bfc012c4bb004b39fc012ce49004b36f4012cb5d004b1edc012c031004b1834012ce07004b385c012c891004b21f4012c011004b002c012cce7004b3f74012c1d7004b0794012c1e3004b0774012c04b004b262c012c025007b091c01ec02d007b015c01ec89f007b170c01ec0c3007b2dc401ec4c3007b21bc01ec6a1007b163c01ec883007b09bc01ecb5b007b157401ec0d1007b100401ec433007b265c01ec0c9007b0c2401ec021007b2dac01ec9cf007b383c01ec205007b219401ec87f007b2c8401ec2e9007b3b1c01ecef7007b1d9401ec029007b0e7401ecb81007b231401ec869007b101401ec535007b175c01ec485007b09f401ec35b007b1f4c2734025808a00965ae802583ca0096000802583ba00964c58025802e00965b3802585f2009607e802596be0096008802583c600960eb8025803a00965ab8025895a009640580258e960096408802584da00965b480258976009621480258016009623c802585da00960ff802592560096027802596ca0096012803d964a00f649e803d842e00f6195803d822e006a01dc86b007721b401dce1f0077383c01dc99700770c245b5402596ca009607e802596be0096008802596ba00960f1802583ae00960008025803a00965ab8025901600963a58025902200960a1802584da00965b380258852009600580258926009608b802596e2009631b80258d420096012803b807600f64a4803d95f200f6232803d816200f605b803d815a00f62b1803d8446006a01dcb65007703f401dcb5f0077000401dc01d0077202c01dcb5700771d2c01dc26d00772d7401dc4930077204401dc1430077006c01dc7db007714ac00f4029828600a643b80298a56007a012cb71004b2d74012c1e3004b075c012c011004b1174012c463004b2c0c012c191004b2be4012c95b004b263c012c091004b0234012cb13004b05f4012c729004b116432f401b96e2006e350801b87c6006e1538382802f14345b440018002005e5b380178a1a2da2000c00b00032d74000c0450003005c000c2dd00030094000c60300032da4000c01b00031144000cae100030354000c2eb00033f34000c0fd00032d7c000cfdd000312ec000c55500030be4000c22d00032d5c000c1d700030794000c1dd00033dc4000c00100530ea4014c02900772a9c01dc8290077122401dc823007720bc01dcb7100770f0401dca6d0077227401dc7cf00771f0c01dc0a70077235401dc92b0077003401dc47100773ec401dc4650077283c01dc04900772c7c01dc3bf007729c401dc26f00773ea401dc03b118900a60008029897600a65b48029803600a657080298a3200a600b802981fa00a65af802996ba00a65ad8029849600a60cc8029953200a62418029805200f62b6803d81ea17da000c04500030be4000c0fd00032d7c000c0110003002c000cb5d0003005c000c2dd00030094000c603000312ec000c22d0003075c000c01b00030bac000cae100031464000c001007b0aa401ec029007b051401ec03d0087210c021c01f00872be4232403d81fa00f65af803d802200f6022803d85f2)))) (q (q (ReplayFast.packedGroup 6 0xf602d803d805200f601e80478a32011e11a80479b16011e16a80479312011e4b480478ee6011e1cf804796ae011e48b8047918e019a021cb5b008709cc021c1ad062100f65ad803d8d6200f64cb803d847e00f6122803d890600f600f803d836200f61ce803d9b1608d2014ce4900532d74014c7b7005300c4014c01d0053381c014ce17005321bc014c88300531004014cb5b00531ac4014cce70053265c014c4b70053142c014c867005336c4014c5570053384c014c86b00532204014c9cf00530814014c0d100533bfc014cb6700532da4014c5c300532dc4014c5690053130c014cfb10053081c014c23f00530914014c42900530044014c8c5005321a4014c405005314ac014c4830053007c014c1b1005306b4014c39d0053362c014c10900533bd4014c2a500531d94014cb6b0053383c014c865005321fc014cb2100533b1c014c5d7005309f4014c4e70053032c014c055005328a4014caf90053047c361401b81fa006e73f801b9c92006e022801b9b7a006e5ae801b8f6e006e018801b96be006e000801b803a006e703801b9c2e006e010801b9022006e012801b848e006e44f801b8186006e437801b9106006e200801b805a006e2e1801b96e2006e2c7801b96b6006e358801b81aa006e673801b932e006e25b801b8a16006e433801b9b62006e2ab801b9c26006e435801b9102006e4e7801b840a006e6be801b8c1a006e448801b90fa006e064801b8286006e02b801b81a2006e5b4801b8a1a006e77f801b96ce006e2b4801b8666006e261801b9f62006e11f801b848a006e7b8801b84da006e214801b8022006e7ee801b8516006e1f8801b892a006e514801b964a006e58f801b8196006e04e801b945e006e273801b9b2a006e6d6801b96d6006e707801b90ca006e43f801b9642006e174801b9d8e006e77b801b8052006e3b2801b873a006e5c0801b918a006e00d803d90d200f6033803d880a00f65ab803d93ee00f62eb803d9b1609f2012c001004b0124012c53d004b01e4012c0fd004b2d7c012c001004b0074012c021004b202c012c045004b12ec012cb5d004b002c012c479004b2da4012c075004b2d5c012c047004b1a84012c849004b09b4012c74b004b18dc012c4ad004b01a4012c1d1004b013c012c049004b1434012cb67004b010c012c23b004b2d94012c2ed004b2044012c429004b009401ec05d007b017c01ec03d00a70c84029c31500a7227c029c89d00a7118c029cb5b00a71f3c029c47100a71f6c029cab500a7246c029c06300a71254029c8ad00a72c7c029c93d00a7014c09b403d80d600f617c803d828600f6214803d807a0216297829e807b18dc01ec143007b2d7c01ecb5d007b1f6c01ec877007b2ad401ec797007b246c01ec833007b118c01ec449007b05f401ec063007b0fc401ec495007901e6023807980d201e6000807996ba01e600b8079977e01e621480798b8601e60128079863a01e611e80798b56118a023c0fd008f2d74023cb5f008f0004023c01d008f01a4023c021008f2044023c143008f2dc4023c5c3008f0094023c31d008f011c0fd4069800201a6034807996e201e62e18079804a01e60c78079808e2d6a034c00100d30124034c84700d303f4034cb5f00d30074034c04500d312ec034cb5d00d3002c034c47900d32da4034c07500d32d5c034c02100d3202c034c74b00d309b4034c63700d31a84034c84900d301a403cc079010b2a8c48b407981fa01e65af8079800201e600e8079804201e64058079808a01e625d807996ba01e6005807988f201e65b4807980ea01e65ab80798e9601e6350807980d201e64248079895a01e611d807996ca01e61768079918e01e60428079892a01e6456807980f2022646d88ec810b03f4042cb5f010b0004042c01d010b0084042c045010b12ec042cb5d010b002c042c479010b2da4042c075010b2d5c042c049010b06cc042c50d010b2d9c042c043010b12b4042c811010b0f7c042c7db010b2d6c042c18f010b0e54012404980420126022804981fa01265af80498002012600e8049897601265ae80498016012623c804996d20126286804996ce0126021804980ea01265ab8049895a012611d804996ca012640580498e960126176804990220126136804983fe01260e78049809e012602480858b8602165b880858c6e02163508085909202164f7808580d2021603c8085892a02160428089922e0226463808987be022611180898ac6022646b8ae4810b2a8c5b8407996ca01e607e807996be01e60008079803a01e6405807980ea01e65ab80798d4201e6424807993de01e613680798e9601e631b80798a1a01e65b38079808601e64088079964a01e658f8079927a01e62578079842e01e6119807988ea01e60298079922e01e65988079956601e644f807987be01e653c8079915a23aa034c92500d306645ad405393de014e5ab8053918e014e1ef8053915a014e2b1805391da014e0fc805391b2014e20c80538f860dfa024c045009303f4024cb5f00930004024c01d009312ec024cb5d0093002c024c47900932da4024c07500932d5c024c4ad0093073c024c0250093063c024cb5b008f0084023c045008f03f4023cb5f008f0004023c01d008f12ec023cb5d008f002c023c479008f2da4023c50d008f2d9c023c043008f) (q (ReplayFast.packedGroup 6 0x6e008801b8026006e269801b85ca006e013801b805a006e134801b8c06006e211801b95f2006e5b2801b951e006a022c045008f28d45b44045804a011638a8045906e2d72012c28d004b0a4c012c4a7004b0094022c03b008b2c7c547403b946a2da201cca8f0001009607e802596be009601580259c0e009673f802580520096146802585260096253802585120096018802596ae009621a8025807a009627f802596ba009628780259ee200961728025804a00e654780398a9200e61318810806300140af402796be009e01580279c0e009e73f8027800a009e5b480279ee2009e2df8027808a0096043802591ba0096285802599ce00964cb80258196009620e8025804e009601280319b6600c625980319c2e00c630680319c9200c6448803190fa00c65ae8031825600c6709803190e200c64418031880200c606480318f6e00c66d6803196e200c61468031852600c62538031851200c602d8031800a00c66c580318d6200c60af803189ce00c65ab803196ee00c63f58031807a00c67078031804200c643680319b7a00c64408031893600c64e78031901200c6102803190fe00c659080319d8e00c65b6803184fa00c6710803190ee00c6553837c8053004c014cb5f01f900765b4801d80920076002801d851a0076149801d894e0076014801d81fa0076009801d802e00767b8801d808e00765b8801d8096007673f801d80620076703801d803a00e6043803991ba00e6285803999ce00e64cb8039819600e620e8039804e00e657580399c2e00e60078039804a00e66d980398aae00e6709803990e200e6272803990fa00e677e803991f600e6144803980b600e63588039808a00e60af803989ce00e66c5803996ae00e601d8039886a00e601e803989c600e65ae80398a1e00e6200803985ca00e618c80398a9200e632d8039819200e6262803984ba00e612d80399c4200e601c8050802f13d400b404b8b7e00b2024c04700932dc4024c02900932d7c024c2f10615011e0238049805201265af8049848601265af80498b9a0dda023c029008f03f4023ce7f008f00c4023ce07008f0074023c087008f2374023c50b008f2da4023c013008f339c023c997008f032c023c41d008f009c023caeb008f385c023c00f008f0094023cdb3008f155c023ce13008f21c4023c4e5008f21f4023c6b1008f0014023c045008f362c023c03b008f138c023c401008f0324023c309008f0a34023c293008f129c023c289008f016c023cf71008f057c023c3d7008f2d5c023ce21008f0aec023c435008f00f4023c877008f0184023c32b008f0c9c023c6370eb5011607e80458bfe01160a98016807b123401ec435094100c6015803181fa2d7a014ca8f000100966ca80258d62139a00ec28d003b0a4c00ec4a7003b001400ecdbd003b126400ec01d004b13ec012c021004b1284012c435004b057c5ab402196ba00861448021851a00862878021893200861498021894e008627d8021800a008627b802181fa0086172802196ba00861cc8021893200860108025872600965b4802587a6009651d802582be00965ab80258e860096383802594c60b42010c3990ad900766de801d96ba00765af801d8042007600e861e80430b5c5ae401d8b8e00762e6801d8eae2dc200dc91f00370bac22e401782be2d5a005c16300170584005c16f0f11000e21580038852000e001800b9416002e2128b6480072a3c56d400181fa00065af80018002000e00e800381aa000e21480038022000e73f80038016000e02280039b7a000e7ee8003802e000e010800384da000e40880038286000e7b88003804a000e1238003805a000e02b80038a22000e1228003847e000e44f80038b86000e5b480038186000e5b880038a1a000e35080038b1e000e5ad80038036000e0018029805200c67b18031814a00c615b8031809600c62958031812e00c622d8031805e00c624180318a8e00c608f8031835a0fe2001c0fd000739fc001ce4900072d7c001c00100070074001c02100072044001c0250007091c001c89f0007030c001ce0700070114001cdbd00072d74001c7b7000700b4001c5c300072dc4001c58f00072d6c001c6b100070354001cce70007265c001c4b70007142c001cd7d0007006c001cfdd0007002c001c0170007202c001c26d0007050c001cf710007015c001cb6900071434001c33300071a84001c03d00070a44001c35d0007032c001c4e700073654001cdad00072dac001ce0f00072194001c87f00072c84001c0d100072d9c001c0030063088c018c4290063010c018c867006336c4018c5570063384c018c86b00632204018c9cf006300c4023c60d008f385c023c891008f21f4023c86f008f220c023c401008f0324023c87b008f1444023c471008f081c023c23f008f0914023c011008f2e04023c30f008f3d8c023cf65008f0274023c04b008f1c74023c45b008f26dc023c157008f2c94023c3e7008f00bc023cb57008f2d94023c48b008f02b4023c30d0ac500f611f803d802200f6122803d96ce00f65ae803d885200f6021803d873a00f6724803d8f6e00f6018803d8c1a00f600e803d9c0e00f670b803d912200f643e803d90de00f6441803d880200f6064803d96b600f6358803d932e00f677f803d8b8600f65b8803d96d200f6673803d87be) (ReplayFast.packedGroup 6 0x9b4010c60100432dc4010caa3078d006e000801b80da006e07e801b8912006e003801b94ee006e570801b8a32006e0fe801b8976006e055801b848e006e134801b9086006e5b8801b8042006e5ae800d96e200362df800d80220036172800d823a003623c800d845a0036037800d83ae003630d800d8a36003622f800d8b72003618f800d815e279a003c00d000f001c5ae400d81fa0036244800d8f960036009800d807e003625d800d81560036123800d941e0036006801b96b6006e38e801b83a2006e33c801b8506006e143801b88ca006e0ac801b82b605f2006c001001b01b4006c0fd001b1224006ca7b001b283c006c0ab001b210c006c56516e1001e07e80078912001e3e580078976001e1238007819e001e00980078002001e015800780da001e07e80078912001e12380078f96001e25d8007800e0036006801b96b6006e134801b85ca006e08e801b807e006e055801b8022006e570801b923a006e421801b8a32006e5b8801b8042006e2df801b8c02006e00d802787de009e13680278fb2009e0628027886a009e01180279026009e1268027907a009e03980278136009e083802789f2009e2318027802a009e26d802780de009e18e861a8037000400dc06d0037210c00dcb71003716fc00dc02100372b8400dc5190037247400dc9550037004400dc3e3003718b400dc68100370f0c00dc5b900370c7400dc61b00370be400dcb67097d0036055800d80020036005800d8e3a0036067800d84da00363008080800f0004003c0fd000f1224003c247000f09a4003c2e5000f0074003c7cb000f00fc003c4bb000f001c006c9f9001b003400dc37516b50036000800d81fa0036036800d80560036244800d848e0036134800d85ca003600e800d908600365b8800d8b7e0036228800d8f96003625d800d804e0036408800d901600363ed800d801a006e1b6801b8356006e211801b894e006e47e801b803600b603d8094804f0004013c0fd004f00ac013c489004f091c013c269004f2274013c487004f11f4013c02d004f009c409402d86da00b647e802d89a60612013cb69004f00ac013c0ab004f1fe41bc401b804e006e128801b81fa006e3fd801b8286006e012801b96d2006e016801b803600be5ae802f8a9200be017803196b600c618c8031819e00c612a803188fe00c6345803182ca00c651a8031897e00c659980318a3e00c65b28031801a08a2017cb69005f03f4017c09b16bd00a66c5802990d600a643680299c3e00a670780298d6200a62738b76804f03f4013cb5f004f00ac1fe402581fa00965af8025805600960bd802582ee0ff2005c50300170014005c1c70017002c25540218a922d7200dc01b004303f45af401b80da008200bce7f01f9002e4238450800b00e4002c005001701b4005c0fd16bd001600b800596ce001601c800589a60016002800b81fa002e5af800b8022002e015800b8026002e00d800b884a002e1e6800b8356002e1b0800b96ae002e27f800b809a002e17c800b8216002e188800b8172002e478800b801600961a4802586ae00961dd8025805e009605880258f92009611f802583a2009654784ba80372da400dcb5d00372d9400dca03003700e400dc01700372d9c00dc0fd00372d7c00dc0110037006c012c4d3004b0b94012c025004f012c013c5bf004f01c4013ca8f004f10bc013c0bb004f0f3c013c21b004f0c0c013c727004f08b4013cb57004f10d43124025951e009601c802581fa00965af8025802600961d0802596e200964ac802580560096249802595d200965958025878e00961368025818a009621a80258212009601f8b5680432a3c000401b80360086010802596ae00960128027951e028a012c01b004b2d7c012c02b0711008600d8021820600860028021807e1bc200dcb5d00370bf400dc01b00430b6c180401b951e000200bc017003703f45af4017802e006e146801b8526006e253801b8932006e27d801b800a006e010801b807a006e0af8b56802f005c00dc0fd00372d7c00dc37316d1005e5b4801781fa005e5af8017851a005e1498017894e005e00280178036005e00980168037006c012c2e516b9006e00d8025851a00961498025894e00962df802596e2009651a8025951e009a00dc0fd00372d7c00dc02b0037006c012c28d004b0a4c012c4a7004b0014012c289004b0094014cb57005310d4014c03d00532d74014c32b0053143c014c327005313fc014c0310053223c014c03b00530c64014c549005100ee394803b94e200ee5478b2a80632d7c018cb5d006310d4018c02d00631224018c56d006300a4018c2bd00632d9406b402996ba00a601580298cb600a612e802990222a3a012cb5f004b11bc0af401d899208aa00dc01b003b0074012c02500531734014c5cf0053171c014cfdd07f500961468025852600962538025804a00a62df802996d200a65b88029946a00a6547802795d22caa012cb5f004b0dcc5b4401d851a0076149801d894e007600e8025807600965478b1e803b03f400ecb5f003b00ac00ec4d3003b00b400ecb5d003b00a400ec031003b2d5c00eca8f003b10d400ec80b003b108c00ec17b003b2d9400ec479003b0ecc00ec45d003b247c53e401b808a006e012801b803a006e5ae801b85fa006e18d801b862a006e18b801b96be))) (q (ReplayFast.packedGroup 6 0x1e003800b911e002e43b800b96ba002e190800b8976002e122800b8972002e408800b84da002e0a1800b8086002e005800d95c2003659e800d8f3e0f1a005c25500172d6c005cb5d00170b94005c8470017280c005c819001716d4005cb650017042c005c1890017065c005c28f00171c24005c7e100171974005c8f100171544005c15d00171194005c1e300170f2c14f4005800200160368005800600165b88005805600165b4800592b200160048005800e0016447800590ee00165ad80058642001607e8005800a002e25d800b80160036067800d90220036136800d95c20036228800d806a00363cf83c6800b0004002c02b000b0024002cb69000b01b4002c003000b2dc4002c007000b223c002cb5d000b21dc002cb5b000b0014006c2d5001b2814006cb57001b2b84006c451001b2cf4006c4ab001b135c006c481001b202c006c185001b15c45b34009800200260038009800600265b8800996ba0026172800990ee00265ad8009800a0026036800981fa0026288800987260026004800d886a0036255800d96ae0036228800d954a003600e800d908e00364e3800d96ca0036020800d819a05e2004c001001303f4004c02b00130e4c004c51100132d74004c2e5001301b4004c8110013202c004c17b00132da4004c5ff0013033c004cadb00130194004c45107d9000e0008003800e000e0368003801e000e0018009968600263d28ae080070004001c02b0007003c001c00300131804004c009001b204c006c73b001b2044006c435001b2d5c006c17b001b2d74006c549001b0b94006c5bf001b03f4006c04b001b001c006c06d001b140c006c779001b008c006cae1001b01dc006c519001b0164006c1510019003e000800f8056003e004800f9022003e21a800f96ae003e409800f82f6003e062800f96ba003e2a4800f85ca003e2df800f81fa003e025800f800e003e190800f80da003e009800f8022003e005800f8a06003e5b4800f96b6003e055800f90ee003e300800f8046003e07d800f80ee003e1de800f8136003e10d800f88c6003e083800f8066003e00a800f8032003e037800f8c36003e0eb800f859e003e165800f813e003e132800f84d6003e079800f827a003e078800f8272003e207869680132d74004c001001300ac004c0fd0013012c004c00700130024007c025001f2da4007c0ab001f1804007c00f002f2d5c00bc115002f005c00dc5190037207400d401796d2005e000801780da005e5708017908e005e40c81c6801f0004007c013001f2da4007c0ab001f1804007c5bf001f01b4007cb5d001f001c007c321001f0b94007c549001f1354007c1e3001f075c007c0fd001f012c007c011001f00fc007c15f001f2d6c007c81d001f271c007cb65001f01f4007c61b08c50026003800980020026015800980da0026001800985aa0026300800996ae00265b48009940a00265708009903a01fa003cb69000f0004003c02b000f03f4003c06d000f1224003c00700132d5c004c435001309b4004c0a100130024007c955001f0f8c007c00f002f2dc400bc59d15cd003e000800f802e003e015800f800e003e5ab800f886a003e004800f9c92003e07e800f80da003e244800f8f96003e703800f96ba003e009800f99ce003e44e800f8976003e123800f80a2003e076800f944a003e07b800f8fa6003e3db800f89de003e285800f883a003e233800f9b5a003e6c5800f8ffe003e6d8800f8256003e709800f8052003e440800f939e003e134800f9b7a003e575800f9c2e003e438800f9106003e200800f840a003e5b5800f9c1e003e408800f803e003e70f800f90ca003e43f800f9642003e174800f9dee003e763800f801e0086448802190fa0086064802184da0086050802192aa00861f1802184f6008637080219f62008605580219ee200867e68021802200862fd80218b7e008601080279046009e55380279aea009e1e0802789ce009e13e802786b2009e5b680279de6009e46280278a0a009e45e80278fd2009e20280278faa009e269802785f2009e30180278106009e231802783ae186a010c001004301b4010c02b004303f4010c4890043001c010cb5700430024010c9550043271c010cae100432d94010ca77004329ec010c42300432d9c010c48f006d007e413801f819e2b82004c001001300ac004c00700132d5c004c43500132044004c0fd001301b4004c48900131f2c004c4bb001302ac004c247001309a4004c0cf00132b84004c5190013002400fc601003f2d7400dc5bf00372d6c00dc2e500370c6400dc68900371e7400dc8f10037062400dc19700371f8400dc54d003713e4038400980020026015800981fa00260368009891200263e5800996b600261348009848e002625d8009819e002657080098a3200260028009800e00265ab8009886a00261368009814200264088009828600260558009802200265b880099546002631b800987c60026004801b82ca006e5b2801b889e006e110801b96ba006e172801b803e006e032801b8942006e58b801b81ae006e394801b89a6006e17c801b8f8a006e301801b83ae2232003c001000f00ac003c0fd000f01b4003c489000f1f2c003c4bb000f004c003c0ab000f091c003c007003729dc00dcae10037006c010cb5b0043002c010c71d0043) (q (ReplayFast.packedGroup 1 0x162e68002800300042c5400396be000654780018002000e00480038056000e002800396d2000e00980038156000e03680038006001e5b8800792b2) (ReplayFast.packedGroup 0 0xe4000c0070003000c000c0390003001400040038486000a003c2f10005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12200000100000000152000000000000000010002100000000100220102000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12200000100000000152000000000000000010002100000000100220102000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12200000100000000152000000000000000010002100000000100220102000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 32, 41, 45, 56, 92, 97, 112, 181, 184, 186, 188, 224, 249, 253, 256] 0x12200000100000000152000000000000000010002100000000100220102000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 16 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j11.mp hpred)
