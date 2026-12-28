import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021e43a839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba344668cb)) (.fork (leaf 0x1d21e434867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1021842c851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1722dc1c837)) (.fork (leaf 0x10d1a7) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1a433863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e634c59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2dc59837)) (.fork (leaf 0xf61742d853) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x5d03a)) (.fork (leaf 0x17e27c4781f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a626c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61cc31853) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xbe16c2b81f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c234466851)) (.fork (leaf 0x1de1bc35867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x128820))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea2d44a835)) (.fork (leaf 0xc21642a849) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe61ac32863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1121ed)) (.fork (leaf 0x16224446889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61dc39833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xa213c2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde13c1780f)) (.fork (leaf 0x16629451883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e324638c3)) (.fork (leaf 0xd219c23827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1942a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xb614c2581b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21b43584d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2744c895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2fc588af) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19e3346584b)) (.fork (leaf 0xd219c32849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1b235c6a8d3)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023f4768bd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd619c32863) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da3945686d)) (.fork (leaf 0x14224447889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61d439833) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xea1942a845)) (.fork (leaf 0x1622a452889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xba16c2a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1181e9)) (.fork (leaf 0x13623c45883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b43284d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xde1a433847) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2dc53897)) (.fork (leaf 0xf617c2d853) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea39452865)) (.fork (leaf 0x20220430841) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x6d05a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1aa2644a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1b23542c855)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2d81f) (leaf 0x121812))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1941a825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d81b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be35c678c7)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642a849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021f42e83d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x87)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1141bf)) (.fork (leaf 0xe619431823) (leaf 0x124898))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a22c448889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc217c2d84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13a2344580d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b232463889)) (.fork (leaf 0xee19c31847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc56831) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15224444809) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744a815) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1021842f851) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c437851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433829) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744a88d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ea3cc728e3)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21842c857) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e434839) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10218428821) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668ad)) (.fork (leaf 0x11318f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x1622a453889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742d855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1b43282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca33462845)) (.fork (leaf 0xd219c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d432855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xba16c2581b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da39462865)) (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc33863) (leaf 0x12581a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4778b1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x130830))) (.fork (.fork (leaf 0xc214427849) (leaf 0xda19416825)) (.fork (leaf 0x15a29451825) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d234464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1da394668c5)) (.fork (leaf 0x1622b448831) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc59837)) (.fork (leaf 0x1b21842c855) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021f43d85d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x85)) (.fork (leaf 0x14227c4d897) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619431823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc758af)) (.fork (leaf 0x16228448889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c698c7)) (.fork (leaf 0xf61cc31853) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615429813) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b45282d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x10615d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2744688b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e234467891)) (.fork (leaf 0xe21bc3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629c51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde19c31847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646a859)) (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc56891) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xf616c2581b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18628c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21d439835) (leaf 0x134838))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1d239434865)) (.fork (leaf 0x17e2bc5388f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x10aa13) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635469853)) (.fork (leaf 0x1021c43786d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x1111a5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21a433865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1c237c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xce19431843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1a224447889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61d439863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19626c45883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x10e1c5)) (.fork (leaf 0xee1a433847) (leaf 0x12789e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf617c2d81b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c632c61883)) (.fork (leaf 0xda1a432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2744a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x20238440861)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xbe15c2781f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c2782f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a433865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da3ac668cb)) (leaf 0x1101b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2dc59837)) (.fork (leaf 0xbe1742d84b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x5602c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045f8b1)) (.fork (leaf 0xd619c31843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x16625449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2f45682d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a232462889)) (.fork (leaf 0xde19c23827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822c457891) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844f899) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc32835) (leaf 0x110619430))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842e851) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15e27c4780f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021c434851) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d633c6584b)) (.fork (leaf 0xf21a433849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x106a0b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb155b2b4)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762dc598a3)) (.fork (leaf 0xc21642b819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e434859) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2744a88d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842c821) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61dc3a873) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x20230440841)) (.fork (leaf 0x1131a7) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12222408809)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa33462845)) (.fork (leaf 0xd219c31847) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc53837)) (.fork (leaf 0xba16c2981b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3785f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x6604c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x18e31461883)) (.fork (leaf 0xe619c31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x114a27)) (.fork (leaf 0x1a62cc49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ba354668c5)) (.fork (leaf 0x1622b454831) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21642a819) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e63ac71863)) (.fork (leaf 0x104a07) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43584b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619431843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a224446889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615429843) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15a2444688b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc3582f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1541a815)) (.fork (leaf 0x1c629451883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b839)) (.fork (leaf 0xf616c2981b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18624c41803) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2c45782f) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda1ac1682b)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219c32829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744d895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62dc59893)) (.fork (leaf 0xf21642b819) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe619c32863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10760740c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1171b9)) (.fork (leaf 0xfa1742d855) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3b47586b)) (.fork (leaf 0x19623c45883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda1341680d)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xde1a433827) (leaf 0x12781e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x114197) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d432855) (leaf 0x13583a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0xf617c2d84b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12622c41803) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x72064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a632c61883)) (.fork (leaf 0xea1b434865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16a2744a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c69857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2444788b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19e334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1a233c668cb)) (leaf 0x10e1b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf21642a819) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x4f01e)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x118a2f)) (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc29833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b45282d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee15c1b817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0xce18c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1622bc54831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f22e45b839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x19224444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12681c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ae2644b893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee35c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1021842e859) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e635c69853)) (.fork (leaf 0x1021c437831) (leaf 0x131832))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2844e895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b849) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d6394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3346284d)) (.fork (leaf 0xe21a432829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3946686d)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae15429843) (leaf 0xda19426845)) (.fork (leaf 0x1d22a453889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742d84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19623445883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1942682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x15222414809)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ca35462845)) (.fork (leaf 0xee1bc34867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf61742d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ea394628a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac31843) (leaf 0x12589a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4768b1)) (.fork (leaf 0x13a2644a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1be17c2d84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744680d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xf21642a849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da39471865)) (.fork (leaf 0x1021f43685d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be344678cb)) (.fork (leaf 0x1d61bc35863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7)) (.fork (leaf 0x17e2844f88f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe619431843) (leaf 0x124818))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c69857)) (.fork (leaf 0xf61cc31833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217c2d857) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc3382f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a232463889)) (.fork (leaf 0xde19c31827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22844c889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca334628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023c440871)) (.fork (leaf 0x1de2fc578a7) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1021842f85d) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13e23c4580f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c437869) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d63346584b)) (.fork (leaf 0xe21a433849) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da3ac728e3)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21642b819) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023fc778bf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xce19431823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x10e1ed)) (.fork (leaf 0x14224446889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22e454889) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc35867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844e821) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x10f1c5)) (.fork (leaf 0xee1a433827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d42a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0xf616c2984b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b435865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c634c61883)) (.fork (leaf 0xea1a432845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd219c32863)) (.fork (leaf 0x17e2c45788f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de3ac678cb)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16e2cc53837)) (.fork (leaf 0xf617c2e85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3446784f)) (.fork (leaf 0xf61ac3182b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x5702e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023045e8b1)) (.fork (leaf 0xd619c31823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16625c49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c2a853)) (.fork (leaf 0x1da2b44682d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2d857) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744888d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c234466891)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1822e45a899)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1da1b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842e821) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea35469895)) (.fork (leaf 0x1021c428831) (leaf 0x105603262))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1722d41c835)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x112a23)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e43a869) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20340ca435d92f20d721b4c94714fe24321b0caf716710d7e405880903290d361a68b2886bb25dc0ca41a7834e2c7a1abc43716510d564a2894716710d4e21d8b2886a32bbc57a8b38869f12dc5c484b8869b27944f78b27070a10fa1a4c8c115b628b21a2c85916410d0e5eb8342830f061c59343438ec6065447588b712150d062728b8f09cd0cfe53a8a9d067b23b452d411982321dc4595433b963a21a419a43398b562cb219bc8b512150cd658e866314ea1e82174c2e905c6064a03bcb2b096612ec03b84f1032d0cc658f81290abe0672197c12909bd0cb659687ff15c22b12195c1c70ec21d62194c3fd07f2065a0d0c1a1163d0c9e41e8312862b2b8457283ca862725244a181988623122c2d9430f89360c362f485a685eb270417a42ff874a0e9c0c94187830e262c17ac9c503310bce2f4809d046d0bb65bf881285c317ac2d342df92d225b40ca42dd87420e7c0c942db84822dbc11e4187964e261c0c3898a85b30e441c6819285af0e541c9819285ab0d6c1b0819685a73f647f44235846a3862168c2351c2d0b3e11a8e14859b08d470942bd846a38420ffc1ff1a5d0ade0ff8d2c855f07fc69542ad83fe34a214ac1ff1a4d08161028d208527081468f4291840a3472147c2051a350a361028d18840f081c681428b840e3402144c20719fd0a1e1038cfc850b081c67d4283845e328213dc22f193d09a61178c9c84cf08bc64d4265820631fa112c22518dd098e1128c6c845308a463042318452317a104cc51046208246214261846230fa12fcb151191096e2278b2884b32b8435b881284af2c6c051846d01b909564ba8b2908c210da129c39b032509463e887690f4d093e0708b1a846b38340008e0e8467257c4b18b38833b067458f422b9636037401780e28447283c508819484432c743d38bbf0f49087663b8c7901231ae40488b26840f33dc0e38cf8840b34540958d16840734145b38d0683ff348c0e98d24820f1ba4590400b80163374666400b8466041c1178ca3043e32541158c85044a31d41028203040e087411081ff00163f9c7f28c048017002c60941ff83fe3082110c2211855087610e8c38840f081c624420384063162102c22318cd041e117821f020608941148cb7197232946538ca11922324c6438c8118de318411a8209040a31046218c3d1862041c617423598a2312c0658b1a846732ec6644231846230b40cd8c2e84630814618422f992e073464c421f820608ac6414103845e08c410f8209040a314c62a8c4d1882310c61e8c31020630ba118c22918c508be1128c70845708ac114822318c908ae1128c728453316c0018c5c844b31a40e28c6a8447080c10f8c568407081c1018c46840f08741038c36843b088410e8c28844308841118fe51fc6300a111c00b182108860ff8c1e843f080c1048c448407081c1018c34840f08741038c26843b087410f8fe31fc2300210fc00b181d08760ff8c1c8413080c1028c328407081c1018c24840f081c1048fe11fbe2ffa104c00b1819081e0ff8c1a840b080c6118205040e3f747ed8bfa840f002c604420583fe305a101c203040a3f7c7ee8bfc840b002c6054203983207fe58b8c1480172c4c603400980122ef400541fb80122eec00541f580122ee400541e780122edc00541df80122eb4005400780122e0c0054005800a2d2400341d3800a2d1c00341cd800a2d140034003800a2d0c003400180022d0400141c780022cfc00141c580022cf4001419b80022cec001419996322c5459a4197962e2c4c5994195962a2c64598419396262c5c59741919602002a0c7c8e7000d062e47280068313238c003418791be001a0c2c8dd000d060e4578002830322b4001417f9146000a0bec8a1001505de44e800a82cf1e3c003415f8f16001a0aec789000d056e3c2800682af1d4c00141558db2001a0a9c6d5000d05463698006827f1b44003413d8d46000a09dc699000d04e634b8006826f1a5400341358d26001a099c691000d04c63478006825f1a34003412d8d12001a08dc687000d041e32280028207190c0014101800e18fc00240ff800e18ec00240fd800e18dc00240fb800618d400040f9800618cc00040db800618c400040d7800618bc00040d5800618b400040d1800618ac00040cf801218a400540cd8c4a0022064c6190011031e30b8008818b185400440c38c06002205cc5ff001102de2be8008816b15dc00440b3890a0022058c47f001102be23d8008815b0b7c00240ab85b60012054c2d90009029e16b8004812b0b4c002408585a20012041c29100010206147800080ff04fc002407d827a001203dc13b000901de09c800480eb04cc002407382620012038c12f000901be07f800080db02e4002406b816e0012034c0b50009019e059800480cb02c40024063815e0012030c0ad0009017e055800480bb02a4002405b814e001202cc0770009014603a8004808301cc002403f80de001201bc06d000900ce0358004806301a4002402f80ce0012016c065000900ae0188000805300b40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x12de25b8b2a896b12d459544b989722caa33ac1d30281067e0cf8b1e82e705cc58e467382da2c7203cc00300f105a60b48b1c8cdf05bc58e417182e22c72336c1c70eb119a65198b2a8cb71e9c58e46598f422c72327ca35165519360fd8b0a8c972b24596464995862cb2323c859164119165158b2a8c872b2c5964641958e2cb231fcac51659037e06f8b1a81bb037458d45a98b522cb231ec1c50d49189e42a8b208513214459042698012189a114c28904d232ec6768ccd19a232fc1148ca5020e329a134c269199911de76984771da918ee4298b2088cf2c84434846682d705ac58e46398bea04a41024637817e02f40c94635963609dc02680dc8c6735943ec8d6686930d245954495892a064a071c0e3163518c60cd88ef0cf2193a317ca5f17da295a2e1c5c3189d09a61348cd487170e2c7d6462d87163eaa10ec21d18f5160e2c18c8a8c5705240a582528c53028c13b82368c4b08545b482188c4723044c743639d020d8c741457f838a0e442bf46219b6a20c46db461f9da6271c76a461d9b6a20cc6db46198456065a30bc7e103a2066430ac005032d184e6f982651be1181e6e18dc51b6a36dc6d48b811b411816740894b1d05180e4ea8b388c03219442945ff859213a22f9c12909cd17b653785748af30c4c2bc8198834b069458f45e595b22b4c59c45db870a10f22eccb2b15c22b9459382ab096510de21e8b93086d175e54e84f714ad174e59582ab0ba212ca2e4c9c3137e2ce229cc96b12de0c361868b2c88332cac15384f1096d0f5659582ab0b7612ca140c0a30bea08da13dcac712d62c9a132cb2116360a044458b1e845f0f54596421f826204e448442078832271c59342058ada14e208cc19b0c9d045e08b81191639080e59584ef069d07fe4768a6d1225040e58d824f16ae039a060c3fb07ee2cda005c2030b9207fc10282251a26081c13d82650016040c10f822f19e633d465d80c1194e338c3778c78818331fc64985d3194a338464380c11635174e6508c8f193e32d46628ccd19b109961328caf1976330a13dccbb04f6331466d800b19e917266988d3a8407353c6a685c91a7a080c69f45c9844a343c14982b7051734c469c4225851617241348cdb044a09ec66345c999e209a466a8ccc84d3089465d8cc284530824655422584120994658420984d217242e982250452170c10445d3843a31f22e4c5831919170e58d8c4b00ae31322dfcdff000e38022dbce39000a38ea2dace4711e239222d6cb1b1e1e11cc786452f9efa29dc7bf438b87163ea42978fa687172cac1c58fa90a923e9a1c5c38b1659168e7e481fb1f950a0e7e880091fa509ee1328cb50506160c10f8c9084cb09ec2d1821d04c9168e2c18c8e8b4338b41658e2a8b372cac24480768b2b047c0d581a48b0f2c7c0d780470341160e64380a5191116066708ce30e961d1c0cc457f811a021a2bec493054212f22bdc65d0f5115e645d89128aef0004175829f052d15d652f8bef14b115ce4b986ad0d4913ee7ae84fb1ebd056e58f87c702b604ec0cc456f964e158c5f9898c8ad3158441f83548ac72614593415b963e12ac0ad87c68ac3210442283128ab301cc04d819689a3048426845559da63b541ff89db164d154e5968ac317e62b22129c39704a5154602d805f042515360368067042515262df85458a5e2caa2a1c5ad165914fe1f4808507dd14e616484de8a67281c50481948a631e8c58e452f95be170c596452383aa075c0c9451f90da09bc58e450796a6085a27fc247021e086227ec127046d13e60eb808689ef23e447d819480af1a0402b8b1e89bb2cac29b84930965136e27884f3032d136625484a70325135e593898b17ce263226ac987164d134e5168b2a89a3091c11f4073846e08f403984c58492065a261c2f507d613064eb89dd033112fe53688f314b112b6088834e89571f1458f4485965613cc08884b889070b04278848189d22db427143bf87120efa23fc2c108120faa1c0c5eb070111f63a6874f167111ee356870880e301c40cb44679642203442940e1804e009401b846701ca2c6c5aa80e087173e9c7d4838b15c62c9a228c55d08a111e6434885288ef27444e6819888eb23cc5078a5888df17441e5446b96d6068a233cb1b08c22ca2231c313121d117e189890c88b335ac6c0424d9b6a09346db445185920d62072c0e51635113e4c78b2687af122c1eb444788c22ca21b0caf106c1069e58f81a716da0682221c355121910ee3b1875883cf3e440f38f9288731d8c0ca43ff9da60ffc76a443581ce2c6a218c1991176263a215c3890b5510a65788af706a9109e58d8b5501c1108e594843b173e10da210cea51d75105654e88ed14b50f9e78d81df1e390f9654e8a6287b33ecc1ec43e391822caa1f0cb29073210da1efc49b0b4d0f7624885a886f30de47de43d986f23eea1d9c3b3164d0f5e2dd85b087ab16c45bd85a6878b2c74434815c85630ac41e243c99252248448643c5918a2caa0aecb1d0f4605743d043bf8b7616aa1ddc9ef076f10e459443b58b8216b21d9c3cf17120f421d8ca9d14b50e8e0f383a287573d7427a8f5e874714bc276854f0b010e5658e87af0f450e2e7d385d31f510e0e49f8bc912790e060ec85b286fb242c5f5890886f33edc0fa8fb886e72e9c21f437194ea23b452d436d901e) (ReplayFast.packedGroup 6 0x15162ea85448eff17d409486288eeb17ac2d3477384762dac11e477183ca078c38c47658eda291432247599526299c5304673963a19cc5b281728a932b6c596854903b2150a3abc1e103ba1c623aac65702311d4e0a481928ea3123c2468192894b284c2528b2c8e9f28142f3822e8e9b0424092867a8e832a7452b473f8492026c11d473d96562bb4460868a8cd32cac3278669117a1db40cc473b90ca21720ddc5eb0bf619220dac1b503760ca224acb1d035e00ec0b6446b847e2d6c12041a1963e11ac0d0449394de298a13cc493092909c61388279166d1ce659581150a8e0aac2e98baf09611cde14e82968e6b0b1c14b43d787ae2cb2399c1e503c6064a398c2a1052d1cbe13282888e5b06ac0d783288e57048c33d4729894612840c94727963a151c08a872582d22dc40b54723835606bc0cb472194ea15d238fc5bb0b651c7658e803b035e19ba38dcb2d15b6281431f471986020c0c0c94717941628340ca471594161c4e46a868c8e0b3b8477183ff1d8e3aa4759470396422194323470189de177427446ff8bea049c26f46f79e7a3d4a166cf2f1e060b3237aced91dd91aa67578ec88d4f3abc76146a59d0e3a72351c2631ce11a8672d8e708b7f396c73b45b58b7e16d234fcdbb1ba11a766dd8dd68c2f36446d246019b2236aa14ac2951b010a161428d5c8b43350c6ae42bd850a355a147cd431aad098e2d08263051e0af471145a18b423972131c60104c61aa46f446018bfa1a9c6e945fd8b461a946de45a385d21a8c6d342e985d21a846c942e9852a1a7c6c14295851a1a746b6428d850a0a546ac4285851a0a146a240359642051c3008b1c801b003c006819b009e0ba401a452f8fb6072430b443b838e2834406843a8717226c42542b5960e1fb2118c5fd056908261048cd10462168c674428d84120a342978cd283cf079c1c546b183ce1ac22e1c5c30d611bce7ad8f6c8ddb3d647b646eb9eb63daa374cf591ed51b8e79b8f4a8dc33cdc7a446df9df20b4236eced11dcd1b6e7678ee68db33b4477246d79d9e3b9236acea51d791b4e73e8e928da339fc74946cf9cfa3a52366ce7f1d291b2e1578e66846b377411a46c99bbe08d2363cdb31b8d1b0e6d88dc68d8336cc6e446bf9b123672005c00b1af11af60058d7684131af41048cac8d7b32a466042839f820a0a15bcfbf05050a4e7e08fc485173efc7e24225844a3582130c2251abd002e112800b1ac508a61308d46844b1af414582b7052608a41128d108d7b09846a546b984c23522141cfc305050de67da837887173e941c546b19f460e2a316cfa10c59184e7cf862c83cf3dec0f345c39ef2079a2dbcf770b8516b67ba85c28b073dc42c142d19e160b42167cf09059d0f9e78383e70b5a3c521f3c3e71e450abe71482ae855b389c15642919c4a0a422dace21051d168615e85b50b6e387c2d08e2e8b6f16dc71e45b58b6a392a11acdef04690a1e6f6828684cf37ac13345bf9bce098a15ec6a9057a16fc6f286131be916fe2df8e028d53373c353cdb90d4b368c351cd8f0d4335fc34fcd690d3b355414ac2851a810a366738230850b168c34e8295051a342467282848d3b34c469945a3999e14be6548cbc843b30f410e42d398760872141c2d30506168c7e7428385063f5a169c2d30a5e168c7e6452f85063f520f3c1e71f1e14bc7c241e783ce3e622e1c5c31f1a14bc7c145c383ce3e5a2c1c5831f1614bc7c0458383ce3e52168c2d10b5a3c62168c3e71e4d0b3e16785ad1e2d0b3e1f38f24859b0b342d68f12859b0f9c79042af855e0b342d08e36859b16dc72242af8b6a394a156c2ad055e168471a42af8b6e390a156c5b51ca10a4614882ad0b4238ca156c5b71c810a462da8e4e851f0a3c14885a11c610a462db8e3e851f16d47264235846a0a3c3098dfc851f16fc705428785a20a1c3098dfa850f16fc7044267859e099c3098df884cf16fc7034263859a098c3098df684c716fc702426184c20abc1148d0d052109866988d36846308c4156828f050e342a118cd311a6908761338583043a098c11882610b85180e50687670ffe19b2239c473163509ee2de85d50ba209ea27cc1c5013a13e2082c1c7029a048c08245559da63b542aa86028d37071435486a48bff2ca41ce8461086d07ee0fd8b0a8bb72ca422485da8bb3179c2ff457b838e123c08581048ae72c743ea857a8a0f2b742ec44ff838a15ca087c247021e141c27f43bf877e2cb22d7c1c7087512b659584f3095900260048b1088f71b9423d425184a22c72187c30f16590fc61f78b8f07e1039e58d80410062039a1f6c3f316ae0fb20b7c70b179a1c420a0c1d309e6047c0d58111028105b658e816d16c605ba2d5cb2d0b5e2e9c2d54427884e03921a7c34f16551a6642a8b208177073405d46978f8e2c7a34ac7cd163d1a4e2d78b2c8b4f169c59645b18b622cb2348c7c9163d1a3e3e58b1e87970f2c593468d800222c2345ca2f16551a2600288e88c3707ec30d444188822ca221fc43f165110f621e8b288d0f215c590468590a62c82341c98d164d1a064c48b26852f000414b467f93162c9a33ec1df140512ce2598b2a8cf7071c08243cd879a2c9a1e7c3cf164d0f4e1e98b26890f077c24343d187a22c9a043c1c5010d19de0cd80348347068c58f44bb89762caa258c4b11655))) (q (ReplayFast.packedGroup 6 0x1fcc36286aa85bf0b7c3574987963a198c43b8658815702ac0cb49858422019410b49839b5236fa44dcb1d0cc6226a1d1c3a3018116562ca8b1e930301ac1f844c5848e13124bfc38f12fb17042d9497b89be02542734393965a17a40ec85aa85c70e4c14e82e31089166e59585d10552166a07fc90d030a03fc0cc4975893a1cd24b7c29d0665259e33c89658caa0462280c82f0fba066227ec501166d073e2fa84fc8397072c0e78b3692c7027c043496191863d124afc6b3033125762af84de92b700c40cb4645822e19124abc80712a72be456649518d5a22e40ca407182e22324038494d88f22c824a1c1df167124a64948b20927f028c1f7493b81462c6a49cc86902122c7249ac8670d6e1c22497c8830006065a494c8650d0924963fd8ae1159923fe47f8b1e923f08fc5aa823a83472c7c0d18b4d0349247653a8a62923300b4081490384ca22044814917807e00b40d147038e062c82481c0a3046d24062c38b1a91ff011c47ec277033919be02080370cdd1c0e440870291ef028c06f4111822213cc25e48e9849e017406e48e79d161812472c5e90bf6192a0c4c9130d6a06240cc41c99aca359c0e481d1032d238e23688e181460fa2056c0ad032d237e58e876f14de19621eecb2d0b760f7246ecb2b0a6a174a448c06900c6083a430c5bd10711eee0e981988f3727844f68b388dbf2c9c570886c8d732c9c430868084531e6c6a98b1f163a34fc41082291ab635ba2c1c8910dbd0b363dd889105990b4e169858287cf22441f345b58f361ae2131c7af0b6908763cd87af043a098c73b42918f5e0a42156c7af05591b2e3d786ca84c31e6c13048db8f3608a2142c21d0f360a12112c79b04491a8e10e879b0f5e1a8a2d1c79b043a168a15ec21d0f360af22fec21d0f3617f46e842958f36087414a428d8f36087414642098f36087410442e98f3608741748daa8d7f002c35f45c385a6170a0f3c2d303cd1ac616986b08b6f0b4c2db45ad85a616b2371c7bb0dc51b863dd86e0859f224416742d191223bec16848d98f763cca461c7bb1e6917c637286e70329156e4f6864c8563230c1588b2684fb17c42ad846904fa183c13448d78dca1b9c11148d3824e19ea468c19304a6233616383e891972cac0cb84db055212d2464c16b007e05c2463cb2b032e136c15384b4918b04a411f48b3964e065445588b509a922c61268dc2914f29945358b388ae72c742b9865d0faa229a457c52b1edd22b63408be30cfd22ae4b88973032922a62af81250339229e5eb8530914b2c9c1c283290765102e40383448807100c2058b3691470bac178819291432cb44038af90c91227e58f8a9d01fa1e4a21bc43716510c265938eab07fe0c2244ec5f5025208e244dc8710cb1226610e879b051a116414a86331aa5225e46183c70122135244ace551cbd223e1bc861307b2223a446c8eb11de065235eca7514b1002e3cd86bd112a3544449888d00152256130800a9127208469e47bb9e521294795479b9a0a045c68342d39f121e6c42a421d843a199c16947af8f5e2c9c3dd48919dfe27bc77e488f9f8e0a0a446c2290449222e2ae852c8fb718cc69f477b8592157426f468f963e1dec3ed868e910f27742b14883948a290c0cc47658eca2caa2b8c5710abe298243fc2c107f20fb23cfcb1d032a1d843cf46699656066433488bd0316244a43ecb2d15f21902436cb2711861adc26a4861979a113a022c0e1008a19da42dc55f0a59202e536880a90b32444489866714ee05aa42bcb2b096a12cc063879890ab2a7458f485394ea298a428ca771219212e58e866314ea05720fdca7103f5211e1508844830b24340c2890a82b706543bb815a908b0b1414b484394da2caa420c0390ced0d0626d8340907f137c27382c100fa065a41ec313033222f448948398bd216ca004caf5001120de1d58f66906b3d447b148339aca07046b34831823e13cc1a0482f9b6a20dc6db482d8c66354c14743099d663b1c76e420999760822183c307061205aa415c87104b120967ae8a451ebd20866b281b31acd207e769840f1da920664a4878e82b7088c0ad45f98bf217a432047e389c62e342734769963a1da43f1865a902b028c06e480b965629d453b87d7163920266b287e11acd1fb62fb85e70c811fae6c68d948fcf045410847df8b7a16ca3e6ca0f0f991f766da88391b6d130676984c11da91f5e08a84b880132a6400447d394ea29620a9c44f02a613523e7c2c709bd1f3645a868c8f9715c458f47c985fa0bdc0c947c792722fa449d441594ea10523e2cd650fb6359a3dfc047033d1eee70d82b11c391ebe70d88c31c391e6627787988edb2cac5028a6d0eda0d223adc75b0cd91ea62308b1a8f4f23040ff46958cda0652240c2c70901056e0ca875d0cd904be7658ee081ff04ec097869481fb03fc07e812f02b51e962328b1a8f4702d459b47a186260664469893e8f3f1964099865a8f3b29a45398b38840f081c0cb479b9f0e15c47c4479989da2cda3c7c78f17d21e4e3388a9d12751e464868be3121d1e3e3388a9d12711abe357863c8f1b0c4c0cc88bd03fd1aae355863c8f17134c0af864e8cc31984486813b0a611e2653688c10d6b242c09a891288632c9c0c382f50d6a10c23c3c5c10b511e1659388c115da13523c1c663150a242a3c0c86910b9) (q (ReplayFast.packedGroup 6 0x12ec5b484b6967b03cc06f4b3b898a1892581c9e516052c362f58b0c966b18dc58d4b3388c22c6a598c9611ea90efe59685eb077d1d4e0a58752821f043c59846658d3e098a01ec665007a2c72598c4c5032e023c10c44b1855612c24c1cd8d049a36544c14b2f892216f43eb4b25965210fc5cc843c964717ac314498b945225ac4c5843e963302f405f863704f20416086810484831314120413d961e04f43214b05960a2c5e6528107194d2c566cb8da915212c4e43b8e7896232c9c4f286b70ac51f5e59585370fad2c3e47988f5032902860c980a107d12c36248861107321f7a585cb2b14da193a584cbb10a852c1e3fb87f903292c161048ccc9607195c4884951964e1ae44a884d69603052c0a482fe95c72cac153841916d212ea4ebc09915c51eee20489d70f752bfe5958197055201da470c5f511c12bf616485f511c52bee1fe809907e12bde59088670c752bce59087fb0c752bae0518ac895cf099c6df8dd495cb010401880de95c7103c1f8407b80f6065a56fc38915892b261f48b9d07d52ace5598648958f0c244e6448781d6121a562c32910fe0fbc04c819695870f2c03383d284cf1ebc13342638f5e098a143c7af050d1b263d786c8846b1ebc11a46a38f5e1a8a55ccb1b08c20e1405183f104560ca255bcb2b0ba204542588baf09652ace5ee864295632cac0c9810b15611eee3dd819695632cac3a884db069d2abe15c8296955702fc026867695532a7452b4aa7825213aa552c3f300c20fa2551c5e70bee192a550c25303261c6439a4a9f941227aa54dcb2b022613cc25c47eb9b86181c31087ea952f28242f64a958ba20842281c5030a0a065a4edcb1f0ce2276a4acce8112b23a0a548c24d1b7d24be282892e8b7316e430d4a8f8ce21f5434b49c193822c9a497c503125d2a3603a84e89383257c0c348bf964e270445f4a89941a16ba4aec12912b928de1258245166d1aee3e58a368d371aec34d491f848e048448f485f90be21ec3234a8794ce2a54531478f8ffe20040ca40fd81fa1e3a53fc56d146d29f62a285bb0c9529e6051846107d11d263a4865f0e0d1ebe6f1826f1bc108963d7822514ba356a112c2251ae529766b28d671aa62ddc6a84a539d3228a474b4a458dce1d52521c7170d2928fe2a28adb079d16162a285850c9528f60ea849f11a528ee5028b2a9473029c1e542bb85760a5a46fcb1d10ca237a51bc5e9065d255654b8955126d0b5e59682d70f0d28d658f8147033928ce0d881ad166d271e502836d159926f6356863c842b065c262808f137a271c10a80ba94632c6c230822a840b08142b682c9175e1382517c02f0082067a50ecb29070a117450e4a2d9a7e168458e8d6f1ae220846a8828e94572ca423287c90845287659482e514391f4676e8edf0c3e3afc353476b953a298a32dcb1d0fa21dac32d405780ae2c6a514c39d165122fe45f86b8944b13dc4b34a1d889211023c1c8b70f0527f645589ac837f3d8c2db41b7836e06fc19443d1964e0f445a983d28d8f2b6c3714693965a16f434946c18d8e1b046da8db71b5a2e046d0470b96562b7426941518e16054438448c38a8a2b6c1c946e3965a18fc5f086428dc3041c34246199636094c230853f0c3100fe59584b702e205ac01f84da85a30b44371429185a21b82133c267052109861308d728f5f08946ba46e391861b8a1f3c8c31e8d0abe1f38ed91de50ab615687af055e39a246cc2ad1cc921de1568e6287cf0f9c46c42cf9dee0b3a3e5caa10f9509be137887716391fc629987f093f300544fc49ad81f226b216fc0db05bd1d3e252874e908f0bdc1c6884691530e64594440b88162c82041c14d115102060418081075a0fca421c48d108d1f3647987cc85470a7415182a11086244a3fec53514ee15d22eac2b1143a2cac08a85d509651dd63fd8b2d0ffa1dd238ac9770e291d360a1874c93ef123416387308be717a42f942f985f227f2171c4a105c513f67ae8f5f09f613f2456c8ad164d00264fb80088aef12341cb82c70aed288e3fb87610cd90ace1588b130565097e158825e8b4316d42d04a21870e0fd250fcb1b012e038a50dca75030928664608a6d1215285e5708640942b2be43204a13893a127c0c94a0b8ff618fa501c65f122128064608aed132127fe107811516391e0644088070f0127f624e884493f73bd4167432d965a284419647f1832a1df43f889ea93f31ca442247f58fea2cb24faca7513e7198c48547f592d62b843fa887c92a725ac4a94655963a195446f49eb8ece19b24edc7d50d21039602780e492a7088c4a9475b8eee1d6a4a9cae10fea254a328c4970932064a08cc65102312766460878293ab2c6c0718b4d01c9160e2c186e093a70a3414a8459104235424e8cb1b01c62d3c21a421580b6017c10a49cf9dba273646c8ef107cd272e51d8f5e939303b458d49c780ce01b410a49bd80c601a410a49bb8e1a2efc38749b9900a200c0ca49b399c633840768b1a933b018c4ce49b195d2193228fcb210a3e26be3138bdf0d0926b629988b90d19268e54985c88deb3a045cd8e82859b1bd416649a19642189c342826517be08f24cec06904251a4e59685a9174a1a4a4cccb2110f2218c343498f91da29dc530498d963a05cc5a5817093171124593498996420a245e986468fe713cc09087e28d5f) (ReplayFast.packedGroup 6 0x1eb4110451796421fec342450d812e065a140c03f163a0a044348b208927043433d42818502076c31d42818c76147401f8b1d102a2c6c3c289670a2e14343e58b210d321e0440782650446124c44384cb05011e163e58a55149e1e14590491d95a2190228ec50d0a2e2c7c28d851d0a32216a45fc8ed1239226658e866314ea0572447cb1d14de196a443cb3f1655214e0688a2485c30e64170482996422c1c57b4815965a07645948b2d0a2e14641cc85e70b4d1f5646085628d8b2014362465d963a1f5432e85309003076c342403f807e2ca2117c1310e1900fe01f8b2b045e28143e587868f5f28c43d4c53f00e508be5968399045d1b1636289bc845f146459685170bce08ba3d1c9ef06a51c4e45c87128b6f16dc35846778d6e19da204ced308123b523c3ca6d11da298a0dfcf411ece3d440df86b08e7f230426a468f917e270233ac6b3110d19ae20781968c87042451e46318cd6046608c81948c270e6411745fb965a0e3c3c345cd8f22197c2bc456988c220522b2c1210ce912de08a80b888d72794459445793761c3c333816a81c31ffc40088b280870384021417b8c621a920bcced3080a3b5209cc12d0e0d00fe01f8b20819b0ffc75440b582721e4a04ac61307b100fe28b850d0a3614642b48115007e041c46b8b1b04aa02e40bc850d0a2e15a408a80b90a3600fc08385191636095459488d70dca1b9c0ed880d100e0db458788b50f9a2ddc1658b57016a12cc32185cd0ba217ec35c899f08c2028c1a983eb015e102404a80cd045601ca0bcc63f01ff223c59440b98a8a2b6c2594095946e1e8c139823c807f00fc43385690ff618ea01fc095007e21a431d403f8ad203fc04a813d022a143428e816b007e2ca428d85190172009c12a8b1a807f15a407f8095027a0454594850d0a3a05ac333817112d62fcc51485170a3614643e584570b7a05e458f803f16520c945af8b1a807f11ac440868f02f6281452a8a4d007e1e440e6831288d704f428b850d0a3a11ac50285f50e7d11ae58f851d0a1a04f428b85530bf60f9439f4457896628145368a6311d905ee28b850d0a3a2a8c1f284b7007e1ea42648aa482f3145c286851b0a3a146442d413d84de1a1205cc51703ae075455040958ad203fc4b8836d156a2aec5608807101a076c5f98a29022a145c286851b0a3a14643e5813d0eaa298c5368a75096e12cc05c85cd02f209bc0b888c9012a2c7c33c41798a2e14343e58abb101a2ad4560813d14c629b4259880702f2076c2fa893a82f3145c2868a6d0966173405c84b714ea1d540ed8a290a36147428c81711192025458f8678812b2ca42b2817b02f228cc2358457098a0d5c58d8095052e2c6236acb45162e274a35fcb45162e2262352ca530d4908765a28b170f5e0872351ca530da910865298420850b2c5c1424631962e2d1435145a3962e2d142d142bd962e0af22fecb17168a17f214acb17168a0a52146cb170519082658b820888b32d1422c42e9968a2c5c1744379968a1afa005cb45001636246cf41b7836e0de21ecc1b707b116965298ea08af72d146c34219968a36120f4ca531d4503fe5948569022a143428e821904de21a40b585170a3614644f2866701fe15a408a850d0a3a09bc434816b0cce146c28c880f03d22d441118631163d07a62b481150a2e1434407880d161e2ddc259854516ae201c0ed851d0c8617ec39f40ff81fe15ec2a285bd03d218fc38d8b51096e2c7c263803f0996261444089888af7145c286851b096616944608a6d00720df207fc569022a143428e826f10d205ac33389e5119205c428b851b0a321f2c4298b51140a29545268b1f16ae12dc25984c7007e132c2a281cd0af619043188223038a13fc39f8aa1110220a401c868f01fd26164c482651636025c11c45a5896612f438d85a503c207740c984c9052d214e5b684bd130a136a39fc4b70e7e00fa10ccb290ad2045428b850d0a3a1f2c31d81db101a203c5878b0d16ee12dc2598b7b163e086411186570c6108662a28b0f13ca045432188530bf624ec0b588c916fa024410c824909b52df6333870896f7145c286851b0a3a146442d4b778f9628145368a6296db15142de863e927707dc4d0893a8e7f132c39f4b6b84d606b40b84b6992ce088a1f2ca6d140a23b41f24785901a203c27b8a628cef27943c240b5816a145c28684b7022a2caa2b4c5170a322cb459483990bce08ba193c569064e0d52021c0430ced2d9e59685b116fa16a25b0cb1b08ca0d5a5afc3b716ba11024aac67112a900360c98637007200325adc039017e0032343c1070d0d2d6601c8aaa96af04542de84b281d309cc0748a1e96ab18dc1ab488f88c20f823d1c4b70f4602e625980b9096d1ac60db86b1111d2d46252885a8d17049c4814645822e1a2c5fb8644969f29bc52c495d8bea2572385c7670e1517762ee85ef14651a7634e8266969b04ac2554b4b965a2b745054b4994da281452c4b4780fe065a017c02f0082069a54ac1151529181e73586f4836f3ebc2fb8fb0836b36bc30340c1836a06dc06047118e1a2f0438847a59652041c3d28422843f087c09c8bed12211cae59488f1020e0d5c2308b1a8217042c3954b459af6076c6be48b19b4236b44584b43965a0e642f58b0887bb2cb4308838f07b92c265968b090b4d2d06455868c967f)))) (q (q (ReplayFast.packedGroup 6 0x4942494bc5823e13cc3f14b5588ca2d524acc14d0325252e02a846512960d624a7ca0512ad1b3e576876713d61adc433812b05da08fa280ce6b0da61b3c7408e8312b239e44a788770a022e3e6df828681eb2e3c59540f399c6338407980f496332c640c9420d894a295a0f8c20d03e20ce2284c209199903d64d9850901e904b6508812c973f21dc5cf4bc38ef21d7c5214bbf94da23b45304bbd8c8a2c6a2fdc6e70bf52eee519816c97732af43174b1197e22c425dbce8f03d12ed6332862110252ece596848b0bce0ce25d8c8c10d411f46460890a85ef0bdc3e8467b9cd6181433d4bad93ca195c1be4bab8f0a064a2e6c8ed0b992e5e16c8b96874b0bdc1d24ba98112064a25bcadb096d12f62f88af6850714dc08a85d1097906de0db828287870f0c2594189873206224bfc1d912fd03d607a8ce2926b19e4522418988c224d20a9c1530312113a167cedd059d033606682ce974b236473c4a5386aa0e0a49fc3130f4219c43e346838d661a0a23ecce308fa3382321c1490c8524d62f5893e856f17ac0f18a5285170a2c15b44d58d5a13522fdc9e50cae24d21dac5fb17660ed25d1cbb30b5102ce0598b368e27281c38940fd81fa2c7a5d0c209051d2e7e73c8b9d9d1e15ea5cdc38f172f112432245a78732169a496c2ff06190ed61c783b489572c7c27b892d09552e5646184d490072824401875f0ef219b22d3c5e70b4d211628c884496f739545af46019b1a36543008b7a96d723541c34b619d9a3b8231ac6370c692d7e2df8b170c09079e7b181e6965f122c2de839293fb1fec46b8af6908b1f2c58e88ed0b8d204e6c685a3049a1992179c1e505e51df63f7896686f717041c94375946e0dec1ba46cb8042025c03942f384ee0bca362c767153e262440b88128c631b94362452f8a5e3592255c77d09550f86594845d07c10e961d2884481a31b9c068863084b7096c59446c981ae03ec4fe42ad8d920ab211ac23505591a8e36486ca852708d436541b7836e0a4a145c1b7051507a60f486a2961b07a475c457b83d23ada130c2610af50896112857a850f376c14342199ae2086221bc399086d293e5278b28937326e4590478f820e2d82070cbdd01c1056e3c7815a919b2334594410983aa042239fc73f164d1e163c28b1a885710ac596471392d21c4a429c0d510a527e65b58b1c93ef076458643e38a7a29dc29b83e306f926b606b89ac85bf034416f459b802227e22a5c021003a166a24cc489028e14dc42d410b8932042a226c54b089919de33b8b268c8b2d7c594421f8c8a2caa098c131043d211e5978b2a8f9b1234423408381062c7a1c3c9710f990c261c389f6819b0334184412d961e296a08cc5f1025a0462285c2f10a152e4e04684f896cb0e645274b5983c6079445148cd87322332044c093011126c64f489b08bfb05140a1819284c717f4131450b828a2d62284c50b0a12065a3d1c265131107e60ec81f9047d0dce11b805f047d096e12d83730f4503a60748b1a962b2d9458a491182561a9209ac13502dd0dd61ba84c4921324445f68908972316f432885a88fcf16f43f34b8f8ca21a82341c9c50d052e3622c8600971716b40f3422984520862516ca2d04312e261328646970b179c1cc8b1b14f20b1c23080a31646078c0f286370c6a23425c1c88113112e0659682230a392d965c08dbe8cd711fc335405980b20fca439cb29070a112421f462d94e221cc2ad43d985820fb2169cce301e633820f3c1e705a606dc316829307b20a0a1d0c46d074112ee59584bb16ca12d207bc8670be21a1207acce101ea03da5c0c6211b411a7e34f82628217050c0854b7f88c224fa384c3e71ea910de0838b33086d1a7e4ee869e845f08bc3844b0b963e354c41085a291cf34fc58e8b1f1aa6208458545a58b4a239a5bece75162d171e5a28a5b14ee2a82277cb2b0b8e13bc25a4b7b849a36fa108c59f0b160842206ced31daa1016202840d166d184e59685e70c252dde111862e96af2ca431b80fe8f77376414345b99eba140c7af440f881e1eea226c609089a16e25a8c729072526e644089b913112336230843e8157179c0c982dd11990166552805901552d366b78218968b296c5fb8a56967f14cc52f4a3b94ee151c51d8a5e9633228c39a40a184a60282363cb2d140a1b1a550cb2b09161a821d0c3a11541042608488d288571704215452f8a5e359a58bce8b0b490dd61ba8a3696170a3c22c4ab583ba07840c94aa1813e0fa22e6c9e50b992a3e5bc823894a7048c3144a4f88c218dc21b4a3d900e26224b1c63712c5289622c8d96941714fc26249dd88b2185a3ddc9dd0f7508ee5a6823a93a7185c3324325963a151c192816a8e7f2b6c39f49c191822c2a4dec03902d926ee4338af2930b2c844b3c881131120564b08f9d102924ee01c816a84cf375413340898112021a056c3f3154a02b240acf551ece16b435840f781ee2cda3e8c2c3052d16e613685b88f5b2cac2de81150a8e19442594785817a027c06e45cd862617323c0c65f12191a96132888112062de405182388ac32a3c58f40cd9d6a3b1c3e880cd1db9042e0f1810a864f158419346a196ae2caa33dc6a10d4912de25b8b2a8a3b2cb45708a0a85032c3c531403f8a3614641408107007e2cb407f8b1a807f1f2c01f8b1d16420a0446b88be8443) (q (ReplayFast.packedGroup 6 0x2c9c5fa8a2914da07ec3c388ed152630b40ff844905de142c5cb860f0c1618443258545159e28fc1e58355167228e4158832103be306c48a841b0cc62eea0ffcf6f12ee25e45908bf9100e262413288ed185a28143c38a6d02ca2c7c0a3855f1636161c43c8885165225ac5938bf514520a8c558878d039a306c61481ff07f2118404f82c10bce0fd21e4c2b108c50a8e37387550cae0f220b2cf6f17f22c7c0a38b21100e25e44bb898904ca157c58d8587165225ac5938a290a26144453b850f0a7a14dc3228b2b13de28140b28b29163625ac59380bd08c2108a0b2c78711da30b40b2829b183607343c687a11ede0be449182a28f432ac437387a112621d52558c97912ee2f0c1ae43359642201c4bc897713122c6c1328f6f17f22c7c2af8b2912d62c9c5fa8a29066a051c2c38c2b18362ac4289850f053623b4616808d02c90cd6590880713122c6c1328b291ede2c744a68bdd038e2d4c046808f0e32309c19a852908c2304a616c1c7010606542f880570ea9059658f814703262aac0268165034d30ae0478b26956302347b78b1f0abe051c59088071312099458d858718362ca46158223140a066c5584c2b9ede2c7c2af81471642201c4c482651636161c60d8879110a2d4c5f58c29038e020c0ca85f100ae23ec3aa4c2994da3dbc5948719028e30a44f7844903f630ac22489ef1ede1c6430885210c960a6c5678aab0cce110a615c85b093612743258aab159e199c2214c299ede2ca438c81470c8a1844290864b05362b545678193155600e433384430f0e2a4c3cd4c2796523dbc288846118250cd658e8869184e1d8c19a4c27963e3dbc595854b09122a6c0cb8047034e29d43318bda95632cac558848906020a6a612cb2b09121e641a7461b8c16186a51ccb271ede152c50283e914720f3a5fccb21100e2e0a109c08f04251e3618988ed0f021e3215dc08f041d0a6e14d82ba97e72f0448745a98ec604ac2d481b303451e8632b88f501aa3dbc06889350dce291458f87a109322cac5028a6d0792298a3d0cb1d10d229d40a8884b07921e825edc1af17e5291647a8a4497af0a8425a4b71965211945eb49ab834a00c40ce49978c4e2f6c14447b98f7222f65b8819e8e8b041c21f41ff965a2c840fd8a05100e2be45a7864b12ee25e44cb89ab159e26243c38879110a2a4c59c844306aa195c32f81ff0cfa0d7445e8745178606625a7cbf9165928b65028b4e905b20b45164573963a21a42b94bf9942a2fe44504b97972e2ca2611c729057e29fa1f4c5450b82192a16ec01700220b742f583e8951b29b452c44df951a137a610c61116512fb65f6819685330a6415d40779656065c153807688b311641334bcf844629d43b5437f848e2f3a1bbc037005a037a1bac24704920dd41bb837f032d0d961b28a36983f05441894c1d963e051c2af887f0b0e306e58f8723032e047c0d14c19825209dc121411d835604740d24c178ff6065438b87670d292fbe43d88890b911376595811509b90fbe5f78b2c80bb01ac02e83ee81630f3c05880ba905b16d458f8d531ab620b23f5cd95116236bc3f547d980da01941e641b98fb206e458f4c1584de076c3424c13820e0d5a608c5f507e9303e12988e0981b2c6c0c98637009e23a22b2c197098a1592605c45d18130b2455249c193822caa603cb1b01320fc403580de962b26cc169819695132a245ee4459960a16d46ad8b4d1b2e0ba458a845892bb0b1c24e895c980b0b1c47046b18b5a1ac2327c637172516a63318a850f5515e658f81a512f61c8a269cb2d0b7a122c2d4415f89a6193c0af85788d3b28a4594869d0c8a0c0431b4a039292280a131cda104c5085e2918216980711a422d8a329557064c38c8aaa9803279423d4beb9656122426d87d680fb09e403e4bd59caa19ea419c6b317d518960ed8624839335946b381c9163a18cc58f883317a908fe0c98523024e08fa4ffc8670ba2023c03fc26f10d227fa03ac07f00ea08e25ffc11d0c512ff658e826f022a05aa5fdc80d02792fce0e0853083f721bc56a81fa93a72c6c26d8799008e09d4077824e8f4b2ca417d87a48d3b2ca42308b248c0336346d0824d13a5116658285b51ab62d3414784590c0236342d1824d0d392fc63a9853d0a592fbe2f4833897db136c15f84e897d7279433187068227044c27984b497c32cb456d8be097cf088c45f4be38cc614c20c0c9e50cc62f8c45a818097c721a42f881570cb106060c0890a97c31c5c31f4b89963601545c4824e888723b422147b984ca1ee25aacb2905fe2d52541c36d0c7d0bde1cb82f693632a0c4d842d7956a0b5a4f1c27f04d10d6e15f835b06b10dae262836b146d06a639181a890d721ac4f1443195c210c24ecc9e513b104160e684da80fb064c291810480b301f402c4bdf93ca198c1be4bdd90d22f621a4cb2b150a1d8c5068348942b2cb44038a1497b317c43424bd58372065a4f1c9e317a92f5e31b843e942f2cb43fd8a1697ab2b5c32642d597120372025c19705aa012c1ac4bd184ee0cc241acf4d075620d2257c4af09d125660a789588f7304ac3dc819c979f04741214bcd898a090a3a6c1dd0e9920b641688931699272e5aa8b2888ab272c7ae4231846211525e5c1d90bd60ce25e4c5e9025208da462c5e9118920b62d08b4d105a08625e3c14d03ba) (ReplayFast.packedGroup 6 0x2cac29b81ab09122bfc0d685f50912157c59384e700c2016c1d980d30c1e126420e826880b7019402d823880c301b4030823881a7112c222879881970aa425d40c39ede2c7c0a387fb0252157c0d282651311001e4bc897717ea2c7c094803d11da2ca44b58b271ede030c4f78007028e032c5028a6d0f0e1f2c151836d01b225ac5938bf512ee2ca402f803d12f2030c00380cb140a27bc53688ed0f0e0a8c1b68a93153207ec7b78b1f028e111422581291452034c5e988630e5e0cc408e81f5159e28cc32588e50c1e126c4bf411d80ae0d5459c844313e21bf449e89950cf9034e58f814704ba0cc458d81b10c8609f40268685146628dc08385df172608e411f8719012e127406940d98f460692069c29b0e45032e222844b163e04a47b78b2b0a6e045406581ad184a09f458d40cb9ede2cac08a85370ba22c7c0a3855f0912080c0d287d709da09c2003cb27088a27bc4768b1f1ede2c7419d8a7510d2198c08b818511321984298837d06d20664158815111ae1b9c58d836d068609f41f48b2b04be12244678857056a001c0de87e881872c7c094803d145225ac7b780c30abe034c06c8f6f163e030c2af812904ba032c58d40d981b23dbc2448b270ba22c7c58e8a7511da2c9c19d88690cc6212c08b853117b606e446581cd07922b0a06cc25d01b1034e7b78b1f0186157c0948b2b04ba2c6c065ca291ede032c02b80d3033903660d28529115e2ef2069c529115e1912065cb1d067629143b1835c8187017c6d08d8d06f20934361897717ea2c7c094803d0c0a39ac6a98e551dd225ac7558b2714523dbc0a3882104c236646d68dc30d461b4c21080cb1b962c143dd882d10ee260c73c82671d1e397c2bd825d01a62c7c12e8f6f028e28a414180c3148a015c58d819d0a36146432240c382c23dbc29b896b164e17445b1826d028e2ca4514835d038e2fec0838b1b164a2e4c5558c03054215f406183d081a72cac50287870f9604744d581a5146a3d340b1805711ce2914300835d06da2fec1f4810701b22c6c5928f9b01a607645e440cb9ede25ac59380cb0ba2045410381150a6e2c7c0a381290abe05d412381be81973dbc4b58b271452032c7cd8c210b82076424d883881972c7c5958977007a28143c387cb00be04a47b7814712d628a45fa80cb034a06cc0ce8057135604747a68a6d1d5639ac3028e551b4236341bc824d0d86354c41082611b3236b46e186a30da610847748b27148a2c141ae836d105a0fa44c1828710ee39e4747857b1b96099c72f80d90c02239c3b188690cc61eaa141cf6f163e051c0d2851b0a32126212ec2771635091e123814082eb2c7c0d7891702e9081e12482ba837f12240cb84db05520a0a06ccf391d562c9c33d8b5f1d663b3435486dd1dc6160c4fd896106523d5476983cf0de63b7404789cd0b7206fa065c277163500f601e8b1a810b3b5440f8206807b2ca47b782ef145225ac59384490c8a2c84290803d164e3dbc59588dd022e045419d403d96523dbc1778a2912d62c9c22486450a4200f459481d5010a25ac5148b29164e112414e873707b60f42042c63708c2262a01ec97912ee2ca47b782ef145225ac59384490c8a2c8429485110a42182c307805f007a3dbc59085290a221484305860f05de2c9c224810701960dd419a81c708ce18dc58e829d0e6e25bc01d83d1010a1312065cf6f0a523dbc06583e4807b262c5c980d906ea0cd47b782ef164e11240e3825d10d229bc3b18333007a106c32c43339ede0bbc224896f07ca2aac58f425d848e09245938b1d08360ccc0b682a512b6097206cc0d904b9106e59380390076064c262829d0e6e02141e84335832a097402b8a4484bb3dbc1f28bd1163d032e58f827717a2032c16d40d981b2034c16d420f9642259c4c48265120107fe51e8b2083df2c740b2c7611135017e4b58b2717ea28a44bb8f6f1642201c58d805f163a25345ee810711ae0594590880700be2c744a68b1b020e2ca47b782ef08c2262a0b2c33b0cc6045c3b18b2b07d212240b282b10966144c613416594ea2c6c0b289ef06f905965948f6f08c22c9202fc96b12f22fe419a816503fe106c2318f6f164e23b402f8a4d0446195c48582b1156d017e590880712f225dc4c48bf9163e25ac7b781ff028e157c13285951636161c0b28bf511da30b4514833508c62c9c7b78b2b09122c844038a7d15fe23b40a38989163621e4442826516522adc08a82b1054218dc3d0844b088a07bc58d806904ba017c612846901c507be4ff820f083e2c6c474804d0326024c04381e101c607bc32589c910222b4c56c870706aa198c42c420f9656045458d855f041e09ac612860f08d217bc13447a196562294594468993261a2220fc41d083e12623c6cb1b08ca015447444639ede2cac5948b21100e262458f81470abe09942ca8b1b0b0e27bc452441b96562c9c1558ab683ff3dbc5948b2117f2201c4bc897713122c7c0a381650abe09942ca8b1b0b0e0cd44b58b2717ea28a450281ff13de106c4f78a051ede2c844038989163e051c132855f1636161c43c888511e20c041818787185a2a4c31b81930f362b3c325846301262ad404344639472306a20dc6450c22192c1948a3e83ff28140b28f6f17f22c7c0a38b21100e25e44bb898904ca157c58d8587066a21e44428b2912d6))) (q (q (ReplayFast.packedGroup 6 0xaa4278888685cf14f4173888a8d9f179c1c4887e8d7f2cb44b88be080870c0c02140939636027c518408b95ba0d3a043c08b0126021a35ac4ad01951a261778bf08d07041c594842308c22c6a33dc6e70dca1c5a337c45b088a2c921a0c489068119a659685bb09160fba330c5e909161fca1a5ca8f046d0d1e1a5834701b9194e4e683ff1db9193647c87128a872cb45d185428c972cac24580ca8c630b2423683f481972cac0cb84db019518b602e81968c0322ec48a45ef8022003c02b8b351081177e4f28ae9150221bc32645d385622ec22e5c2230fa502862fa80a089271d4424945c584de1a622dbcb2d0936184430945a7965614dc256459597e6244a2c7c10716662c922c6cb330e89011602281928b0b0b2437f457d828e216a109c5d1042515e635f86d51639141e164825e89eb2ca41298a4e89cb23bc3aa427b8b7a09ec596426184c2359411288db1a7e34f45ba8d6688a72c9c4f38452897b1fdc367415f8d6a057a258c8ed179d12ae1298b1888b3076443040c381862c6a14ac29508b112765c18b2088e726bc59044678cc22c720c0c1811639118e5ee8b2088af2e445964435897a2c8220fc92b095510765b28b2881a3035c068441b97a22c7a03fc86700fd0fe64348bfc83f727b40fd411382262caa1f4cbcb16590f6e2518bc6876b0ed459643d18d062c9a1e7c5a716590f265cd8b28878b27f459043b78efa2c821bdc37b16590e9629e8a3a872b128c0f188d2869f2cb43258bf50c7d0d0e4cb8b20866b2b2c5964333951621aa198c9af16410cbe43a89b085772b6431642b5965e2cb2152c4a107490a1e4b68630810b02147694283803a00640e442718046007c0e4425f8bea0faa12ecb27054a0fe41e8423f8a8a2b842838b27175e12c20fac70d04de115a0f7c0a511a1070e3e585f5065d06fe58d827702e906f6505824283670b2c46a88e0835b1794320418590be2c820bacb1b014628c20b2cb2b022a151c2e941638e4a2c720b0ca83165901ee0d289ab00f5017e59382ab08dd00164bb8979000a017c5908b1d14ea198c4348531023a2c844c48bdd0f6203545f3411d963a2c84434866314ea20341b685f1148a0e5434c4105953a22fa073c7770ebe1a5206ccb210ff62bda030cb2b0ba20182058cb210ff612f2030cb2b0542137202fc05f01aa00144bb896b14522fd459481c714222c6c05887ff13122c844bb896b14522fd4594800500be03540e38a11163602c4030810710510186002805f1ede25dc4bc8a11153a1e1c595848911da298c53b80d5179e25ac5148bf51652071c58d80b100c209940ad87ff164e036417d852b0e321f1c04e80570f6a10d406e866d08e6045c49f834f0cde041206cc00510f600d402f896b164e3dbc54e8a1112ee25e44768a6314ee1e1c5958489095a2fd45148b2901aa071c58d80b10ffe29f45438bcf00c209940ad827d01b2027408e8265165208ac073846508b61f1c02b87b5086a19b40778037022e30940b4860b0192191208ecaff039a022c04381e50c962b4c2f2879b13e224fc23289d111d2272402b867d132a250206cc00500be25ac5938f6f153a28444bb897911da298c53b8787165612242568bf514522ca406a81c7163602c43ff8a7d04ca036408b86950f6a1f1c42180c30ea6064c0218afe81b3001402f8f6f12ee25e45088a9d0f0e2cac244896b164e2fd45148b2901aa071c58d80b10ffe29f44768a6314ee056c1a784b309ea0ac415087530326010c26d81cd0186206449f819917d21a22061c465181902c67b7827d11da2a745938b2107ca0db453183e9165629dc08a8ab70a960a8431b8b930e321d4c0c9804317d6131404b8207011e09ac1368c25082602c2032cf631f3616da030c05f000a2ca44b58b2717ea01844448b2080c31ffc5088f6f00c225144a385e510f62c82030c3e50c962cac61084910bd625fa02fc00512ee25e40ca8679148a2c8202dc4e916de139201ac889001100167b78b1f006a051c0028b1b00aa2f4201ecb1d14ea198c1e24035963e3dbc00280350a522c6c02a8bd0806b2c7453a897912ee2c844348b291ede001417d8a290f1e1a142338abb06da2c3c5318a451265001e58e8a7502c900165908bf500be2c7c094803d11da25ac4bc8a2912ee3dbc00387fb00b62c7453a886504ba157c01a803d12ee25ac5148bf512f2017c003805b163a219453a88ed163e2c9c7b7876900c200140e68065163a198a032c8df0cb22f6c59581170912136c1a78b1b0a261444322400592ee25e4003896b14522fd402f803d00b62ca458f825d0ff6030c5e08b1d10ca29d43b48065033200141898b2711da01847b788df0a62243c5ed8b2b038606f40dc82b1032e2c6c561827d012e29f42e585c514a22cdc3e380eb08b6015c06f40c3807a2c744328a750ed20c4c4768663121900d60d28529115e00d408383b711320182032cb1d0f3e194c3f2853080c32c7443289ef03de198c2f88c1f1219016e3fd8b1f025223b45948f6f028e030c2af805b0ff609944c4405b80b63dbc58f81470662015c2af8129164e01842a28a050b0a192c2c6858f06e615e2030cb2b14fa2914111405b80ca28145368add0c962394610849b107217cc3b8857900c2016c24c81cd079e0f344f782b10d6a1d94334406596522c9c58f81af1ede) (ReplayFast.packedGroup 6 0x9840054225844a3662417c2251b35185e112800a8af315e430b47778af2365a2d0cb050b4116d658285b4841308242d0472b91362c7a339c63710c117be00a877689cf0054395435f86be2cb203ac07509cd140e3398b1c89270bc42f740138026124a11fc23f165511c62818b2084d311c413447d58faa2c9a40cc2fb105d1ffe40c8b2c821b0754086473787121cda35fc0f90d7d1166245845881a3035406845178a2e2c8234dc96d0d3504e605e81388d132acc59646498c922c7a14fc011053d039e50680e6808702fc02145c5820e1712284c8ef1269140e3738928863308a46a982610a061a2447342359aa6098411483191b9608d43dd85090a051abe4bc86ae8e6b1b0439a47d191da1d0239ac7ff04691b0e2528a0508311af66d0824d0d851a7610485b48d13082466645a38a6617b2281cd9b1b2e06d2254ca050bd9129e24d857c884b04a410243198016366c36042bf89120afa181c5450b7a0cd2091c6430e1902ae1bb8ae502d100fe594850313ee2cac01f8b1f157a2a743c3403f8bea07642818c211636168c59086bd12e628a405581c70952048c45585b3007e279444686570fa102ae5948b1b0a06308434e873512d6168c5608a2901562c6c2308303084a1c64283809f0c322ffc24e8648815709545ab80bf094e029c05585031636168c56081470abe1dfc4c2820e807f12a400b801318422ca423082ef0d12304c2208473007e24e413783188a072c8455e88a5157a17d42818aa911d9140e55e85750a0629b2452cb1f155223b2055cb1b08c2141c04c80bd0155140e595848b0e6a25ac5948b1b08c2168c5148bb90f9620c445282c71136140c2838c070c6e015c0e38a45115522963f48b1a91372c6c2308587008e050c0a28baa8e6b2b0413289888e571ca439a46bd8d7a2b044b884628d7b2af4594834913ee1c822d1c5a3163a2af461087208b472c745608a290b461cac4a645a39636168c58e8abd15822ca444d82550d7a0d243ab85bd095d226e083894c8b472c74560897108c5098e2d182629133071c455451790ca145a09cc3911725046e08d81388f732c7c132812b0f71221e44081fe8bc714dc3a9852c84c72ed4131427f887e16741a9426984fe178c3068268887b2ca4304844b087918564d982d30c2a16022a8c99d0aa2275221bc437165121565eb8b2a84bb2c9c1c2825c8d771aec42a41c1963e07043df47e5963e15b409487e504ee015445e47bf963e09dc3df47d595da1f5243fcb2d12d62be419a4699820e1a62257c39906210a5e25782968263197c098870690eb198c0a841538f16054a435cb2d073218442d847a392ba1e8a430c253175100ce0198051084d141e58d809900ba2752035cb1b014611b44e8806b0a0d217e01b891890bb2cb42de848b03b20fba42dc5c11842126c2d947e5963e01542b687e4863702fc58d431986320c6c0b14859858a29fa40ecb2d12f22d3a2acc1db04ca20742ac47ad965a16f45d9429f9656005414f464f9656078455a829f853e1eb230dcb07164111be4f28a02882f2c9c046846e86030c0432787188823105c2088a328b9f173c136844b0c35215e17786110a59212e00a801312c519260a38023003e006c2af8c1a86130c0418444e3824213cc271435f95f20d7c324473d96561d9c39e48439636118407142b387120aca05bcb1b143e025c05b48418f96157c5a2483f965a25ac50b483d93ca1e7a41cc50b0325067645e819c905f23c4546436786ce0d923e8c5bd0b822cac53687d1164d20b6593856f0cfe0ac425b481995e2247240bca050ae9204658f8d510c661f4a3ffc7eb0f751d362fb85930c911c2e331886913b2300458746d190c621bc59c44e9815a13a2366c70b16550ae615c8732857f0afc278805a87db128c3a642dd8d9a1b443038e788587179c56f42b988da028c16182dc814f0ae455780a707d90a3e582828e8fe718243068b368fbb20bc3ee87808fd30e6453c478186261e0441e47e5963e04a447e42679522099a389ca031292197c38947d39ab62d323dac4a509362962073c0d501b603ec40680e6834b26ac41f81a48ee70084011801d165616ec325423b8ee608ea11cc265110208e23d5c9b5136e24da3d1c64303251e8657184c48f3f198c50d441394ea2f8a05dc0eb082602ea2adce6b0c0a2df2229c87910b90f7e437855a8567179c4be423187be2cb2057c0af056608c4229477d870a0e641ce86c7164d1dde14e84aa85c30b84596423782522f2411b85f70c911dc64968b2c8ed32c3c52c408b81162cb219bc9e5066d1d9658e8a850ede226a3afcb1b008e2cf23aac467033119ce58f81af0ce600b40d347378b760c4217bc2a105ed1cbe32b8a188e4b11ec111410d821a234a173c49b05cd1c7e0ca888d1269083e1078c1a88f311e4590471397ca2432091c1231645139e09084e68a13142447344dd96560a7c26e470d8bea234220dcb1f029e013420d454f8a9e13b402d4503832e120c1608b2b09d22b6c502850313811bfe13282568623179c18841c3953a2c7c16381c287bf179c1ef46fd871e1c7a23bcb210ff621944b8864704ca2c6c3b78add10561adc23182ed141a288c551812b102e028c11c40b780d208e2059c0b70165022e502808a810b11dc00180848dbb2ca423088728dab2f6459042a99656)) (q (ReplayFast.packedGroup 6 0x10459344258dce1b94299404188920102208c8ed1691005600b801511462e5a203c2b1055616521fac9e1128a24321f1cb2712d60fd21e9ca7514b50f3e0838684879729b42998a58872b2f145f643778bda2a5c23c8a070be10d4e2f0846913c50ce615a8b2a85ef397c03f4041964e0aac2dd804115861042170c05710ce00b215fc5f50849074658d84db01e2274a0d7c1290ada06720d5cb1d0ede0cea0b9cc130d0900b658d80a3005a1a120b4c8d70e41056624b82f68293179c24585b080ff226c03f40ff9b9615ea041c083061218da06fcb290c2203fa055ca9314d2296a037c1ab035e17745624041964e0aac2dd83d2806f2c9c15585bb079500b658d8107088e0b52015cb511659009e00c86ca803b00740168037004e00ac59688ed080e17ac4548b1f153a07640b98b45067216f4595402b803a009c01b802d164223b458d80a3080e037c58f82650a12262440780f8804f2ca4213801d004e2c6c05e802b0082007401b802d00de02ac58d8427163a00745908509017a041c3a9800106da0a2413280a306ed02ae15f83e5165501be2038b1e80832cb430884d9071e17045b3403191d60d4a015cb1d003a2c6c2138b21017a199c0838b2713ca0f8c4648753028e000458f850900560db4144826501460dda015cb1d1192051c596861111da00aa00ec019163a00740b48723163e109c58d8a9d11da00c4020806f153a144453b8a5a80df23242948a571642283c5088107014602ac1328289101e1c7a020c03111da006458e801d02d21c8c58f8a9d008200c400c8b1d003a05a43918b1f153a23b42948b4516562cb40b981d90bd622a42de8338808323242888a7714b500c6590806f02d223b40ac80410062109c1708b1d1192006400e81690e462c7c54e88ed0082074401884271636052433c869704ca028c06f42e1820e2c6c14482650146037a0a4c80f06da03e400081490c6e2ca2037c16911da2c7400c801d0e462ca45968b1f153a05cc0ec82e08057232458f8a9d02e600ac1ca806f079d0e5659681d90ee1056600c8b1d003a1c8c58f8a9d02e6109c58d815914ee143c15f8b2b14c628145968395165202fc0ec87708a1f2a7452d4173894a05cc464850f14ee29620b9c4a50a4a295a0b4cb1b163a05cc0b48b730d3a2cac4708b4511d9109e58d8b1d0c4a109c0b981690d3a2dcc59588e1168a23b234ecb1d0d3a2c740b1853714ee23b44708a5a8d3b2c7c29b8a9d0679109e0188041084d0cf653b833c8c4b00b401b84268c0f14d453b8a588b8b29dc29b8a588137354458f809b057a17122c2c553007e2b322bfcda1049a1a7a042c0851e8115ee1268ae68ad3363446c443195362bfa1fac431164d08f6132888104790ca6194838507e9153e58e883d0ea914f62a285428a1b2cb455a83b489c715a458d43b3876627bc4f9449593be19fa22fc87508bd027e04f857e872f15e44ee89b30a5d0d6e2af8aa686af15b402a846506b50d4e45b871484831434120434393ca1cfa15fcb1d0a6e232214bcb1d028e14f424a42579eba29047af422b8a7a215a113c5e7181107a65db806d03d10396072880f101a2c7c46b85d681cb201c0ed877f1635032610c88111a7d03164398b2881670b242fa846d15d5026e6a8869c80ff2e742bd806d8c0e39d2033cb1b014608aa031cb1b009e095a02dcb2712e61352028c05105f62ca2028c05108ba2ca2028c2c90912016c03184db0aba019c58d82c90aba122402885850bea2ca459684890c6e21ac1cc829680cf2c6c019804906b1014659082c90912016c03184db0bea109458f855d0b0a2c6c23680490146014417d8b2880a30d64028803301be0994594863700022624284836c80c7026c2fa8489059215742c28b2908ba01b4031806707ea094c072406d96520bec2ae84890b0a0b242fa8b1b0c4a2ca458d827d08ba0bec04d80190aba12242c282bf0592153c0368b29163609f459085f508ba0bec00c855d05921224380805b0b0a1dec15f8253072e0e6c05f804f018603a41ac84270dfe089c059860b13120d4c3fd80c9167501b6608806d018a2c8424485f509c6041c31b8343052e01fc2ac8684818b03a41ab843f018a100a312cb2d10d60e64308829716ad039658d80bf01c9171651287db0eed0d0e14485c506861892470c7cb153a2c7c13b8129113b011c0ce40f984461d0206dc0db01f2203c23147a18492136c3d043f990d22c7429b83f88d8f24ac49189128b43028c3bf8b79113908161c28b2707320e7409482050bea1b1c38d81db0c51081659581290bea081210cc5a1169a086452e828e91bf121403b419d833a2c7a208c4110e451c0e3f7870291b32e341268ae6810b27340428edc90e711741728872880f2c6c13b88f688031f2c2b38a5e80b7157402d43d98e460f643918401080e28ca215cb2715da1a02060cb1f0182068a1d0c5e705920e821b5cb2d0bce10aa1b2c36506de13121b2c36506d5234e41788b091a317a40ec885a919f12e45c384b4917b36841268da9171d11ae2358b26841308245a6821914ba2e8234ec69d1ab608644088d3f17411cd659388c115da2c4433b437986f21cd2142c69d050915ee748857a915f3a4458641e99d2207a2452ce8f16190b7646c82dc9137236473d487790ee0b72430c8771cf509861308d9a8017) (ReplayFast.packedGroup 6 0x1812282c921122902167a68f671ed23d747af88251ea2141404246358b0618d2358c58313f63cec5958f4d07561ac236dcb2b0a8e237a367c2650c8d06b61a881ac8d9b129424588a08d830ffc35fc6d916c217be14885ee8bbf14942ef46bd8bb206da35dc8930fa50a162d08ec70b0616e435d42098412224c14246bb8dd227ec40a46b18b862052343cf67036e16b427e4635825e17ba30bce6b0da618122bec5a11d8e160c2be85ef8dd227ec2928b310bbf06dc7b385d88517160c4fd86e9166214947b3828b0bb316b404a42af9dba0aba1f3c3e70dd5173e1f38f568b87258437545b99d9a3b8a2d0cecb0db515f67658ee28a77185c36045259f36170a04acf9b0129140e7ce85c289fb3e7404a44e78f422caa234c46916410b5e16b8b2c802f005c2f7420f8ff2083a1b3c0110c690d4e306835282930524596433d8a6e0cf20d7c1af163d0d0e1a18b2686cb0d9c1b240db81b62c821abc2e506ad0e7e1cf84e68027003c009423f95ba08fa174c44b05d113a637389648993233c59544bf910e2c8223bc53b0b9d0436247810c88ab035c35f40d191f60342225c2190eed104e2098b1c888b235c3fe401585e200521cac3c50e810e2e2b6839486b714dc38c857c86832c6c23089d486573d047b3883517150c9e06d877a850b0a145a642f389422162041ce5501050b7e5bd8eb285532cb457c883e84af115412b894309f906a602a82770352096609482f28353308c12c81290bd215b40a181e3035109663948859032500264428008841f1b9416f402b965a04e42e0802a83471f1c49e82cb0d7506464d982d30c95063e154819681db2c6c04c80ed01c505f624485f5058213c41ad400b80161af20b3ce551cd618145cf4155832e0b0427440839cbe156a037c88506a900b60168b270d6e12fc0378b2b010611dc1a1402d963602dc0378b2b005a1d92060c9ef08921e0c475402d81061c0c25f87fb08e22c6c594838508c22bec0378b2b15ba00b428b86e50e2e2a8c13b8c1c816f09dc2d0408380de2ca458d8461097e030459484bf163601bc041802d070a163c22580b68183030437386e50ff62cac56e8b270e2e161435b88670cee279446085df0faa11ac51489d703221cf43b386cd031e09641768a7b02aa059c4978199148e197c3a48a490e0e0e2c0be83611091030625f87fb10ce1a1205bcb2b005a2c740a383e5016d020e25f87fb10ce1a12037c06f005a2ca458d84bf0ff611c4041810701820bbc36e80df164e09dc37287fb11ae2e0419585a0818301bc33180830dca12fc3fd847110ce29d45f382bb11da2a64060802d16522c6c0418277020e157c24488311571030659386b715c227943c888b3064e1d8412c408380de145c25f402f9636011c041802e816f0e14230855f025209f405180c107e101be25f8b29005a2c6c230855f0ff6219c05b802d0abe2c7425f8b29028e2c6c23088870992041c46b806f005a1fec0a38489163611842af8ae115461b8c2418507041d01be59383850b1e112c222806f0252068a05bc5f502521a1c3428107037e02dc1a044c9897e1fec4338684897f2ca42db802c897b099425e43399d7e0ce2016c02d1636140c5944377940e12fa19cc70500da3b2a11acebf0db61b5c76583ff1d520bda036c8a500da22ba0e8c56d163611b40e885d8845f338c3a58ce0837b2794292822e805b00b459681bd165204a45c28377067106f60de8b2707fe3aac0948f4d005a2cb459483990ede3ce469f88db163a20846e585eb1f3a3dbc75f8b1b199a2e1405184610fd20624367820919761fbc4c28afb0e5a1f0c4178d53046a0a3c51281b50f760b7434e84211d961b5c77082911dd227ec4b08f550de61ac47b38f5d0b7213243df41bd90ce2ca40168b2d0d6e04a41cc85eb16361c4413b80a308c207640de475f953a2d1231acb1b0146118431a4711963611840518277037e1d7c08387108f8734fc6a98277163a20846e581d9052a0dfc58a476f805a0ad4594409f817a027a286cb2b0b7a1c5403b410383a2040a1bbc7ef06ed005600a850c8eab2cb41cc8577156a1eb20bdce6b0c0a05ea34ece6b174a1a72343c27716350e761cc839d0e35140e2fa82c9040a238a0fcc1f90a0513663a887ce805b136458d8687165211840518385180a1fec432802d0bea011c0948277009a1d52343c687165623b45a447558a4606f2343c4d9163a2ca458d85f510ce1fec0168047048e1c0226cc4d90ede1c8226cc4d91656104226ccb1b04ee2ca42d08867163611840518277163a2c9c57085f50ff61d542c286e3104e14fc343824702ea13623bdca450b9501163e480448bb3122c2ec476f8ff628445078462805f2c6c023802f02051d5646b886708e51cfe3e5873e8dc70e641ce86e28b4b398473a85a4831b063439fc831032d1c5659585bd15351c061c284611589070e24681c2865722ac2a987610656206c41546cb8aee20e234fc26508151a765ce86048cf31c5c43f408b965a1fec04546259caa2dec2df88ae8bc319945ea45dd8ece19b2115c55f093608aa2ddc48b0df908ae0a3822a8b63015c3e587c3033906a61b981a88a4b11bc45a85f085ff142c17f450f85fe116226cc507032d125e570896b132111a63fb8646888f289445e42e185c21fbc0ed877f1635109e09c807c8083))))) (q (q (q (ReplayFast.packedGroup 6 0x235c03881150a8e04f43618b211656045458f8b2908c600a2039cb1f004a1f42014c54704ca118405185f50aee1a9400e80730242049c29181970c6e00e4474802902d501c659088d708f22c72013c0a3039e1272012cb2b0b6a363411280c90fd614ec6ca88bd055a185c6d08da9049a2c8458f8a9d04722ca47358d511b962b9c5d286eb004e2c8458f80251312203c4068071141e1c7a013c0830a12279437981d7163a34fc08a833d051e122405d8ea91d6606ec4c48265004e01945088a4d11ae088c455813d038a1ab431e882d027e17340e980a5163a11842fa89a9003a11fc0918197017e052c07681f4804f190c59584891842076442386a10bd2116438a850f0152009c5808043032d06ee59480bb0c862cac08a850903b620340ea836d11560e1c45a8461014617d416581bb07d6103c35c85450a9a2faa032cb2901763aa4132888910f633340808bd50d5216e44768a9d14c629c4543864316560eac2848f3b165217d42aa86d9059e0a44032855303b620340ea836d004e22ac1c3830303762faa032c55500ca1a9c75f8aef136e26d452940659e762cac1578f410b9e20dc03286f71dd20b320ebc0db096101c65908b1f004a2624406880f153a08e45948665163a076c59581150a6a1224321841900e2075458f84f7153a298c5948509120e1c7c0dd8b4083ab20344078b6b0e3d06ee23082cb0366303c315804280e317d448f8b2b0aee190c24480a30a6a139c0cb823b0ce6052c24940258cca2c845958b1d022a2ca4132802511ae03a2012c2391642009458f8665163a2cac08a8071165103a658e8643165614d405185770c6e05d403b81d70a4630543a9893a80e325ac1328b2b00e2076c07485770c8618da074c0a302ea01da038cb2b0146118413281bb16da1a9426e827d0912190c09087d70c6e05d407180e9118d009658f8b2104ca2cac3328b1d022a14d45948461014601c425288d70bea15dc32184190d4a18dc090817509c6038c0cb80770ab2017429186850c5600941fc40718cca2c7459480a308c201c405f80bd024501c611c8b210cca01c40ed8b29014609940ba8077965614d424484e705b501c65948b2b13ee028c2308b1f04ca2c7408a85350aa617dc35282a71452075405184610a7e2c74595853505de041c03b8c1302ea038c29487a900ba07b403841d5827a00743d481d703aa121405f870c890b14fc07185ff00ba14a403842a796522cac4fb85530bee028c2308b1d022a14d45b6863f09ba01dc09e801d090a02fc05e852304f201cc15384b6890b04f45958b6d01c622445f540779656028c2308535020e05d4071827d0912121403b87d701d303a444880eb84da03ac3cc466596422c7c06d8665163e2a7445f466594aa235c5b44601963e036c4348a9d165218ec2a981070dce17dc271834b00ae04ac34887970f2a298c47c86948bc727ec35481e68bbf0c4c30081988427092410945db85a6098a2c0cb2b0912174414782bd1a7a26cc169853708610d7e111835e8af323045428bde8a9729d45ef423984722c7c2a5875f11d900565948b2d002a0f222a5c54b0b6e2ca224ec63702e90e5e403849c820309346d08d8d197615fc33287c50af20e5c08085808a9708e458f83e48997190c180c5f516520e1423080a30602108c3228637058e25d41d68a2087cf0f9c2ef447794de297a216cf4d0dd908e62168b2d0472076c59383890f5a2caa072c80d101e03942eb8853044510b611c8b21101e203458f8509111a03e4594842d164e2c6c05dc27d017510b658f8b210a1208e440784b116390fa679d8b2b1e9a0eac3b0423984720fa40838b271656174458f8b210c7609bc4348b1d022a10b41f482391642041c31d886908ee2c72216c7d1153a129419e84b91652081c26d842d003908e659584cb163a04541f48107164e174458f82390fa22a74252813d067a12e45948b1b040e136c5ae801c84732c8459484cb163a2c9c11c8b1e89970fa4590810710d218ea248c4610bb5105e1c7845887232c9c1c8841687d32c9c59585d10e96132c596849107120fa2265cb1f0ece1d2c593854b1636132c594454b964e2c8411c8b288997183c05d4477964e2ca43078b1b017711dc59585370a96190c03081150ba204e43a9819300862fac2628097011e081c13580bb184908e658d8b2b0ba212243eb85370a96190c03081390ea6064c38c80430bc62fac26284c70996262404b82388ecf2c7c58e8b210a12036c25847618d822c9a3a5c8ed163e2a745938b2b0ba22c843a583d313121d0452d820d163a099446b8a77165204f408a820702ea10c23a5cb2d07122172064c5b5019118d67558b270c2e18d2320cb2d15f21902130c2611161136626c81928c6b1a7421086348c8325ac32045d99ea206dc7b485d880cb170c032474994ea296231acebf07fe18d2383ce6b1caa2c4c04187068e7b001c1ae472d963a21c42094711839a232a383ce5f046a0ce414546358dae18d22f7ce551d7e020c72f86f303d20ce42d085ee8d7b149435e421f9106087a279c11f09e613aa382cec7059e079e5988f670b5a1b644e785831e820f9c7a881e68e0726fc3ce46b196560eac79d8f4d050a3afc30f86d916c21ac235dc6bb043113f67a884fd1ed216b22f9c1290bd217cc4bd8b468de7229430246eb976e) (q (ReplayFast.packedGroup 6 0x2ca421980291312203c4068b0f00e100a658d8afd0736028c132802880c70144595401d96422c7c087801d11ae1f4200ecb1f164204040ea80011642043c5948b1b08ca2cac58f8063022a04044b589e5131211e431d813d10de1f442848a9d11da00741118a5b067a1ab45338bef105a17441038430821f2cac0288000820316d46c6822501921fac6e587bb049a365458f813f097e36846d48ae71d562c9c03180e51caa0bdc72f837905ba10846a88ccd029234fc147810116f63acc0878b2b1ede3d341d58f3b02962afc3e8414b9dd21b02087ceab1b9609346c680c91b2a2c7c09f84bf1b4236a45738b2700c6039472a8e5f1aa22ca40a48d3f051e33340808b7b1d6616d411287eb0f760bdc1bc82dd08423dbc7a68b2b07563cec000814b04de043c77486c0821f2c6c2328b2b022a07643b9810f0039052e590863b11ae1f420a4cb1f067d018e5908063163904fe5958051000104ee137886902e102a60548b2a826f11241c84025804a2cac0288000826b2cac08a813d04f6137410b411d945225ac57e4025965604d458f84bf004901c628480f880d70c7419184b2804b36346d0824d019236546d480251b962b9a031c0db10d229d42098475023a11e44c486e70f622dda012c025163e1052012cb2116522cac012839908b100962fa800105922ca422e8dcb16560eac7748d511a7e0a3c58e8d8d019236542da82250fd622f429d82ad05ba3dbc79d8b1f1e9a04dc58f8d8d000200940648d950b6a08943f588bd0a760ab416e8b1d1aa234fc1478f4d1b963dbc30f806b16522cac2bb806300e226240ea406b9caa397c44d806b0276395472f8dcb16560eac7748b291ede3cec03187cd1d52333417b810105be1afa09dc13b0bea0b24594845d16560eac7748f3b04ca134458d8ccd014604045bd86250d7e3acc75487cd004e0ca209dc98903a904de5938eab07fe28742108e551cbe0bdc35f8eb316f615fc080828304e2332c051832880e32ca42bb85f504ca2c6c345807080c7076c291898904ca0c6c0314135965a122c0ec8692824f02cc58d40e59656174439c406b976e07a41b18894804b2cac5948025165a16f41cc8148804b00040128b2701662c6a014c5f5059211740ba806b00c60d1c26d870d0ea2049c27540259652000416485f516361fa458f800116563d341d585b51b1a089406487eb1b961eec1bc8d95097e36846d4824d15ce0b745908ee916521bd475f8f6f1e76354405980a31d5210840128b21097e2a7472a85090fa2105411188d7163a203c1448115067a04f43618028804b397c17b823510c200941458b17025e16fc40f8409039215fc1478d3d1a7e21a40728479068a235c132860080e301c431b8062826723b43af40fd8ebe23ec4dc40ed8c26128c250841c81d31844594400181d200042db8b2881d303a458f8a9d168a23b2075cebf06723acc4fd8ec7050a2cc4412842d0982140c4e781b71e8213f2074cb2900022cac596839903b21eb205ac2651636118405186370f5d01de1268b8e80e72b6c33c40718aee13d201ccb2b091204543eb8beb01d62242012cebf067216841454001800212fc58f400196362c8401280d10002283c1b6898916420094068800111ae08e411186ad163e2a7458f86710bea1a940958691026e04cc38789e480032c8401280d1000608e4594800115b600e40ed880f101a0db427b88ab0c9a22e436482cb00ca2c6a01ccb1b13122c7c5908001004a08e456d85850bee2ca4068867100062a741ce80a308c21a94095869102761eac01c40658bea028c230891f04be2b2433586b88073099456d85850bee1ea40ec807080032c6c5958b21004a034458f8671153a08e459480a308c20194407880d06da175c27b800114c629dc01c81db00060994426884f016a05fc03b846e8073158434b80fd113e2c743f082cb036605fc315846f021a05b401c80a080cb2c7c3e88e6b1b1a32ec0648d950b6a08943f588bd1b4236a4126823916422ca458f8a9d004a2cac6e58ae7174a01cc4c486a50256276c58e8d51045e333415e88090afe39842ad86f31a7e05ec75a81150a760ab430b86eb04ca27dc0768bd301d20192076cb2b04722c8459489f71cd6363465d80c91b2a16d411287eb117a36846d4824d163e2a740128dcb15ce2e9403989890d4a04ac4ed8b1d1aa208bc66682bd101215fc730855b0de634fc0bd8eb5067a045429d82ad0c2e1bac132846101460344001863b020e038c032812104fa122403884190a8a00a40cb80eb097102d605a81350f2503ae13580ea80e717dc2f58552804b2c7c25f8b1b163e00941f240718b0a17dc31f889904ca0d3c31f8a2908c2028c3528c050a7e048431b81750c5a210a012c5b51b1a089406487eb0a76365445e82ad0c2e36846d48b21163e2a7411c8e6b1aa22cac0128f6f00e62c8458f807101da283c5088989101e1c7a076c071004a2c8458f874111f223ec1b6898880e7395430285090fa210544f288ed16262edc11188d7163a34fc7a68a5b101e25cc19e813d051e299c538807313122c7469f8e55049a33346e58ae70202397c0418bd50c4a3ad443d888916560eac79d85551dd21afa054cab7078e2a52039cb2b03b22ab455088970fcd01c60128b21163e01c4407880d09ee03e4284407196422cac0398a0f1422) (ReplayFast.packedGroup 6 0xffc5958e550b6a36340318225003202a469f82190fd61a8c6ca801d016e201c75f810110423dbc1d58f3b1b9612fc3dd8d5310ee0a3c0c088d91cc22d7c44d81e90de60ce47a680450b3e05b45ea8eb5019a3b1c77481e6808b007458d801916420404595809102ba2ca405b84bf1e9a372c4108d8d015234fc10c8d951aa60a3c46c81811cc216d411287eb0f76226c72a8b5f06721bcc03186a310ee07a41f683ff1d7e3dbc1d58f3b0e6e07840228bd51d6a03347638ee903cd0116230816b02b218dc022415d803a2c6c04880b71d7e0404410801916422cac1d58e550b6a36340318225164e3aac1ff815d02ca34fc10c8d950fd61a8c6e584bf0f76354c43b828f0842236472f81b31e761b5c17b812f05223dbc7598ec7059e170c29281b7012a16b47b38f4d166106ce093855a82cb044c05b415d81222c9c1ff8eab1642007458d80b7100e3afc080882100323dbc59583ab0c0a395479d85b51b1a018c112815d0b3e2ca46e584bf02260a4c6a9822902da34fc7a6828f030236543f58e6b00ee23647308b5f17aa1b4c0b38b1303d20ce475986a90d4e033436c8291055e170c598832a82bb22a422c8b2a8123007458d8091016d02a64f2866310d21c840b28724812300640ae8b6b12d627940808b2111da2cac403828700122be436681b30376201c5958af904f62dac143896b0d9a00244f28b29022a23b40ff8879015206fc50888d7155a1b5428f886f0422024444b867f1346171a0dfc9e511da1d642c2857515ae2b4453b85d5167217241aa89f10cfa15bc37c89088377154c3ff835f10fa235c56b819114ee299c2ea8b03128a0d543688452836705745b58b21050e23b44b58b2b0d9a2be4004880713ca04040d98b2102ba2ca44038b2b15f209ec4b586cd07320e020d9c5530ffe0d7c43e88d70cae2b5c4cc835508862c0c42885d4832323b41518a5a815307fc43c859f100e27944768b2b0322235c111851f015229dc151833c8323167c595811511da1d642c2857515ae2b4453b880b1672080c05484ed03be09ac3f9416591da0f4c53a82a282bb2c6c00e80b71d562c9c5908ee9003a040441080191ede2c6c59583ab1caa3cec2da8d8d00c608940b28b21100e05745938eab1dd20064594801d0202208472a85b51b1a018c112859f1b9612fc08982931aa608a469f828f1b2a1fac03b88d910ee397c17b842103022d7c7598eab164e3dbc59583ab1e760ffc0b68b6117aa3d342f141659e9a372c25f81130526354c1148d3f1b2a1fac14787bb11b221dc72f82f708421b040b28eb283032cac2e8801d1042333458d8d8d1976098c123819082db2c6c230877307da2cac24585d1022a01542b681590c6e15440b6872b04ca26220aec15d163602dc00e417d87a616c4193415d80322c840ae8f4d1d562c9c00e810110423dbc58d8b2b0756395479d85b51b1a018c11283ff022634fc10c8d950fd61a8c6e584bf0f76354c43b828f0842236472f82f7036605963f2855a82bb2c9c59484171655044e0b287208203006459088ed1636007458e833b007a198c434841507a629d4390811708261f2c25288d708be279459380239656174409481010382084c26d80231195006600c85b71651006658d801d16562ca400c8113003a006458d8b29017e02f43d14113825204342fa827706ce028c0be895d037e148c5e6402f803a20846668b2b1b1a32ec13189b3021a00ba05dc4890b7a0f6c61080ba821f076c0ea8587048102ee1cc831103c20d6a00cc01913ca2c8458d801d163a198c434833311da00f42a58a7506d2153c1fa845f116a060441987430dce298c1b68a9916722b4405b83610b09023e58d8637005f17d4291817e80332cac00e8b2700322cb4017808f165100be00e8b2116562c9c00c8489165a0e241ed85d116362c74331886916520f7430881e10eae0f5c53a815d0cb2045c01782d7021e256402183bb11da27d43cf8467056206640898710811f0f743088757093100be5958731099a215200ccb2700322c6c05d8b2880332ca45908b1d10d22cac59385d109122c6c00e88ed067629d408b8413003200bc0a785150a56053429482d909660eec0dd402f9636007405b801d16362c845938b29163a29d419d811710d2104c00c827711da2cac2e88489100e261409f802f0a4e144425982b108c20d344fa402f964e29d44768b2b0ba2122400e8683005e023c289843083770ac44fa4019963a21a459585d10abe122405f8699079e1ecc0ed8129084e00640e084db10a906e6406868483673aac7598ee90d7d05fe58d827701460d9c1bf861882f70d9c328406f90f201ba0b8cb21027e235c450410d82860432022c5fd0089008e01181b90ac905b60658723023e09dc0cf416b891615b416182c90bce13ca0b2c8d7027d052e59482e50a162d520a4ca4506d9008658b8604803f23cc19b40198042007c00c85d10426085408b8986811f2c9c0a4808f07fa0e1415883b282932c9c2e8808f07fa0e141e6413f90d20cc2091c03b0a3e1c9a087cb2d017a02fc55a845680ef36345c680768203076c23c407196562c9c155844902ca0e4413c4063844a14ea014c62b16b6048a00ecb2b003a2cb424585bd0bce07642d58b28803b2cac58f801d094a12243e8401d963e0004012801d00c62cac5908b1b15fa))) (q (ReplayFast.packedGroup 6 0x2c74226829f1656151c0118091008217f44de40919656151c5938023055603d203ec01d165a076403e408f8a16193a03ecb2b003a2cb42de848b0bce16ac594407787da0bfa038ca730ae901ae58d8b2d077e0adc0bd403982560d2a017c8130b49008e59382ab026d007600c801d16562c6c59480230a1601ac2308577005e123c1298637025a023a017cb2b00322ca400e8b21004600e4035857716361184476850b0a8e045420c807d020e235c01781430bfa094c13b8a57012604b439f402f8b6a36341128b21012200e4476807d0dce172c07c82290fd6018c6ca801d0046208469f8d53051e01dc1568ee911ae041c00c8b29163601ac05b8807165615dc2308ebf01ca3aa41d58f4d00e23dbc2858547022a3cec38e8dcb005e15a416e8e61084201fc04a85530afa17dc759855b040a302c1c540959656151c08a85bd0c9e1544286407d9656008c08a801d00322c845948547083201ac2bb8b1b016e11842858099024601f40a185fd04a618dc13b8785025a063203ecb2b003a2c84011801916362ca4038806b08c202dc08a8547083202642bb807d145211cc13b851f02760c941838723087e301c31b8057038e2914455407d8046006400e8b21165200e40728ea9197616d46c6822516562c6c03580b7013234fc10c87eb1b961eec1bc88211b2a12fc6a9828f0ad20b74210812300fa2cac2bb8b1b016e142c2a385bd0c9e0fb433986370226049a03ecebf07563d347b78ccd1e7601f440f89b30dae098c730807f025e0a443748525036e02542d68f6716623ba44fd4099900e11e2048cb2b0046007400c8b29163615dc28581c5032617f4084407d9656151c0b586da80d7007400c8b211652008c01c8b1b00e223b42858b2b12d62dac03584a5091a1d44366812904ee148c04e820d046e16c40a4406b803a006458d8b211652008c01c8071016e2dac4b589e511da2cac2a38115100e0a1c57c827b096601ac1588321060a01f4476866314ea0dc4282877a80fb1c9c137826d04d604f41e786e711ae0d7c52b827f0f96116c048407181ca2c9a01cc01d1652006458d80230a162cac2a3811516420bbc0a380710912157c24c8419045623b430780391656045424485470832157c0a3896b00fa25ac2a388071142190446b84b70d0a0c841fc407d825209dc123810f0132235c3a68b6d0696137403e409984ee051c5958547022a11e438e84c5032e04d404b80de8073118405b8577100e20c404c810717a6235c2a98af1007212fc58d84610abe2794331833314ea1a7c205872b00de065c48a812d056202e437140398e3a00e204ccb2b0912157c58d82ef016e20c440384610932182c30781150a8e10640a384790e3a065c5958115028e151c05b880708f227e424484730a3e0fe409d832506420c5c0d884ef166e100c2434039832e026409689d514522db401c407d813a01f206fc5f70695008e5908b1b003a2c74331886901be1c841b8841511da0cec01e8a75082612945088a0f11ae1f2c08b802313ca3004079816e8047008c59340f382a204642ef40df803a00645948b21163a2c6c07982ef10d202dc40383310c8e041c06f88d7104e154a079cb2b09122c9c46e81170675024659585bd06a61e642644045891204346108459074e0d6a00ccb2b00322cb4454885c803300647b78b2116362cac1d5801d1e7604044108091016e05740548d3f008a3d346e584bf1dd203ca096cb1b013226044ea41279656045425c8b1b016e136c13b851f10be058a079cd53051e363410c8d9511b216d411287eb00ee395472f889b00c61a8c43b87e50bdd01160b280451d52395465d85b51b1a018c1128b21003205740548d3f04321fac3518d9516360244594846113ca007405b8ebf0202208459581151ede33341d58f3b0b7a122c1f685e71152033430481591b9612fc3dd8d5310ee0a3c7a6842111b2397c17b889b01e602442f3801d02020fb458d8b2102ba2ca423089e5016e201c00c8a77024e05142ba819111ae088c0e2816c824f2cac00e8b2100320404048815d01520114774854114ee2c6c5948dcb1042363465d8d3f0432365405b84bf1aa60a3c46c85b5044a1fac3dd8e551cbe226c75482f700c61a8c43b84210916179c2de80cd11520fb40ac81650c120f642418f4d13ca3afc4768f6f199a0eac79d812705a6011c40981a716be09d419c8eb3081a1c12093cb2b0916136c60d84bb0f9615c41588aad00b604b2079c5d3097213b40798ee910262d7c19c8eb313f63b1c0f3812702f229c453389d3020e02dc4038999131222142aa41279ede0df47a6866703ce049c0b1416d83de13fa0b2c15d003a2c6c04880b7164200640b28f4d008a3aa472a85b51b1a018c11280a91a7e08643f586a31b2a04044108f6f16560eac79d8dcb097e1eec6a98877051e108446c8ee90fca1c1a0b5c545100e04545b687ed11ae120c391813b08e5059659585bd091622a41c04159963611842838aa5058e18da093ced31daa09b41358404819b15ac134404582ba2c6c0488b2908c204041c280cd1caa16d46c68063044a2c8400c815d015234fc10c87eb0d46365400e8101104223b453b83b11aa60a3c03b8877012201147a68b2b1ede0eac79d8dcb11b2397c44d8ee9024e17ba066cab70772028c1f8404596360244590815d1652) (q (ReplayFast.packedGroup 6 0x2c8400f80450eca27dc59540a989ca0652022cb1d0ff61c840038a0f08c5007e454801f012601ac2f380451842126c054806b07ca007a054c7df165501161e287d0803f2c7c00f806b0126011424d85e9184225fc0794045808a2caa00fcb1f01262c84016806b0ff6219c47685e902520424595810b003e074c070858b0b3a02a458d8277010e025c1b98c1902461f6403482a10c6e0d02054c093163e01ac2c581091656122c094802d164e279401f80a90246045436f84b5108a2c6c2788277113a0902070c01f03a6024c0358b21163e0424595848b021604a42f4802d0dfa2c9c4f2803f0152048c08a86df0b7a143c25a814509e22c6c13b81f90481021e32588e114ae235c342401f963e2c6c3bf801f163e024c0358b21023604642c58599005a038458d827702122cac08585e911da00b443380a306ce306409385e9014630641c7810b02521f2c0e188e109b217cc31b8086824f049c58d80a3020e235c0ba8843131e01a435a412783721abc1ae819504460b8446a868d14c224143e3411b81262c84016806b003e17a407081090b762caa084c8ed169103864768867164e03cc08486b713ca17ec01f8ae1165625240de811b0916068c50880e0824717ec143895282132c9c4f283e281e72c9c35b80f280d72ca4084806b174e1eb208cca4505c101ae084809300d62cac39a837b0c2223b453684a514b1042645481090bce2c22084c06b01262cac1da873480d72c8400f86051cd6024c72a85b5005a2c7c6a880c9105e14ec03581090c220cfc2458dcb1ede04cc58e8d3f05260edc14786d31b42234c66683bf0f76026c5938ea902ce36a4210857b01063acc77486b0821301ac45485e7161101ae0498b21005a2c7c4548b2b02661844118401f812601ac4f28b2110ce17ec00f8b21012604640848b2910ce122c0938af30262184429b82fb0aba048c2964131878a1f42093c7e516350426594809300d6279408c803f0d6e2cac5008b2110ce042459588c113ca1adc3b6813105e90426049806b023200fc5958677071e042200fcb1d0cc611ec00f412396021e3a08cc06b01262c842fd886713ca048c59482b50231048e58e866308f6007e58e8663000e29d400f819482332ca40498b211656048c08c861101f21f9458d41238732042208ccb2b076a1cd2070c8ad01c2266c56641179176125a04dccbb0192026c5128ce319c226cc3a3852e80d72ca4590806b0c222c9c3d2809310ce2bcc0358b27071e1844187410f98262bda035c06b1641037e58e800714ea1da2035c09300d6037c58f83c50fa1042657e8b1a81bf024c03581090ff606ac58d805501bd04263fd8867079e2ca45938b2b1636119402a86cf11d22e241c7843d0ada0d4c0e840f986ee29b443380b90dce291447a8b450f7a189a05cc867160e20a432384350dca28244f587b7167d01ae5948093017203e40358b1a81f32c7c09982b5165502e659481ab056a2caa035c093165203e459580b9164e04e403540f980aa024c05c80df0fee1fe458783cb033606a206fca6d10ce1a1432386e70dca0f2c2998b0f0c5e10044f587c10f7102e658d805504ee0edc0d7409381be01f4084810f00022ca430880b902123aa40878e6b0c0a39542da8d8d00c60894593807d0af234fc10c87eb0d461b4c2108d950126000441089e50f4e251c4a28a6d11820df45d688ed0e26037c5d386111642372c7b781330f76354c7a6816716260a3c46c8e5f0106045c11a8339023203e43d68f3905223ba407540b982522e1453688ed0172296208cc339164e3aa450287ad1e720a4477480ea822f23b414383ca821f2ca408780df174e2bf458d41138f5a140c79c8b310d0d043e0848b2713ca01f44608a6d01be2ca405c86110d8e2efa05ccb2713ca230425280b90d5a25b45ca4109965201f40848a6d01be18442ba410d9b6a36dc30e87dd10761e6a084c4a5140a0daa080c6a90ca503d61ff8b6081cf0ffc36c40df80fa2ca453685e902022c9c46089e511da039c08080df00fa2c8459480f5000204a42f486291635039e1cc84590a921d3c0af810d03122c6a06fcb29021e040459389e500fa2304594810911da2c840498b2900fa0404073839901bd043e1cc8afd1635043633a8b268213129405c88c30a721352073cb2713ca230450281fb01e62b6c01f86ad089e270c58d87e5021223cc47a8b0f06da271c073898915ea1a3c43d865f04662422084c819164e23045368153151a1ed422c85c51602222a080c5e900fa29b4594838f076a216c40b40f9964e07ec079880715b61bc42c2899906c103d65938a6d11822eb447689e5050e19340ca88030f020f4404c83a912d614f206fcb27118229b426985430a8a1e2c06f89c081332c9c4e2809881e72c9c01f834281bf2c9c4f288c114da1e2448982f50316257c2b140b993ca281c5048195161e1cba049c07d163a024c05c8b2106762ca43b1870b164e17043088393094a17b205cc07d163a02e459388ed13b102e604985c10712150a04cc6b30ac5024e58e807d0126308404c4093812601f458e8663164221a405c807d163a12a424d82b281732c9c4ec89e508f60d24587409380fa2c7404984a881332c84516833b11e623d406d8438812b1d8c36a40938b7a2ca461084ae81232c9c4ec88c113ca2b6c02d8b0e8083) (ReplayFast.packedGroup 6 0x2c7403480a10121007e59480050b6e01f41f2801f0efa014a00fcb290b6e01f41f28b1f016e2c6a002c01903b20012004cb290c2612845ab4005965a021425f8b2d00fa00242548d3f0009002658d8b21012a000400f8147165a01f401880850abe03cc69f8005965a021403e8b21169e25ac75580951b1a000465d85b51aa61aec6ca8dcb003e2084147856901063acc11287eb0f76059c59380050c0a39ac0318e5505261b4c5898bb700b63ba400c81db140a29b400488ed004e0d3c7a68a93199a2b3c039810d08fa2c2c2f0401f96422cb403e80310032076c00f4095965a021425f8b1f0ada0214590807d0032076c04a8b1b00aa20745968031140a29b44768027069e262449989230f7229142ca8a27148502565968031003d021603e8b2d07ca2c7c05b8b1a803f025458e4019810a2c840558019003e2cb40168b1f078a1f4207dcb2d163602cc57e8b2714520f1428e40ab803e2cb400c808501560f143e840ab803e2cb45908085163e02ac07d801f1642006404280ab199a2cb41548eab021600243108cbb0b6a2c7c6a986bb105e14ec0458b2b0ff60eac7a688ed02123cec77482bb1ede39541a787210eb22b4c58e8d3f08fa20841748319171e1a8c43b816708421b0475980831b960a52055cb1f0efe2c6a04dc8ed165a0aec3fd8867163a026c3318a7507a61cec4bc853107ea02ac54c81770359042e042801f165a0f1400c87d1163e021400f8b2101160afc5954109965a1fec5938ae10d6e17ec41f896b069e22b411188d7134a1aaa07dc8d71422283c3578195148a0b8204dcb1d000e2c3c170877a810b006400f8b2d00fa29b440b406f93f6042416883ab00dd01ce755808480df3ce40394069963a1d8c19d4043963e09dc2fa8c1c804f28143c34019803e2c840218019163601bc091809b165a1fec4c285f501462ca42308509165a1fec43380690bea2cac24485a70e020c243fd802704ca2622034cb2715c21adc57b81070dca11ac07d898904ca240c11e806700d102c63fd898880d3038c09082ed00d2055c0cb8161145214fa035c0831d6601aa04dc1230b6a042c064882f0a7635440378b1b01621814735801f1642010c00c8e55026234fc1478dcb05263334369809b036a1eec5898bb700da09345738da9076e3682036cb2d0ff62bdc3728509026a020c59687fb15ee041c595853709123ba4594806b1d663aac08a8461070a01b45924135964e25ac5c0406d87820f0a035ce551cd62c4c72f808300da2cac1d58b2d0ff601ac00282bb11da00d41e28185069e1a245438ad306a20d544f889b7070504c600f8b2d164201bc28481d6824f36840498da904cd048e037801f1642010c00c8b2d00b1042e0218019164200b4058806f003e2cb43fd88ed153a00d40c283c505c22a1c1a787c7128a1792037c0b1163e042c5908123003e010c00c802d024e0aa45938b2d165614dc3fd82bb11ae23b41a78ad303fe01bc17087c71496101c55b412796361dfc58f412380860064590801f165a1fec433868482172c7c0218019164200b400f8b2d0ff62c7409384710215046e58f802d0236048a093cb1f0efe2c6a091cb2d0ff6219c1a2411b963a198c59687fb10ce235c4768a75117e104c1a783f515262a640bb85e482172c74596873d02e102c602180511655016658e87fb10ce0f144c4800714ea104c06d87b10501010e590801f00860164593807b93ca2cb402d8807140a1e9c2a9842910f207fa032cb2d08aa02c202cc01f165a2c84021880700b222044c4405980b22c6c58e8b29070a049c03d405b95aa2a041ef404380b62c84021802d003e2cb458f83e480872c6c032805b00b22c745948b1b003e2cb402140658efe0002021cafd0166190c1648a290c56094c593804315b6230403240739e82173c21685251e9a176202dcb2900e6016458e801f1642016c08d8b2d169e25ac5938a2917322c6c03dcb1f0abe051c09486430836039c09c88ff1426064c14d84c480b72ca40398b21003e2cb403d80f516361dfc0008101164e279456d88c112d6016c08589a7066a142438b4101859217d448f80a308c2182c3078b99070a0ca4318804907ee0fec228836f06ca2cdc13982da80f72c7c3bf8b1a80e7040400f8123003e2c840808073164e01ec58d40e7814617d460c40739182039c03941018202007c59683e482032c6c3bf8b1e810b1aa4080808480e72cb41438072824f190c09c8718824712fc596411b872e2cb207acb2d15ba1fec1a7867b15ed039e5368bac80b3016400f83e5165901662bc8059163503062bc8b2710d21a7c2fa8c1c81430e1423c80950182163a02ccb2701ce2ca2029c45d163e159c17d863912ba0b2409485f5093e0284270814f00a6068402c845081e72c7c4348b2d023617c42d4843a80f7028c58f8277165211842af81290bea0c0460c837f029a092447f807b05820ca2073cb1f0abe09dc051813912ba106c09485f512b2284c12182490349021607a80e713f60b4407983ab1e72021208dcb2d100e253204ac869012a0cea08bc38d05f1021607380f50b0627ec59886ed010a1af2085cb2715b6188a084c9fb05a203ce38483e6812732ec6a8809281c3333458d82830bb5024e2c0809a808b01140cc406b9e9a3cec1f4861f0d7d011635b82f5022d007e594806b0126)))) (q (q (ReplayFast.packedGroup 6 0xb46c687eb000a2cb403e8b1b070a118457d844904ba372c3dd8eab1b2a072405b800b1a7e0a3c46c8807163a00640088f6f07fe3afc1bc82dd08421b5c6668f4d003e006c7748006803f2c9c58f8b21005a0014596807d16360e142308afb0892097405b800b163a142c0cb85f504ee028c602852306fd006658f872308c20014164856d00aa0b94025811f033e09944c44011963a2c7c3248297032d002e09f858f0951001e7558b2700fa3afc65d8e6b0d3a18d400f882500de18540178ac6800b00640ec8007004e2c8400c800b000a076c0088509165a23b415d83c5006a00cc1a78185150e235456985e506aa27c41c14011965a3d3459080190016009c00281db163e04a4021804511da022c01e811902fa2cac1d58031165a25ac57087f5170217e4008820e80633aac01c80310d9a12941ae87790eba19b2018c0070c0a39ac59080191b96395465d85b5163e354c35d882f0a760a4c369800b008a00f44108129165a001402188ed02fa34fc1478a25036a1eec5898bb7004e04240458f6f1dd2074c0b38b1b199a00c47598083052a07cc4d982d3019501165908019000a009c0458109001600f4030852308362c6a019c8670c761b940ad4011814a0d2a005c01903b2001459680330022013c0198011000a2cb40298b1d00663aac72a8005164200640ed8011004e04244c28b1b01162cac24485a70c2a01146a8800b019209843518ccd012622f443b8421000e372c093806c80a70f140824045800a2c8400c81db165a009c4c28da1199a001c774808b0c0a39ac72a8cbb0b6a2084104882f11a614ec35186d3084201141e28104808b34fc146844b088e36a46e5857b00d500ce5908b2d11da009c00288670032076c4f286b70bf625ac5b58ae102c22e0419688d7037a1a6c0224011963e2c845968027000a004402980111d562c840028b2d163e010c094802701162cac1d588ed1e9a016458f882100223dbc7558cbb0b6a354c35d882f0a76009c59080071dd200140458b2b0212006472a8621043600cc0a08b1b199a34fc30a82e9089606d43518501171e10840b380311d6603fc041405982fa00e2029cb1d02d2026a01cc0070c0a39ac72a85b5163e354c35d882f0a76098435186d3084236844108f6f004e2c84774800501163cec0848d3f051e28942238da902ce1b0475980ff0105004600c81db1642001401c8b1f0abe00140138b2101162cac24480430252001c08488ed0a6e051c2d3819d1356015c00883130f8e292c2038ab680732c7408d847880672cb44768a750e9211d446b8a110d5e0b840544027804e076400c4027800a2c840168b1f004e01645964027803207640028b21005a2c7c596804f16521424433802715e6041c3728b1b08c200cc59380b10d6e2b84132888108d617d405180671086014c01c860280a72cac2448050804f23b401340518bea14645c08075145201740aa404f878a1f42019cb2d000a2c845948b1b08c20e144338af3020e183c305866f0b1e17d45bf83fb075e0eb40278537091204443808ab9039600cc13983a2809f0014590802d163e2cb41f28b2a804f0014590802d165a2c7c59485090032076c1ca8051000a2c840168b1f165a0e5400c8027165a0014590802d163e0f92013c027009d0146593805316561224028805b000a2c8401684bf163d016e03181070dca2c6c05185f5165a26245c082651452095403380e30a7e017428d805a80c7001459088670032076c31d405b80ea065a029c02d07ca2c7a028c4611635013e5948b2b03b614dc24484ad1312099455c4027800a2c84433801903b6041c31d4011839a063a003c00703b20062003c00700222cb44b580051642219c00c81db0a3a235c31d4011800a2c84433801903b62c6c00886e10c8e1bfc02782b88023001407d8b20800f001400c81db002201445908af713121b940038011000a009c00c8b2100a203e45958b2703b62ca43e68b1b08ca262413288670dc2014c1c785970b12164430681e503c61ccc33087c90186013c325843f049e0374077822d01a61f8a029c00500a2004459683c50fa1001e58e80070e5a29d458787b114b501460138011000a00640ed8b1f1642219c594804300a22c7400381ab14ea11e42f88b2b0dc22c6c37288f308ea1e3402a846501be296c59682d5049e12943e58591045a28bc1c540518fca2c6a018c08b16563cec018404384ee2c6a018cf4d07561b02013c005164e006458d802703ca078c5158b29020e2d7405f8637071e1f2406c84410e520a941de8b66804f2c6c590800510ce2c9c00c81db01662ca404583cf08ca2cac21187cd05fa148a008c01903b2004200fcebf07fe04ba008c01100a22caa008c00516422c6c07a80b3164d0016002807d003207642088b2c800b2ca458d8b21002216dc00c859f00fa0014013800100f602da002c005164e007c58e8b1b165211841c28afb0b6e01f41f28042804f16dc5cc89e5059215741f287a712962c7a00fcb1b165200142308b27070a2c842db807d003e02cc0008031016d007e5908b290b6e006403e81db004d0046590801f0002001458d80b7165211842db807d0032076c3be802700a602ec0ee87570936179c5ab8645094e00441cf82c7014e031c04080af07e5014e05b807b09962c9a018c3e5027e0304083812c804f) (q (ReplayFast.packedGroup 6 0x340038b2700362ca445481d9005a2c7c43385e90fd2184416582c70022191c31384690ff61fe4373819509ee0ad42eb8183135a2caa00dcb29000a001c21b81d90bd21fa41cc82c701b20c342518a4e802702dc00088a915f9004634580b4801b02dc006400f849604a458e822b0a1611341f680770e52064c4518299098a1c8c01d804711c2003c306837500f203c43f985570f7e04ca007cb1d07da07642f487710b6607f40fb83a502c5003600381d9001a0004594800f0022004c0038005086e0362009cb431655004600680010e69003e0068b1f0002001c00981d9001a001c5938b29163e00045d385e9000a003c595848b0a8e21745958b271652184435b858b12d603643fd83c513120e5408a86e70dca249447c84b302b60ac436f89e900222b843404013800e2c9c5948611174e2a7435b8b1d00362c74326801314de02e200dc01b12d61fec1e28ae11312036c0c28a5f0bae01c43ad892514d20d44008849480372174595401185ea2fbc4cd899f12a9003e594861110ce19343af88fb0c3602e432380f717ee12f2006cb29016e0034003800f004a00141728026801f001c0078b1f001a00141728009163a29bc50280db00460042006c00f163e119400282e5000e00740038611163e003c58e8869164e29bc32d857305ea003435b8013017225a400d400d801e2c7443480070c2229bc58f865b164e0cbc7748ea9197634f410c86330b6a20bc4588d51051e111c29d82ad1b4228946d48dcb0af60b742108ccd1ede18245d3860d0c3e17a46c681d9049a247c2bf800d0c2a398415a821d00fe3ce43268a9700421b642c185f11d6600a43138889005d0076595807d056a2c9c35b8b1d10d200144b589bb0ff60f145708585020e061457a8aef04b622b4381801c803722e4215400f800e001400f801b05e606a4007814a80372ca4003801b003e009400282e5004f11941cc83e1021e02f405f87290ee9006e003801f0036001417280098c26128c004401b800e17a40ec891f08ca001417287e5003e2a7400d849b0aba0b9c3218b01139611042cd8299058a0c2c1ac80570092009c0cb401f9652007c01882b5165500c600387e50c2204ca017cf4d16c227ec59886ed0146044c4d0824504ad00a643d88630c4d007e0038b27000a162c4b58599003e1f940038c210035007e595807d022a151c43387fb15c212cc1e7886d16520b94232825a803728145938adb12d61d0401a864d0aea249c48d88fb14d629941b689c713122bbc43d8bef114e277c33e84d712a21bbc37d81b8801b281400d400796522c6c596801f00fa00345938adb000e2c844b58a15005202dc58f4029965a007c03e83e4804f025c124823d0475003600f807d165a1044006801f000200a401380b7163500a600f800d00022c6c20d8139005e2c6c00f800d000201f45908007005202da017c7a3163900a65968807169e25dc544882313110036002800d020e0312011cb1d101a16bc3b18221131100360118027001a2c745908b1b005221a431d81db020100a650e8004802313dc3b5400d800a00443218b1b02721d4c09c800c804f2c841cb8b2c80472c7c01185210c71008e50e8004803f009c58e8b2d16421fec003802f1642009c58e8b2d0ff6007c46b8478803f00a400280071642007c594842f089223c40118b2b05562cb43fd834f0c0e0c54105823e805f2c9c4b5851d11ae11e2014cb2d16421fec4338b1b000a1b8436e4027965a2c8443387fb000e009c01180e50009009e593896b0a3a235c34240239642022c003401f800e2c8459687fb003e2c740138b2110ce2cb43fd83cf1636008c0024027964e25ac28e88d708f1008e2488b28803f001c5908b2d10ce1fec00f80071642022c0728004803f2c9c4b5851d11ae1a1200ecb270d6e094432e8186803729bc2ba4013963a21c432a4011853a045a003cb29000e2cb4009801d164200445968b1b014611843fd85f515c203641e28989020e18fc1328a2902ea210c29f805d032e0484352401396522c6c0098011000e2c845968adb140a17d43a088fb11f20db40b0839d12e612fc4c480b70d4a2bf40958c170001006647c88fb11021fc420f8000802700440038b2d003e2c6c0098b2b003a12245968b2908c22c844dd86e70dca041c3fd84bf13120994051884300ce0142009c0111636004c0038b2d164212fc00c85f500362c8459687fb00ca26244888a9e803f004459680051636007c00e8b2908c20bbc5908867165a1fec1e281731452147200fcb1b002600440038b21165a001425f8a0500322ca423082ef00362c845968b4b137628a4609401b816e000200cc0a3165a17d400282c9023a1c6c00d80191651006e406846d15b62c742b98869111e130c35c88b906da17c4429401995fa0e6c23680a30051004e0038b2d000a2c6c59080b3165211241c282ef0b1a26ec00084bf016d00460088b1b000e2cb40098001097e02da009cb1b164e001c5968005164226ec0838b290dba23c4177839480232c9c0598b1a80172cac2a384ac800f001c58f8b21005a01f45968b1b016e201c5028553104e2622003cb29000a2cb45908b1f005a01f458d8b27070a118457d844904ba02dc0058b1d0e46001c79c80230aee0454365805f0bfa049400981eb1319001e59385b5163e354c35d882f1642) (ReplayFast.packedGroup 5 0x3400b8867000a112400c8b2b0cd22d642c68800803318445908a970bda281c07b87f9160e13dc17084e8801b2ca458f8b1d000e000c0068004802f001c00b81d90006170403e8005153a0e241f788d1094a1284251820d08ee23c45948b1d089200ac5b8850b0001005e5948017163a01f400380030c2229bc2ba84a506f5005e5948b1f00060014006800680272c8409f84250bd90036285800d0b2e027c394400d86d6002600b8ab480072c840068b270012004c0048b29000e00344038003000a12a4308843708f1004e03e801100410026001800d165216dc23080070732179c4348005027e1b9c3728107086e182430685a3165601f424585bd0eaa1fbc1db81f109922c7c02686cf11d2040a001cb2116523ba40028007001a004c0048019163a142c00d88a9004a23b400380090006165c0114003800e2c9c00680130012006403e8841003a001458e850b0eaa3ce400d8ebf1d5232ec2da8d3f043220bc6c687eb1b961eec1bc8d95104216dc00f8d53051e15a416e84210d3a16842c18e6b174a3dbc23088a90bce3d340118ab509020b1c26f80ad0006038473085a501d5009623085e7074215b41ab82c9044e0b9439484df0095008e00e8005000e2c9c00680130012006458e850b0eaa3ce400d8ebf1d5216d469f8219105e36343f58dcb0f760de46ca882100fa16dc00f8d53051e15a416e84210d3a16842c18f6f019a11344548f4d168a2a645498023000e0fb42f3810702b205fa011c33110c621bc2aa812f13f62cc4376811309f6095c0678a3701cd007e3af88f901f9006603e8b1f130a201407480188013007400380050012007c5944009800a001c00e801300020024594401f963a0fb430984a1083900261728008803b004c0068b2700fa2b6c4038a050b0a209c0ff401b802601f4003801f1652184400d84a50aea29b200dc00703b22c9c003801f16522c74002800d002601f43088b21050e006428583ed0036007405e84ab0562179c31b8481020e147c3aa85ab0a8a23b44f2831f07960c8404c816301a2087a00ec00703b22c74002850b000e0fb41cc85e70b56008c00e8006804712ac45188cd0639007e590801300fa00345938007000a006c00f4013801a008c0038b270d6e00340028b2907322c8400883b70fde219c00940239642008601683b7163d007e0768b2880332c7c00c875e803b17a427c809d0402306200dc03f140a2b6c4ab40138026193457686c501ed004e58e8b1f0a160fb4595808f053e122c2de81150b5618dc0c984c90112131c26784db008e1b3c0ce401196420a1c43387ef12a6035406b86d4801b2c8400680070026))) (q (q (ReplayFast.packedGroup 3 0x346108b2110ce1fec00280030b32162c005808711d9003e0038001001a167c00b8b29025209dc00285930032003c56e8a0516421fec4a7897703fe03dc41185dc801f09641b988c5048a003a00bc001001a001c001801500022c7c0168b20802b30842ce80051652112423080d9072a23c43a24013800a11242ce8b2b006e2c8430685990082082c09f844507a90006000807d001a001c610859f0006001405b80e7048a092459481390026003a006c003000a0054594800700060e2400d80070c22001400184490712003454e8017168a23c447c88fb0b1a20a200dcb2b03b219a2006cb29163e001c00183891642) (ReplayFast.packedGroup 2 0x2e03e800d00160014000800d000e308403e84a9163a2ca400182e30b3e167428583ed03260234425400b963e0f92000c007001a000c00080150002001c0068c211642167c2c98b1f04ee04a40058b1f001e0004003800d002e2ca400180110025002e1b9800b163a145c46b872080172c7c0078001000e)) (q (ReplayFast.packedGroup 1 0x1459480070002000c1e482f105d60e3c20e84a30bce170400485b28003002c000800d000e1674001800516421fec4338b290892119417287450d09) (ReplayFast.packedGroup 0 0x1636))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008400400a0000000040060000000000000800080000004a0000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008400400a0000000040060000000000000800080000004a0000010000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008400400a0000000040060000000000000800080000004a0000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 55, 58, 87, 103, 157, 158, 170, 205, 207, 218, 230, 235, 250] 0x40008400400a0000000040060000000000000800080000004a0000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
