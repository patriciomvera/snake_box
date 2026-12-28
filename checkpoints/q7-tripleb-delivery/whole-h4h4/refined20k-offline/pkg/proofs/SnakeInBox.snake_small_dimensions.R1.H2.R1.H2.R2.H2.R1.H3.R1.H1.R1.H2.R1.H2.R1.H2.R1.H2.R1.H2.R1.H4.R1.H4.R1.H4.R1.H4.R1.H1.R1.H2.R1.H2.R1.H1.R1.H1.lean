import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21a433865) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd0d9a244)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x14227c1081f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x103e003fe)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb613425843) (leaf 0x129822)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11ae2e26e)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3ac728ad)) (.fork (leaf 0xda1ac3284d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12681c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x13e2744d893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10fe18268)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x610a212422843084)) (.fork (leaf 0x12622c41803) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf7de825a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11e80c)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x129e4c276)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61bc35863) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd7da8248)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2744a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x10a60d264)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021e43a869) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x12b8a6)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb8d6a236)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x122e3e272)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe35bf37c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17a2ec5a8b3)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x114e22442)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xda1341680d)) (.fork (leaf 0x13a2444688b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfedf63ea)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x120810)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13e84c)) (leaf 0x1101df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 11 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 37 0 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d21a432849) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd45a1246)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xda1ac1682b)) (.fork (leaf 0x1a224446889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x107607262)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ea1d432835) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12a8a4)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb4d62234)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11ee36270)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1da1b43284d) (leaf 0x145683286))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe0dba24c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13583a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x18620c21803)) (.fork (leaf 0x19224444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfbdf025c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11f80e)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x12de54278)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xdbdb024a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x20238440861)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10d613266)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x87)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf3de0258)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xbdd742e6)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x126645274)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe65c5250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1a233c668cb)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x117e2826c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xbe15c0f817)) (.fork (leaf 0x15e2444788b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc214426849) (leaf 0x101dfc260)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x121892)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1346614c0)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21a432849) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd259d338)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xea1941a825)) (.fork (leaf 0x14224447889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1d432835) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xea5cd252)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xb2d5e2ba)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x138840)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3ac6686d)) (.fork (leaf 0xda1ac2682d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdfdb824c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762744d893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11161b268)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x18624c41803) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12e8ac)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xc357f2fc)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xd619431843) (leaf 0x12be50278)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd9dac248)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xbe16c2784b)) (.fork (leaf 0x10f195) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1338b6)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf1ddc256)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbbd702de)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x124e42274)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe45c1380)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3946a8c5)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1368bc)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7a0d40e815)) (.fork (leaf 0x19a2b44688b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xffdf83ee)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xcad8e240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13365f4bc)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 37 4 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd5da4346)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1722dc1c837)) (.fork (leaf 0x16625c49883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x10960b264)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xee19c2b837) (leaf 0x1478de))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee5d5254)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb6d66234)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1398c2)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xe21bc3384f) (leaf 0x146685286))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe25bd24e)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x113e2043e)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19222424809)) (.fork (leaf 0x11e23445883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfcdf23e2)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xc758723e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12fe5827a)) (leaf 0x1be36c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21b435865) (leaf 0x14167b284))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdcdb224a)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c440871)) (.fork (leaf 0x1b22644b889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10e615266)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x6704e)) (.fork (leaf 0x1021fc3783f) (leaf 0x159eac556))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf5de4258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xbfd782ee)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13b8c6)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021c437851) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe75c7250)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3ac678cb)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x118e2a452)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x102dfe3fa)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xced96242)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13f8ce)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 29 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee39c638a7)) (.fork (leaf 0xd219c32829) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xd1d9c244)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xda19416825)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1318b2)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xf21d42a835) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe95cb252)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xb1d5c2b6)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11be3026e)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1b43584d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdf5b724c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3345688d)) (.fork (leaf 0x17627c4e89b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x110619430)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x640a813024043084)) (.fork (leaf 0x18622c41803) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf8dea25a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xc2d7e23c)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13c848)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd8daa248)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2744a815) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ae0e264)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023f4768bd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xf0dda256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb9d6c236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13a844)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1bc3582f) (leaf 0x148689510))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x17e2ec5b8b3)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x115623444)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2744688b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xff5f73ec)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xc9d8c240)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x132e5e27c)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 11 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 37 3 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd55a3246)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a228448889) (leaf 0x151872))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1328b4)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfe1dc33837) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xed5d3254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xb5d64234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11fe38270)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1da1b42682d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12781e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de39c578a7)) (.fork (leaf 0x1b62744d81b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11361f26a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1322240c809)) (.fork (leaf 0x19226444809) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfc5f13e0)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc658523e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x107163) (leaf 0x13d8ca)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(bitC h 48 0 3 (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdc5b124a)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xda1ac32863)) (.fork (leaf 0x13225c4a889) (leaf 0x15587a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x10de14266)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x5d03a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf4de2258)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x11d88a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x126e4648a)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x108a0f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe6dc6250)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da3ac668cb)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x118629450)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xee15c1b817)) (.fork (leaf 0x15e27c4888f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1025fd3f8)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xcdd94242)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x134e624c2)) (leaf 0x1ea3b4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 33 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 29 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21a432849) (leaf 0x140850))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x123816)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xee19c1b827)) (.fork (leaf 0x14224446889) (leaf 0x150870))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x106605262)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xea1942a835) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x11a804)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11de34270)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfa1b43284d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe05b924c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762744d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x111e1c268)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x12620c09803)) (.fork (leaf 0x13224444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfb5ef25c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc4581300)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12ce52278)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d61ec35863) (leaf 0x13e675282))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12589a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x154878))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10ce12266)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x85)) (.fork (leaf 0x104a07) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12c828)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xbcd722e2)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x125643484)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023c4768b1)) (.fork (leaf 0xde19c2782f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1288a0)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1de39c678c7)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11762726c)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xea1541a815)) (.fork (leaf 0x15a2744680d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x130830)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xcbd9031e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x133e604be)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 37 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23a473869)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x124818)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xba15426845)) (.fork (leaf 0x1a62cc49883) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021e43b869) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xeedd63aa)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb7d68236)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x121e3c272)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfe1bc35867) (leaf 0x144858))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x114621440)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xba1340e80d)) (.fork (leaf 0x19623445883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfe5f525e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc7d8830e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x130e5a27a)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xe21b43582d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdd5b324a)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023f44087d)) (.fork (leaf 0x1b22644a889) (leaf 0x185703604))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x134838)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x79072)) (.fork (leaf 0x2022043c841) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12d8aa)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xc0d7a2f2)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x10aa13) (leaf 0x128e4a276)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021c434851) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe7dc8250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1378be)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19e27c4788b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1035ff3fc)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x122814)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x136e6627e)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xd219c32849) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xd159b244)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x7a0d416825)) (.fork (leaf 0x15e27c4780f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x131832)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf21d432835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1298a2)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11b62f26e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xdedb624c)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13e2744d88b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x110619268)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2402803004003004)) (.fork (leaf 0x14622c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf85e925a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x11e88c)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12a64d276)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239c54869)) (.fork (leaf 0xf61bc3582b) (leaf 0x141852))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd85a9248)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa2744c895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10a60d418)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x110a1f)) (.fork (leaf 0x1021e434839) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf05d9256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb956b236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12363f272)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfe1bc3584f) (leaf 0x148689288))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2444688b) (leaf 0x14c868))) (.fork (.fork (leaf 0xe214427849) (leaf 0xff5f725e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x120890)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13e8cc)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1d21a432829) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd4da2246)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1622b41882d)) (.fork (leaf 0x16228448889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba15429815) (leaf 0x10760740c)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf21dc2b837) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xecdd2254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0xb5563234)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11f637270)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23bc758af)) (.fork (leaf 0xfa1b42682d) (leaf 0x145683504))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe0dba372)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762744d81b) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1358ba)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x12222408809)) (.fork (leaf 0x15226444809) (leaf 0x14b866))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfbdf03de)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11f88e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x103163) (leaf 0x13d84a)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 24 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(bitC h 48 0 1 (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1d61ec3582b) (leaf 0x142854))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdbdb035e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xd219c32863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x10d613424)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x4f01e)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf45e1258)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x11d80a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x126e46274)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x10116f) (leaf 0x14585a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe65c5388)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c668cb)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11862926c)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13e25c0f817)) (.fork (leaf 0x19e2444788b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1025fd260)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xcd593242)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x134e6227c)) (leaf 0x1ea3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xe21a432829) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd2d9e33a)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a224447889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x105e04406)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1d42a835) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xeadce252)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xb355f2bc)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1388c0)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xe21b43282d) (leaf 0x144681286))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdfdb836e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b62744d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11161b434)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x11620c05803)) (.fork (leaf 0x18628c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfadee25c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc3d802fe)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619431823) (leaf 0x12c651278)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 5 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61ac3182b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12581a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xde1ac2784b)) (.fork (leaf 0x13e2644b893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10c611266)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x5)) (.fork (leaf 0x102a03) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf25dd256)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x125643274)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd212423809) (leaf 0x128820)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be35c678c7)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x116e2626c)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1005f93f0)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xcb58f240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x133e6027c)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(forced h 1 0 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 37 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c72869)) (.fork (leaf 0x1d61b435863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd65a5348)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x20230440841)) (.fork (leaf 0x1a625c49883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba15422815) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee5d53a8)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11b806)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12163b272)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3ac738af)) (.fork (leaf 0xe21bc2782f) (leaf 0x146685508))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11462126a)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13623445883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12f82e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xc758730c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13065927a)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23b4758ad)) (.fork (leaf 0xe21b43584d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xca12422843) (leaf 0xdcdb2362)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x2023e440879)) (.fork (leaf 0x1422644a889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10e615428)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x6a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12d82a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xc05792f0)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x128649276)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021c437831) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe75c738c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13783e)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1035ff260)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xcf597242)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13666527e)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce31c53867)) (.fork (leaf 0x1d21a433865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd1d9c336)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x15a29416825)) (.fork (leaf 0x12223c46889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x105603262)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1d432855) (leaf 0x14685c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xb255d2b8)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11c63126e)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfa1b43582d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdf5b736c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c5788f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x110e1a268)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14624c41803) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf95eb25a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xc357f23c)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13c8c8)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 5 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd95ab248)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xa213c2684b)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ae0e41a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xf15db256)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba56d236)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13a8c4)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de39c6786f)) (.fork (leaf 0xde1ac2782f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1ba354668c5)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13683c)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xde13c1780f)) (.fork (leaf 0x19a2744688b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214427811) (leaf 0xffdf825e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xca58d240)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13365f27c)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 37 4 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d239c728c9)) (.fork (leaf 0x102169) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd5da4246)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x720dc1a833)) (.fork (leaf 0x1a22c448889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x108e0a264)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14785e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeddd4254)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb6565234)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x139842)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xe21bc3584f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12789e)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1622bc568ab)) (.fork (leaf 0x17627c4d893) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x113e2026a)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x15222414809)) (.fork (leaf 0x1922a444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfcdf225c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc6d8623e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x12f65727a)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdc5b1360)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239434865)) (.fork (leaf 0x1422644b889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x10de14426)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x6604c)) (.fork (leaf 0x1021fc3785f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf55e3258)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbf57723a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13b846)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021c437869) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe6dc638a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c678cb)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x118e2a26c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x19e27c4888f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc214426811) (leaf 0x102dfe260)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xce595242)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x13f84e)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21a432829) (leaf 0x1408d0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x123896)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x620bc1682b)) (.fork (leaf 0x16224446889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x106e06262)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ea1d432855) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12a824)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xb4561234)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11e635270)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10f1ed)) (.fork (leaf 0xda1942682d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe05b9370)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b62744d88b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x111e1c436)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x14620c11803)) (.fork (leaf 0x15224444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfb5ef3dc)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc4d82302)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12d653278)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xdb5af24a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb215c2a853)) (.fork (leaf 0x16e27c4b893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10ce12422)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7)) (.fork (leaf 0x10817b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12c8a8)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbd5732e4)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x125e44274)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1bc2782f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe5dc4250)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee39c6b8c7)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11762744c)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19a2744680d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1308b0)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x121812)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13466127c)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23a473869)) (.fork (leaf 0x1d61b43584b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x124898)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xda19426845)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x109e0c416)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1021e43b839) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12b826)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb8569236)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12263d272)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1de3ac678af)) (.fork (leaf 0xde1ac3384f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe35bf24e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x63e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x114e2226a)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfedf625e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xc8589310)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13165b27a)) (leaf 0x3bc3f8700df1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 6 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 36 7 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1b435865) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdd5b3364)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b22844c889) (leaf 0x15687c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1348b8)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2102202402803004)) (.fork (leaf 0x20220438841) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xf75e725a)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xc157b2f4)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12964b276)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021c428831) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe7dc838e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6b8d3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11a62d26e)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1422741081d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x103e00260)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x122894)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x136e664ca)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x131e3428662898b1d4c18a44c38daa20ba168c2d1117109fe34c870284f309fc13c83128983222c43b44bf8ba2187a25ec00910c2224c45444b98e2a25b438c44b78f8a1f3c46444b58f5a1e9446444b38ba2172a251c62912aa188a250c0f301ea0c5a24fc1f5121a07c224ec71711710a3645d875f051a1d8a24ac8250c4d123e16b82dd062d12366a78d5e87130e245d1448b87122e82243c389173d12161c48b9c89030e245cd432f865e2ae223fc32f156d11f61978ab488f70cbc5594479865e2ac2199c333155511de1998aa888d30ccc553446186662a92226c33315450d261a48a8c888f0d24545443986922a22218c349150d10be1a48a848847002c53e441b8706289a204c383144910061c18a2287f70e0c51043ef869628121aec35d13e90f661ae89f286bf0d7c4f3438b86be27921a3c9d707160d1c4e443cd8716271209dc8af02750186457806080bf22bc02f43bf8f3625dc3cf43bb912a0ede35c8808876322cc05083b301c90e9618783128743173c313439d9172117c1cdc26105910e6607488b2872f2edc5dc82638d76098c45c4389972e00045cc402b9166039401580ea86db22dc155806b05650d3e4fe89ff069b149445d434995020c7c5414333953e175c5504331951e241c548432f955a0c8c557432d8aa622d2071ca6d14d623fc52040df94aa037c52b400b8016299c52a8a570466002c1bb838314ce038c50b8a271472002c1c1834b14ce038c5348a4d149e290451a8a25072e2852119ca2b11fa28b2071ca5714aa28344798a0e80170e64071838314520ddc50d836d14160d744fd8233065e0cc41998349065a002c6ae8d5b1315002e0058998865b0cb44d34349869a26c2199c349137d0cc619989ce865f0cbc4ef4233869e27b2071c38306ee0d2c1ae835f147a28fc5158a2d144e285c50c8a0d141e281c4fa89e701c60d1c19889c71392270c4db82331369038e4eb89d113a6038c1c4439987060ddc1a58a5114a629041c68a39144e28641cbca0513fa23ac4ff438d948228ac47c8a2c87170e2c4d9831b13690e2e19889b6871316544594383943a0c8450f437786960db4504434b86ee0e0c1a58347066227644ed89d3138e27244e189b7046226d21c1c35f13d10dde1ae89f686db0db41af834f13d50db61ae89f886bf278400189e286bb27bc18e89f0869f0cbc1a589dc865f0ccc19789cc86670d2419989bc86930d341a489ae869b0d341a78d5b1ab226221a7c00b132d0d3619689a486970cbc1a389ca865f0ccc19789ba86670d2419989ac86930d241a58d591aae261a1a5c00b13290d2619689a2868f0cbc19889b8865f0ccc19789aa86670ccc1a38d571aaa26121a3c00b13250cce19689a086630cbc4d483310666354c6a889808667002c4c74331865a2672197c32f066235546a989828663002c4c8432f933e0cb6457899a801722ac4c64009801224fc005432b801224f40054329801224ec0054327801224e40054325801224c400540078012246c0054005800a23640034323800a235c0034321800a23540034003800a234c003400180022344001431f8002233c001431d80022334001431b8002232c0014319916222b44624317915e22ac4614315915a22c44604313915622bc45f430b914a002a184c89f00150c1e436800a860b21ac005430390d2002a180c7ed00150bee3f5800a85831fa400542bf8fce002a15cc7e500150a9e3678006854b1b2c003428d8d92001a145c6c5000d0a0e361800684ef1b0400342758d1e000a139c5dd000d09c62ed800684df1764003426d8a7e001a135c53d000d09a629c800684cf14dc00342658a6a001a12cc517000d094628a8006849b144c003424b8a22001a124c50f000d091628680068483142c003423d8a12001a11cc507000d08d626e80028467136c001423189b2000a117c00709ae0012116c00709aa0012115c00709a20012114c007099e001210fc007099a0012105c00309960002103c00309920002102c003098e0002101c003098a00020f3c003098600020ebc003098200020e4c009097e002a0e2c009097a002a0e1c4b90011070625b8008837b12d400441ad896600220d4c4a3001106962508008832b127c0044189893a00220bac47b001105c623c800882df11dc004416d877e00220a8c2770009053e13a8004829b09cc002414b84e200120a4c26f0009051e1368004828b09ac002414384d200120a0c267000904fe1328004822308d4000410f84620002086c22f000103f6116800081c308ac00440cd84520022065c151000902de0a78004816b053400240b382920012058c147000902be0a28004815b050c00240ab82820012054c1110001029e0878000814b04340004091816e0012046c0b50009022e0598004811302c40024085815e001203ec0ad000901e6055800480ef02a40024075814e0012039c0a5000901c603c800480df01dc002406d80ea0012035c073000901a6038800480cf01bc002404d80da0012022c06b000900ae03480048053019c002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x22e2389c71311711c5638a88b88ebb0c7c08943c1864a0f022efc3230bbd1d6e18e807e85570aac45b4759863600b2154c2a9116d1d5e191815280f7000c03d42cb859622e2159c2b3116d0ac615888b6855b0ab445b47018e0222da381c703116d1d3e19588a685a70b4c45c42c9859222e23a0c87911791cf600488a88e6721d445e46678cce22d2363c87b117916a643b88bc81cf039c45940e581ca22ca2d3c5a71165147e18e851e8b4b16a445945a38b4622ca21cc5a51165100633188b486bf197c45a4233801212ea060c439018229d40718a6b14da29dc2da8a5714b629141af8a2b065a28b2060c6c70802295c52a82330802295436380c106be291c51783fb0ca60d3c1ec838b0d3a0f344e088df138508ce5208a4504660d7a060ca2b018228b2396c8b50cc225743324725916a19d42a943bf8f5e15441df472385220a641894721917a225c32585d88e3f032406383128e3b1e644b9879e8e3722cc111805501c91c66576863315dd1c5e1e5831281d703ac45944df86361b5c27f84de8e1718ac1d04705894609bc31783188d9f1de43bf88c8859b22e416482cd04aa01bc18b46cd90b61b2e418897510551a7634e89d48803100452f45398a72348a364c5391a411b1e2008a60869f0d3c50046538ca62842362c15d02be0e92361c85110611b0645b803b00e20ab2179c1fb03f222dc18b824705e60aca35fc0a1044607aa235c1d11212075222cc46b08b2231a35ec6a50ecd1aee682885d1a0d1ace09280cb03a51ac660682df181d195659e8655167d1aae62e877718bd16861a483b90b42039a354c02b062d1a8e45b82ab028e0ab2350c6f305261e6a344c641035e0c6400283168b132df41a48b7a8acb2d245a58b3d167e2cc448c8b28884730343938c0e88131dec46442af855e22da201c6850cbd0fbe2af865e871b22dc15988dd055d0e0e42f85ab10550dde123840307c90d2e2338159086d0d2634488b4859f0b3c45c43338c02180c18a43318636137a197c5fd0bea0c5206fc7410e7a0c5206ecc0d05de303a005c3310d420cbc199835d153a0d2420483ef00160d2c1bb838314fa29ac53f8a2b071a03745168a6d0aca27fa06eca051432037c5168a2b14da29ac5068a0f01ba162445940df944e28545128a3b149a037c53143ef87de28d421180e31491102621180e308122934532800b14fd1a863028ac686632b6456b86a106622b22350c35d153211dc23f84478c0a2b121aec4470d421004532835d0812293a350ca7b0802297c52a8a5714f229b44808a6a88030d745258a49071a0d7e1a38a3086bb0d1c1f78a36868f100435086a306ba0d7c34e83468d470d3c50146a18ca6284a34ec69d1166274c28189d08d3b274402e89d28d2f2e240038b8a8d1f2f140028bc68d1b2f4c3798bd48cd719ac4598c990772325a335cc97076a3262334ccfd08a233fa29cc5391179196e69f832b1a81106e6a380091a9110261f78a3b0836194c1bb8a1687df102432d834f07dd196e3298a148c0b2aec45a86051579194e50680a3141d19365358a6d0b8216ec18c404389de22ac0214643863218f619083168c5b096c14882368c5322f439f85be8c430004140823f046d14be410881087270e4c29785828c3b1d1c290851e85fb0bf439388b68c37188c13782590631186645d861912fa1d9230cc75d117509be30f826f0c4517c617f82f5062d115645b845506d9177624c85dd0bd702b42f0c099062d177609885768bb7317462f87811175176645e887512fa21e21d2c30d074917560398077039d173634285a28b9722f444a887482870ce40a1833e8b9322e41d980570591171e33188b48b5f16bc18c42f3916e07dc0fc81fd062e0bc417988c68b8706dc0dc83128b7f221c43d45bd87221ec42c245b982b204840cc817e887707e409081d485e722dc21d82f3056516de0dc807e8b571b9c37683148b3b110c1e483e28b2f100c20283168b2b22e416782d311ca0ed4459458b8e5a1ccc18c457d91761a943d5873f110e15e2133c8b30b4a099c2d1457b891e0ab22bcc75f117515de0fc81f2815b07ac0f880ad0ae707ec18b457199c6206c672456f8efa1e0c18c456d839e23a40e9445188a2212445b45058f8e1f4c464405d80ba141445c45678b86171446445598a4215fa2aac0ab062d13163aa84c48aa722d42f4864f0cc1152e36d83148a7f1d4c29f45419a4a126c693453f8db61e6a29ac8b50cea14d229ec5470f4514ee2a587550f3514e668e8d1f111a22ea29bc6750cc114d645a85e30a8a1a14331452f8a4622ea296c2cd117114ae5798b088a532cf40ff8b3e8a4f16c42d985068a4b1f543d140ed81da22ca28ec8b50bc619a228dc7671175132e35c88650995146624181d28a2f34341938d0e8a2b338c672882110460c62077c0ef116503a645988ef01d1144e6188c448a2332941928ca68a1f217c41a450b9a52142a286c8b908ce0b32194c3291a65142e1948d308a13205440988c8876b1f741da88b88a0f224c44788c889ef224c34588a889bb17bc41844db8aa21e7a26cc5e30cfa18b4313440799c6101c67244d78e36251c38c43299a5a0ca469744d58ca2193c18a44d18ea21342269c5e7106913463a78314899f187c4ab8620899b1c8439188c8899722e438989710e21132645a85ef0ccd)) (q (ReplayFast.packedGroup 6 0x232e45c84f910be1272274c4e90629138e2718330918b115c21b48c3847e0c4a460c6bf117e175c40448bf893204e435f4393872216b41c940c38186031418948b1849e22ea457c8b7089200f415548ad83de242c0f848ab862a224419848a982f624140c048a78ca217a444484d4914b17ec1af48a386be256433248a18892049c450815f02f122862248127047e22340bc489f89ce0cc244dc1f9025a219a448c5f70be60c52446c15d06250e061d580bf070117a62f685e90629222627483308b6f0c3c06185b69107046c0aa875c910317e442f882a90fb0ab448f82b090f307ec04c81ee8f631c7c3d848758d361dba437c49b0e6521b618985c3022521ae1a4866490d3067401d877090cf07cc47a81f490c317bc42088348f4b0a1406287a48e2f0f2438b467f8cfe19b433147df806203140ab87588fb3048c0bf47c3889e049c0bb890f02f11ed60cc819d062d1ec61d583808b6f027c04185b68f5b00ec0ce817c8f5322f444385a88f4b00cc0b187588f43155c28f429b85360a7418946a78f6222ea127c24f0d4e22da3c2cc6d18a230cc61e424384861e0645d87ab0af119c645a85e30ce2199a309c8b50bee158c1af46078c26181c333477f9986335223eccb7191a11f2357cc6318ed1a7661c8c528d1b30e46264689982630a21cbc39717f919a65f38bfc8cbf2f9c60145898b121a3232dcb4316ad194e5a18b5c8c872c64596460596322cca217c42f161114e65668ae4805b00b456f44ad959a2b7a255c4810fb231e2240c4790f86319223cc4790f6a313a23cc4790f5a30ea23cc4310f5230aa218c3cd0f4a30521e6c3970f422ffa1cbc397079a10c42408bac872f0e5c5f443cd88f20f343c28b6e88f311e43c08b5888f311e43bf8b4488f311e43578b2e88f311e434e8b1a88f310bc3348b0a885f09e43028af484f300b423c8ae0805b11342178ace801b003c006831b00ae09e401642ff85fe1ca439582f50c8511d631c81a70d110ef645a85f70d0a156c32f4065877a01921eac47507a904f6256813c80c712b403144178956105a1a3c3470fbd0e2e1a38a5b0716196c539444d868e11343298a5c8a2f145c29c47db8fb614e242ecce119e1215666f8cf0909f3384677484d99be33ba424ccbf199d209e6418486904b316c638481b98b231c240ccc5b18dd205e62c8c6e902b30c462348139812307a3f9cc0b183d1fc66058c208fdf11ec5f9468f8d1e2fca1c4cb6307111fb65b283888f2b2d943ca47eb96762d323f4cb3916991f9e59d8b4e8fcb2c4459247e396262c9a005c00b16011f860058afe8fbf296c22643478fbe0d1c51947df945e291a20dcd37083511fe69a841a88ef34dc69d44479a6a34ea060c0c115d10ee60608ae6801703040058aea86bb0ee456840c18fbe111c23f847701820d7454d47df87722b523eec3b915a5106e69c841a865334ac19445399a3214e2364cd170d91145e67d85168fb733e428b448b99ee122a335ccf50915121e64a8486890b324c2424511992214443358c9e8a23144465647d998c21f0e62587b5986e1eb661387a998221e965fd87a1872e2f9223dcbb308f51a3e5da847a88d32ec42344461975e1182346cbab08610e5e240868d0d1e2ea41cb8bba8d1f1a3c5e4468d8d1a2f5a1c4cb7707111e565bc838887f72dd41fd469796e60fea1eccb7107b116265b683cc89031e14240869716d616245bf46978d2e2e323c2cb550f032d043bfcb2b0d5f2c5c34ecb070cd32bc4302cadd08f310bc565444d94e20e2a217c65b0c0a11e42268a9314de10ba302c605157d196e52c8653945e290a1a7c9c3069d12364e0834e8837123420d865b1a89106e20d8d4c891b1234329865b1a85194e20d8d4a8a2f145c68586691a05145e28b8d128917122c68486691a01122e28b8d10890f121c3358ca2890f14446584485890a19ac65044858a2232ba23ec47d0cd6327223ec511195511ee23d847d072e2f0a23ec68f17a111ee3468bde88d311a423d8397178111ee3478bce88d31a345ee446188c211a41cb8bbe88d31a3c5e644618d1a2f6a218c43108c20e5c5de44618d1e2f2a218c68d17b10e261c484310b122e1a218c69717290fee24583fb0b122e121fdc69717250f6624383d90b122e0a1ecc69717210f3624283cd0b122e021e6c697171d0ee61dc847d01822a5c23443b98c0a2b0a1c5c38b08f611842188a9487171814560434f87f6194c1a783d907160f3434e43b5876a0ee44594113863e058409981128813317462f85db081114be357852e8d23000437286b50d211de619588a687df22d434283ee8c5b000431640bb863e0f1c08e811280ff0c7405d809b00fd1dd61f788b48c3b0c7430e4773863a027c03f45b7863a16da2dfc5bf117915de09685768ab315242ac44cb899622e227bc675116912ee00484f689670c7c25943ad88c600241d684a70975010e02188b6896316044a48586888b0e3c1958445094a12c20a9c147029e0f92097c323080a04bc0cc812302a51dc60bd890302f903a607480ec89af135c45c46638cc622d205cc32101711dbe00086908ecf0c9c43747118e2222e23b2c32b0961199633288b48cc3198445a47638eca22ea3b0c761117512f63e984bc8277175c09d4237800208da3afc76311751c2638488b68e0f1c1c45b44b98972) (q (ReplayFast.packedGroup 6 0x49c0e549f98d4a22da4fbcc7f090927d62d588b893e7216c137445388a61d924f8c8870d8d27be27584ed0555259e27d896693db254c159462f8c5e1892270c4e10661238e45980eb11c603b2413c827109127ae5f18bea85db02f40ab891e85d30ba417688c6885f09e4217852b03422b6a077c8b301d62394077407780e601dc0e8486190b221824f4cc6713cf25e463d851093cb008400c8573012a22b2048c0ff0b6a22ca045c0890122074203ec07d011607424a0c58312821612315c62f0c55278e5368a6b01fe256445949dd80fa2772176cc0d05da303a17cc69f0edd0ba66078c0d05d20be4496c8b9084622da17ecc0d125a303a176c2fd05da22e2357c6af08f92786377833292cb22d42008661069225940f849df935a152e370854a93bb022c0e7471591721f54280871493b722cc3ea85a293b3180441549d78faa25363d787a28db30604470817e876f22d41af894d0ccd0cbe42c83b6852f216c197882a85130a5c14488b90db222da0a6c14d062d02160e6808503a527565988b4693a700dc0ce81828ae707e42b9474d8e921d3418a492391720b3c491852c93a322542df49498e7e2522272c4ff0bca139419849cf8f6613ac2c049cd8e7e1ebc3cd49cb8236060a263c4c71169272645b84410af5271e04e875a9363104418b88211361271635186c1062d270e4b98cca867b028419e49c184aa0d0a4dfc53f0f361b8426a49bd8ac6158418a49bb869a1e0247bc0e511ee039a4aac63309450cf619f8923067915560bf896b0aa9202e4088955101526e602880e8936f028445949b3889226ca4dac00306aa0c5a4d9c03d02f115ee45b827d0af526c600183188d6f1adc3b744cb8f9a132a477c1f311de07ba4d7c213039926b62a887b30f3521d636d887493571bc437784d493531b7c48749a7908e20d210dc21b039926861a486811341269643283ba9347178c26346718ce222d24d0c0a103d5267e448835e933b01b4033817c8ce31a04338499b8142039a4ccc39900ea03924cbc9930056050c18b499597ee22e460b8c1908462f8c3344993916603cc04b80ea93232bb457781a7035e0c5a2d7c3b30b5b028419c417b8b5a16ba058c179016205ea4c7c6d30f661e724c6c1cd016607424c5c5010871262607b80f9118d261e12383e0930b022c03e81ca9307156c2f6898189fa22224bec3490d0207ca263c55f098d25ee19183189273093c1dc876e922722ec48987608d7722d42a8872c8d2b1aec34a48d18d7624e46598c1d185e305c46848cf8d76233a413c939104d11f6659893908f9144649c85108fbb04a43ee458991b21622230c8d908c111a646c84688fdf23643f7435d82520d72060c12901810f3609488d9069e0f321cbc34f025223641cb4479869e2364094847888630d3c09488d9086230a2016c34f025200b2217c129069e10ba13cc129069e09e2226c129069e1132071c129069e038a3f2c00b0fc91f8e00587e28fb71aec3ed45178d76145a245c6bb091519ae35d866a909332cc424448592721212243c939190a121a4bcccb3197525ce6598cbc92e315242a68314849f093c45d496f826e1d724b6c313074a097c19c496b82f201a40bf4403880622d24b4c8bb062a1e5434c857892cf150c2fe889e92c714a45a44961906e20f4464495f8d6a23a2499c76112ce1d7a3cac7450e8e0c52347c8b3017e03aa1abc03d04261f0a17fcc0d05fe303a1a8c35106ae231a1fdc8d9127232cc35d8b290a52190c5a3865316c20fec3ca84690d1e2fbc4098c050a26306c40b8c2f104e31044248c55109a31ac3ed8c7f065212144998cbd0a16332c3648cdb19d619aa4aec281050e0c4a115c8b910be08ac465495994da16d45354957893204e40f6495385b20b6c463494f8f9a1e8a4a5c48f04ae0b4a047c08f0af125263d5879a928f021c4a2c1fb03a924fe3588c01127b2f845f5493b982e30643588be10cd11f8619486c90a1624ca246c33310550ee636886d70629002e09487e10016068456d400b8772002a094ca8f02522a421a7c93b069e13bc246493b916e1234020834e91b3236445d493999121f0464349339a7a106a498c55d09f62222497c719159124a60188443124b049c0bc47d983321f62349c6930d5a1dba490c057123f00c43ac491d8b4e08f42d1491b8b6216cc46449139292146a025c02f00961d62461c44f024e1f0c1f1803511851c2645b87070e1213bc228817891ab0e9c45c885f11a9243e42384d284bb097411b47c18f8222ea486c0350eb1241e05b831691a330b46218c5511a1235e46b870885cb0b9418b462b8c560c6234accdd10ba233c1c5cceb19da101c6698cd6868f1a543b740e3868e038c1c54905982e24065f58c0083432bb40d08aee91ff31741ad8c5e84e7173c40782730c4d23f645988fb8142039247ccaed0c822bba479cb15163923c630d861e8adf31742b78c5e84cb09a4132875e91db049c1f3482d908e20b2475c51b04d615e2474c6990edd237e14a828f06252376576863915dd23665d2824f174d23464128785104e31fc424848511a1235e4a2870691ab22e41da83ab0e2a186e28088b284833154635422b8456087c120861a8fbf01643ef48d39076211446448d1909a32f44678ccb19b633aa467c7db0cd60ca436484470a1611fa466cb1d1661) (ReplayFast.packedGroup 6 0x24244b280af0baa123a54ec3e507c60694248848912a61b1c003820f1126223c24d8275030605fc020857f0f721efc46988c9103a2a7254fc8b70912120c550848309120b6454f895295430acc1c28a0b153f07f4107846a953b18c43b34275819a02dc2f54235910e15fc54b857904ea08d426a445d916e11742cb8a0b06d92a6e45e81270842106454a4a998cfa100254bc887106a1fe42bc4a95912a1b1c2df849107c52a4e32786510b560ccc41a4a8d952622dc54682b295271ef4277857e82df05bc2108419024e0f92533c2b30f8222dc2188a67055d22be37488ae8ba7174c4044a918d722042547c0490eb12a363e08a6693db282c4f64a8b8f5e15443cd4a89812a039a08ec11d0eb92a1e01a80548e5704ac3ae42bd857a1cac46548af8f5e15444a74231862a25c427f8231115506961f181a507c910c645b8391115d0f365388743054a0f34344894308611f862a085170fc12a1644388ba950722f439f87a88ca7194c1ec4a818bae187a53fc44f02f1262e45987d51315032e0a880cb062d0536046806f029929d6352851a822b04543ae494397ee0bf45fc47e394e22c3c3f14587908e1372106c5831286161a104c20d04120c5a118c4e7046a08c445b8919089e0aba538cb0303762c124b1cb29166a258a484c8b5080229c453a43e987d224241f24a7d8206039a53dc57308d529e611f871e94ef1c7c4594a758d0a22ca539c03b0af51bae4e18cda8dcb1b94375831494e326842004a6f8bf21b32446c15f111929a632d8588939322dc18b80391391299e020857e94cb09f44a988c708ae0b4a531c0af0196219a357c68d0d5d23d627f849c86830d0447a834293ab2c542948b1d13a929860938a5e854f0a2c153880a94bf084c4a34a2d8aa2297a089c11f022528ae45c846705260b2213cc2a5116629544ac827883eb15cc0fa444d889a0a96515832d145909de13b82a5101523b631f8c0490c7110c476473d8d0e218c39e46dd8dba1b8c18a45c78626027c19c430b8616171a226c44d01c6256452b451b91761eac28d4a5f8cea10022f2c6e10bc92976123837712120fa252dc5850b062504020821702f1282e1c28a0a92f70d543be897a94b300dc02281768a9f13fc2a745ad893216b22a7c54f113d294e13084990b5d282645a86730e5917c660685f1181d23661ec8b4716b514466068a09181d1206036804501cd0d3e44088b4825325cc288812911b20d3c2408c7c87b325cc1ec447b92e611ea2c4c9730b111a5e4b986968fdb25cc3f6438992e60e221e6c97307990e5e4b98396886325cc2184a5186e60de419c49d78a8e275a4bdc97b062d293e2fc86850c45233e129823690bb216441946958e2e110421b457199a612ac66d869510ba331c4678cc10ae233aa02ac0c900aa1d62526c8b50be60fba0f2c1e503be11aa03cc34300f20ce2525c7bd09d615fa260c8bd0e7e1302479c8bd0e961cca202c125080a0f9a32ac6ab189115965a485650caa23ca524c6a707221e6c39f88ba948f13ec510462f89f218ba137c5010d0a09ba522cc0d0e56303a338c6450ce1290e6738ce90ae233043bf4a2399c633944118a2281bb303460780dd05c928fe35387ab115d28f604380da947707e40e94a3983a6073c10b834d0afd285645a864b142907f60fe81f7118d239604a80ee826307e409888ee859f22e416988e5059d28de41c88531069162e606858b181d28d645c846d00b60b22519c6df129128c62b08332945f216c20c88309453123c45b4a27917a28343994a2581420eac19c497396d2085c5b340c192e6030448a8ae28183030457d491595da2bbc48a8ada8e87309461187431175288e67189b119c928862a6889e81c3073407081ce8e8312443a043cf836e0f3c4b74a1f916a28762fc83b69437245c0e54a19807e084c0c04a17808a00a40c04a15916a1a042fd835e942722dc220823f0555138e37084e28aaf1b7c42d883f1069147e0af8920833f155c2ad8314817322e402d83af0591022e0cf819b118d01f6290851e80ef01f404580770171256e419895b1055284645983ab0055283e564853915ee2be40d08adb0959231634c80df0edd10f621e88c48a07319c63486ab18921a32269c85f09a5133e42d84ce80bb140c02e88b292330cc444f8918941b1cfc45d44e58b561392505c38f118d246602088b68fd712440e647e78fd61f9c59e8b3f166a24645944a078f561cfc3d148498022005c1d2825b074e0ce2398cc0d181e1ac439888b6890f22cc1d283ab02861aa2034c3e502fe05e4034859688c3121c42443d987b211824b9c0c115f912ae4b98ccc88fb14446318c7c88f711f446c834f025212aa234c46911b211ec5fa497988d22fc231fc46917dd14462888978890b3204242463b917615bc31f863b08110a5e10181d70de20a5a458c20b0b5622c43b7495f90b6243a498c3a7076a0ecc50388b28bcb17944984921817a2482368c6d112bd23a636e88e88feb093c3fa812709220f8a33fc67f116921de45e888710ed259e371896685db01541764a098e5217c4395897a90eb1d4c43a49b1882626c2499c9331175097e1e2830d04be1882451c8a3116921f643e88b68a731f7429c4a078f5e151c3cf4a05916602540754a038de21bbc18a4a01912a1b1a4ffc171118d27f632385a893f7)))) (q (q (ReplayFast.packedGroup 6 0x11ee50189cc868f1ab41a344798daa269a239c70b063213d4382447183ae139220bc649082d119645a85ef0cc105b645b804102d900b656d802c848b09142c1445d828602b2222cbf9117222dc5f186b1120910f63d7857e882f14cc03e42a185421dc2016c02d082d10be24587e0884f23fc18b842198ba0d5462f4419907e1b5441a441781c224bc0da441597f222e45f68c0112750fee39a88ae87e314143d143eb98ba317c47f89b50add0456095811487cb1a942bc43cf8d3e1ad43b74397893616fa194c6390c820c62192c11b079d082659e8209167d093650187d10f450926279833309c20c5211cc23d0b0a08e41248622847b08f41268622800f001c45a4309875623ea180c12703850bee37489d685f31ef44b442df928216142778178805f00bc54742d98b2205ec2c989f2857b1b7c2fe854e8577207440f88c8856f174c18a42a589fa227a11ac729063108c645b80350eb20aec15741f384a2232a0efc4ff1231071e6698cd7148501a6364806882db0aac157816d13fd001e2a880068387124444383e2800f001c45e86470981001e45e873f000d070610b866080bf017402f41bd8a8215c20daca71054a10ba094c74314e20a9409441b38e860a94538847a83531d0c2a083fa834b1d0c2a088d0831b1d0c34441878e8620520b8c7430a2505be1528a71072d053e3a18a71054a25cc23c402d854a00b2071c2a501c50386538852a81a329c43f2400b94e2002c5888b26819b150419440698a82142a032c743185901865388b0e804b29c458640098e8630ba003c8bd0842109c2148425000e05c421e816f117217e43d4864f0ca216ac0c38230800f22f40938421083206340038009004a085c33a866f0cf2195c32c88bd024e108420c86510c9e1b7422e83e3091212440d2864b037610a40bc84ef02fe216c41a86c71072126c0e38507064a034423188b909be1b4426a4025824e1064210814e801306a40038429084e106445e8217024e19d40bf81bb0c96193c3288659004a1244244848300c2195c4b5866f0cf2108442d86c70936002445e81270832108454a400980ca22e42d5883500d222f40938419084e20dc3fc89130612002442d834d0f5e2a5a004c1d503f608d400489610d9e0bec15c847509ae201424a406987ca01a406681c10386077c0f981f10bae028447840cd816e22e445b8419084e216c11a847108e6105c07082b3141603340d581f30bae12520d4c127083210840a7418d939a1bbc37884d506da13543d483e2830f1ad417c40d183fa0344463414f86da0b62070c14f062e105419087ff1046208415e831880d30f941f8806880cb22dc231823500ca0acc50580d1819a06ac0f985d70c4d01964a982d7019a068c2f5406188ca06340c386c7046a126c0f94025916e108420c842710b60f8c1f581d3039a111413a81a9046a0d343e0846313ea2a5a003c8bd0eba2a6c45e812708421064213842910b61cb40dd864f0ca2001c36e845d07ca0f8c0e385f909221b743de81270d8e243c41a849b037a05e40bf896b016e03441a6852303aa07ec0fb8573019611d40d9814f028a06d403280250da208c2012c8b912620cec16880a100ba009403040d189de1b742bf857912d2034406b86f7113e259c46a8630800f2a6c09384210832109c21481bb000e0d342fc80e109221d9c0708483091212442fc8007069a06ec45e82b70ca2193c2d58427086222dc09384190852216c41a86c70ff2126c4898309037a075428481f709621efc004830105bd1efe2fc88c7064a0b7c34386628ecf0f943b3849b0d8d1d9e2418489116e06f40ea82350752077c01d82af00e2060a3aec9cd0dde1bc441484d50cc118c602e80e8838f1244328864f0dba192c0dd84190852216c23386c71172126c368833309aa2a4c44f884709fa22cc35f80a1030e22b40e3817e88bb216c41f85f910690db624885a885b321dc1f141df83f622dc2b980cb029e0514157833b068600d40ef875d074909d6159836d029e15ca11ac1f7116e282c1b682f2837b071c33189650d0a26da070c5f9000e0d340dd8a9b117a0adc328864f0b56049c2108419084e216c1f183eb039e03844438937035207ec41a86c708ba198c3fc849b0d0a19f43438909111e22cc4b085d703be0eac406826306761dec4894007837622f432582b70ca2193c2d584270862049c21084190852299c00388bd056e221c36388bd10b6194432785ab0bf220d43fc8887084e10c411a89130f720c2416f86870801001e1f283e302a612442fc81bd05b2083c00388b710b61b1c41a849b0a1215fc3e087b90f7e0db413a817f1076141a16cc4270862106416c43f187e221e2284c0410c2a05e20dec8b70832109c214885b038606f453185eb06da00ec03888350f821dc430a857e85bf17e454c896085b3120c16c419b841e066c0bf42d9916e282c15580410f5e15fa15bc8b7024e108420c84271172118c39681bb056e0d3454f83eb039e073407081a9042a27b215bc8bd084e108420c88b90e5a06ec325842908c610c445b812710b6299c16e82df05ae2a7445e88b905ae0b742b982df05b20adc0dd8421083217e449881270b7e224c447849b1542106445c85f90852118c093885b0912120c5328007041e08d43dc87bf12c214244648767035618c40bf4aa187d6) (ReplayFast.packedGroup 6 0x152420b44a989522bb2124c54d03ae0922105c6db04162312152c6d70a860a92234c7ed08d10e261c4846888ef1fb43f7444787121fba066c0cd08ed061e0668446801300240c3475d8012310a060c0091881018606080608d2f2d8434b402595f20092359c6b3117905b60b688ba813b027445945c78b8e22d217dc73f05f511e642c84788ae315c445d447183ce11c23adc5f7148d1d6610388b08e87081c1058938801b02f4006473188a228ba338c67111691cbe36b898289fb1d14474440f89fa22ea206c40d081e1282278c4f101c91ca645989890d1d0f6645980f5137101fe041807e87470e8c0fe42bb857633921ccc05102060e62065c28707b1024e04980ca8e0f055c0aa831287b3055c54342a187b2338a048c8b301222a2214fc29f0541009e45a802710b617e445e88950bb226ac4154701951a0aba329cb470ca5092e12584b08def1fe43fb891285e30bc42b946cf8e0e25d438046c98fa20632070c0e10c091ace44286c68a7b1b7c3e8853c849b1ebc2a3824c82fb05fc46d817c8d5b283c0124065983201922b0c56114050ad61c882b484bb126413083a704ba0a3c257465b94da040c535463d86460372053c0a71165162632d85888a2b338c67285150826104431e454f8a9e22ca34fc5d7101d1a2611180e485eb1ca417a858902ce196e19c865a8ccb2f8c45b88b917f21ac429942ff91ba0bfa11acc0d181e291411a4245848a15fa324c82313610bf603282fd1329009e42d80270c921b2a0a6c8b301420eac24c88b904c22124257871f00ae0a540a680e88c9317e445a4645980211122f0c7ab0dbe1e6a1accc5d18be0d4e1a98359118d16be01e8a7e87db2d7c34b402790b622d401385f91055009e2d788b5004e0fb445e88b50f5219443278a0287db22f41f686510c9e280a1f6c127117a16a41b6830107da0f822e3c6450ce619920dec35b037916be22788b68a172bdc01244af874a171a12ec261074a09742e344a988ea2bba222cc1700c9009e11888b514de009a053c2230761009e45a88b9004e216c45b803d117a1424109844f088a17fc41586f30dde1bc415780a709aa0b5c54185a90ae6124409383e1039605dc05b8087091d1116109812702f10bc617881fc882b245c0f643e5836e04cc35f43d98b2233921eac64b076d074638f89c6839f073c48181d087a7026445643d1915a050c2b9434384c6202219cc0e10c8507be05781ee8653303460787310e5e23220edcc5d18be23fc0dec78312f506b654081ee8353305c0328c3c834b076c0ee833883271054032416d910e0f920a6c2d1029a0cea0b4c8b904aa0b5c168416795da2bbc4c883210651059645a8681143904f601a817882770d0c19f82550bc1032e040875a813f027c3b9814301020c5a053c8b700760b741574027804e029c36f8a8b1169029e45e8d15004e31cc564835d01821f8c0308a41089a283c0128b230fce334c6248cf3116e2f8c45a83bf15161424390844f11722fe437886ef1652258c35884d513aa1fb42d4887716c21fbc2488cc10d2e204c093863f07c2301460d8009030e04ec45e8027014e22d454586f10dde135443b88b7089e16a4248812707c23304390886f0a160efc45c87af09b60ed428485511a2a31cc66981ad019606dc25484af07aa0f44088825b0b5e0ce445980a30c3a293423d413b96a22d6c1ec8beb088a300403281a51886339462a8823082620943c283eb104e27dc0de89e718ce314461e8c328197049c45c88e70de62fe42a888b70f5e032c5948a41089a283c0128b15163a2cc4564835d0182018459189630fc61f9c67985ff0326070435f827902d1032e434819b0196085c10a81c110d6278444d85eb0ab210340b640cb83a61acc45c81fb0ae6123c12a82d0814f009c0538a6f1169029e45e8231117224c414b87af116e22d42a884db151614242fc844f0dde13542d488770a1621bc0e08491024e0f8406585f9014e0fbc50f88b30a0602bc09d813d02ce0f4c0b2801107a1032e0bf896b02f202dc01a80cb0b860fbc0888688819702140e681d3062e0d34065800504aa296c16c89b7067505a60938b15116e1ac45f18c49010a1acc24782af007605a4619831715da108420880e119ca06a22e9c45110610d3e2c883e08563028438d4289856222da118c6e9069d009e2e98027116901ae0ce806b0ee102a624488c6804f22f4284855110b617e45378297105620c414486ef08a213542d488770a1621bc0e08491024e0f8432481b9015217e40538403143e22cc1a480a110920c4c38f8027076102a605482310806170c1d286899166096c2d74649824e22dc1d381d3010a1acc13a848f06c60abc01d80cb138215ca31cc25b046d0aae45b827b13d908c645b827b046200d41b582aa8bfb111403242b185662384158409d818e027407245d391721ba41a74593821e170a2c8c41108260c5a2b8c6a5110e23aa281c3490d02268448b80a103d913f661f8c510a0630ca198c19f062a13f419844798bde11e2006c0330019153e05088f689e30d241af44e389e2138a0c6c7ab0dbe1e8a0b7c16f079a06342a0c6b117c10e561ca87648a6719a40c6452b8d321ada289c8b707220aaa285c8bd060216a2284c8bd111627f2279c4b507e11396374883489c3226c2f544d7812a0c5a24ac88f0d8d)) (q (ReplayFast.packedGroup 6 0x65e096819691e722d444883ee91c3083c0e948af842615cc03b81210ad91676093859c867f1b4c50342cb924e0b2a039c08900e60cfa03ac08d00ea0cfa2b2cb1d12c62cdc2b2439d80ba14041ce417d8886049c3da815902f916b61d285ac908f1144423817e866316ac19848a9917a1cfc2d448a7833a00dc45442bb8576338a344c8b301361a22439c313053601523e6c3c30b2e218a3ddc71712611e9645c82cb12560b423bcc8bd098a16a2397c21713f51c9e09686be8b67085c09381788b63154433082171249163e24d80a1028514f63258732839f06ec32381ce8a4f22f43a585ca89db1ecc3a5853c87a722f444a88f2875b084c49442f1889e22dc36a845108862172081c10304fa22dc14986f30aa2252445e4103917a154408185ef10661c94328847a855f13544374103855e22cc02d810305e218e405381130e3d0bc61e48726855f17bc1d388bd0b1e194432781bb09da1c843978527116e040c49b8675126a119c48c889b0ef2126c449888f075a0bc415784b10b6216cc1e947798b1e22f43bc86c710fe2214328864f0cea24dc331867f0d16280c3d788f10f92232446987cc8ef31cfc45e458f8bde19d445745278b1e1cbc33a893709d612c445e87bd0a4e1cfc3dd458f8bde19d445744ed8e5e24dc33a88bd0206119c39083a70f4a06ec32786510b1e22dc22085ef0cfe2464200889b0d1613b424d888f075a0abc25885b307a60bc2276c1030b1e22dc22088bd0e7e22f418086c687a7234c2d5885910690bc644d81ed11c10abe45b84ed13de0abc1c7848f05e20f4a2c7c8bd0f4a1cbc49b867509d61ef425885270f4a24dc397867509d612c42c787ba8a4f21c4328864f0cea17bc42387790dba20d442885268f7722f4328864f0bde211c35986dd0d8e20d443f885110ae246a2c7c8bd0ca2193c33a87450f2a17a4200858f0dc6229a3d2c6750bde22ba397c94107920f2c3d28941117a1eec1d385b70e2e0c6c02c895110e61354397893b1455254649b868511451e963d288b68f7725041e588bd0bb216dc38b831b0f7525060818113128222dc31c87a49283044c49b88bd020617bc31c83a70b6e0c4c18d805908f228ac13184fd09aa100a49dc263041510fe4688076872b10fc2528219072924e609389ae926f0cb42af88b300b6029a3ddc4d50002193c3ca872f09fa098c1d385b70f7628aa177c93711790b9617782e490d714b40a082c884af095c1fe48338cea21aa3e6c85110691eee02c83128dcb13542d44639861a18e20f6c2d703d913063e686e50f450bc616d82f085cf15cc17381fc832f05643da819687bb147c189421b8cee1eea0f6c25505a5051e10b821a821b098c35c80b8820722f408186f3052609f445b873f1359040e45e8467020614d4459805b0766051c086873f098207b41ed83dd0e42028411180a701ce0cb41df88db106606ec44d89dd062d07b645e873f11660ecc02d88b70f561c8443680a10446029c073832d0cea273c4df809110de07b2419c67508c907b609681f903d9043629a8103021a1c9e459805b07961c7c05344c1917a191c2604581874e016c05082230e3e03c2081c8bd020619d42a885530b02194423d45818cea1aea08bc8bd0c8e222c2d440778ae601dc18b4103874e14d443688b300b6029c111809d0142039c33a832d117a1c94081811314f1024645980911065040e45980c908ce016c0a38223049e22dc52587bd09d614842c087270122040c07e8317022e1c7a49bc8950bb1044e0db811292630c4c2e181128f4b16dc3d28312924719d44914727916e02e439383b90329042e2b9810b03f9248e4b8866092330d2447b490383f2240a487c0530a59240e0fd89c88f771eec48149098abe1f4448444db876a0ebc26d49098a96281a397c72f0da2135210dca1b0435241645e873913a1240e442874e91f727c445e40d981b2263247bc6750a8a198a46bc83b106905860b18160832b235c45b4189831206543ab486d9166016c11188e8822f045c43648f194061e8a03bc08700ed051e09f814705a9239645980f311c923460fc88d091d704fc0a382ce91d322cc1d9854e91c317ac46dc05311ab0b74491416182c20c4a468c1250ad91e9602c87a48e4f016c1d780b90e4e0b52462c8b301e62812458c8b3017e22cc11180a10756265a457c66112a2199a44fc67310d715443304697968e1a5a419c103062d171e2a285c6903f306c0044027800e009a40ec42317c5205637f8832901f27e4381480d842626ca31cc28f0c711ffe06e83210b15191645c8bf90d621912049c0930625186e10989248837186c4ed439589120e52066c0cd08351fe634c8780856b112415a47ef8a02099a15ac03d05691fb627f8a208fcb098c35c8a248a4b157c292448598ce12123f1c40f09091f864bc8c048c7b18f42c5428b85160c62334ca6d0ace29aa192c15d064910c645b8285086111fe44a8a90830f061c23f4637916a191c33986ba85eb088c05083ab08b901965f188b7088a01946068c0f05ea19a211ec23d063118d631a863711911efe02e86248f53038c25647679836030217bcbe105ed07be3b3857303de0c5a3b3c1510ecb095419d471b8756028447143c18e3e1c6a1c3c3870781150e57681ab15dd0bde32f844500ca108c5fc866885e307f417b82f0882f) (q (ReplayFast.packedGroup 6 0x22cc1d786888ba317444d2482d8b2e16443a943d58d020f52324c1fb0c911b7636e882c93b720b445b40d98942035406c46899166016c34446cf8d9e22da361c83b0d85275e4718046823b223408e40a79166016c05349d584aa052419d48e382960f8a024c8b3062e128402480e88d4b093c35284308c8b157c19f4453865a198a17ec64505fa1112049c25b0e3d01be1d28092809b013403780e8873f22cc04b807511c5087650688bc83a30e7c10e8452802b03244594013802a004c0e8443b842610ea2fac8b50bea193c201451194da29ac4f185bb0a212746196835e939f214441c88348b070d340418582938f22cc1d580ea8ef731743bd8c5e8a832fe445c87f11026150431f49c18886049c0e6834d11ed0d460d8835085c70b8c170439b91720e9c1cd49bf810610ea4dcc0f5006e036a0b6c0fd1449050645d816d110e05023afc8bb0c321d7c12783008eb71b843ad48898ca21e822bcc0f3147905064448578817322e405c8293075e016c0a0850c936f22dc01e844907220a1435149b58e7e22ea4cac8b509aa23ca148c8b904b60a44164498d932a22d238ccadb0e3226324d8c56507d910f62a8843c935f126c39949ad8de6010c4e6453b8f6614ea059c1210166074a016c02d0c85269e44982729347126c20f49a18cde19e446449978bae126c40447f38bf2216c41a45578bf2155a3f8c7f10fe6250c60242b78daa1ae425982b6895b113425645d390b617e42e949958bf20fba4a6c73512992636571850a921f268c45a48ad91720084011890e835b22b40d64933869a15f2272c85909c91d8636985248e531d84499888884430884394498994ba15ca4c1cb35169125fe1d381ec921f0e9c47347798de21de244ec33312dd220e328864f12dd1e7e45d86a70e7e1e7a420c84109b902ce05980b502fd1f7e099888286e322e4247846d121e1f7a15bc89d06e20ada4bdc6e911010f4e45e864f07a525d645e86510a4d1e763ce897f0f3525be2d5841492db049451d495f8156060a473c8b904f6239a3a0c49b0e8116be09385ae929717e4491c85b105509fe3de827e8e871ad43a1490d892216a2027c8b3009e29f2483c451088220c2152c603054923de52d82af116d233e36e895e8e5708ec4674537810a011a08cc1190e55047e08f896e847b09bc11e441b91661a142af841a88730c541dc84ba84cf22d42f7853684a3099c21c8251063121de39f887691cb22d40dd85f907dd236e11f859c915712644b6413d88921c5c093813c913f1a141a483b09113093c218487b892222ec39f85a88bdb075c2a585ec90e7179c42d8830881b10344c4484b82b22032423c0850f990bb614e82ec823b0c4c38b811c906706640918182901f02840fa47ed916e1eac40747df92960c5a287c6e90a1d1d4e42c847e882b216441541eb882a07aa246c20303ae0b1e42c848c858b06ec39940e5858e0b1407245ed8bda222239dc011001e01742808a7712191cde24c84ae897f140443284be867f1f5419f413b874e04ea119c4a704651cbe13186b906811c2602088b68753131445e4233875208ca357c3cd0d5d134645e84d10b95082e131820a8df70c5427d88aa8997132c45c409f8372027a048c5b50121093639a824c832b0654384416182c221ca371c92311691b2639a86c88493080c124467383ae1b8a2c7c8950b1d16ce47288b28b6319cc397452b8cea16ca0f6c1ed1171147e41988b48a0b23dc45a44cd913e22d225dc5f70fd912e646d88b8856b0a1415a44b38e6e14aa21aca751175107e43d88bc883317cc259421b9096086a089c3cb0225105e14a87de86fb1d14368407f837201fa14cc2990a3d0dc639d84168417080c1054331940222f216fc01d0032264200fc023003e264215ec5c303e90ac63eb885709750abe2c1821705bd063e15888b28117216420c4063898a0aba02fc4970926022a023c3e7120e05fa021c8b50aa2010c4ba8293117222f414288b70999010e4ba8293117222d414288b7053a22f42fc885f083e10d41b8837d0de626a441a8043116a17e445c885f07de1c54328864f0df60cc2021c8b3008602844ba8285116e1bcc45a85f9052622e442f8835108626a451b88bd083e10d41b8837d12f622d402386510c9e22ac01f861a808f22d41af86870cfa12e444785d91175010e05082bd09aa070409384f10b62285c4238043031e011c031805e899b1d4c36888ba897322e42668505097125d63798975116e09ec45a8881117125ee02e84ff09aa13c24bac8b50bf21b324b9c2d3009a0b224b1c8b3014228424a8c9170399252645b803b12910bde17b88b68a7b14f445e494985ba21f2473c48f0cf51b9637288bc8cf722e416888e705a5173633d874e885f339c68a842e825f07e4097455b916613ec2ad85cc920f25ac48340b991720a4c05c43d587aa22d205cc46701711b8e371833314411f2e46487cb0e21171e2e388b4928306ec323843a859722e4236805b059628d249dc887115120b62f7882c926f2164374895a926b17ec45a469b8d361ada498c85b135112ce32784b29257028445648e584462392494c0670052039a493c1fb11dd24963e488c88e030e34380491b916e112400c801b14e5246645a85f907dd0b8617081fc80e301c43d24691862a131434847238e7e0efa1eec72307b9) (ReplayFast.packedGroup 6 0x144e2ed877b0a25170653685c114d50f0645980a107560f02289c6350c750a0614085128e9b2fdc45c87e10e99144e01e844f047e144a17ec255115908d65f68c0105f90376011802101b9087e10f822904691d8e116822f04691d8600c801b01b91d363b3881d0b41103e20789e68e130e7c18b40e181c21a9a369c8b307560cbe459822311f909c635c8859102209c41974039916e09ec16e8038832f065c18b468991661c7c344831282c30584459434b85260d2a368c4450eb905762a8815c8bff1b7c3ce45eb8bde235a060c7e1018116865f584728a7f056c0ac841488e718fc239453b8e9a1b42165c85913b10a9e1da805d0e1e0a9a0d7c6f51029060630a84dc82d722e413083b3059501b6196846480cf126c2bb85ea808b1ecc26287608053011401d88b7005222d436a888080531c24022832d007622dc0338029116605ac4c787b30da602842d088bd0a7e01b20b5c045007622cc38488b5018e0cb445b844312d6223400084bb117a13544528349014224a20aec74b0da101b645a84bb0a7613544cf4045916a22f40c086e902d625ac03680450e121d8c45d896b0bfe006400e81810f6a217c374806d035e011438488b302ba13fc31183490142039a3b1c32d0bfe22cc1af83490142039a0aec32d09aa2204000815d0e3e27320b5c16b08a2162c42f882f0bf222d20c0c1810f3605da384c7090ec606040bb879b8886217c2ff84c28ec7011403680e88987113c22884c3116d1c26014806701d11b8e189888d07591aae090895e8b132ca4294858881831d9c49f80c08d4f14a446c42f785fa0bda2a1cbed17f2064c6008c3d0eba315c412846118d631b43558c4918a102f61a4868103e1012645980bd00910d961bd8c7286a32bb4577854306a226420cec6f30d4e0d943cd407b833a014c03d46dd82b2274a100c48f0402254a184c30911651446256833914d22fdc45c85330a220f32368c7b30ce11b3e0dc87728be3190c19c89e30951135e45c886511e907d626b81f485cf0b9c45a458b888625aa2c0c159089221a2207cc49081d08d62c58235116e1ac445c40dd81ba17c4496452b903e0ec4004450b916e0c5c247803889ef009438c8ac880730e4401c44738ece03041d8c94318010e3645983af07b10dd624d88aa86c322cc050802a80af22cc02b83b0866b22dc16b838c84030264249820103e10a9e12a87a484ef0a9c13b876286231a142f18472851306ec4b24207840a081c32886e282af07ec2cb898881af0d2433140a9890602a2048c443024e0f84248833080ab110c29540418f6a0c5c0338770801f028445f891712ad003645a8055061e0c3400687bb001e032c0938040801b003445d822301ae06ec45e87210622226c3278651061e0c3402d83b3012209ec065831307ca04cc19a886703f6239c247889d0d6a0b543ac8026812329bc45b40559176088c06b81bb0e42226c050830f061a016c1d9858101e2003c099837506c21eec43381fb14de22dc4a4848f057a091c1444041916e142c45d822301ae06ec45e87210622142444d830f061a016c1d988df074a1c7c18d8055082e0ec426a86d109fa1a642a285b509de1ef413186cf0962161416882e5042e0d344a2400d8a1622ec11180d7037622f4390889b0c9e1944186805b076617bc081815712de003445d82230e42226c1f28133066a216c433858703f6239c45b400d874a1c7c2c080550dba0ec41d98041001a05a4048854509ee12c236ec6dd116d142e187830d0e0d055e379827b13b5035e45d80d7116a1c84513849b07ca055c1d240d781ae22ec186871f116a1c84513849b07c9035e45d8311061e016c1d988b50e42142451385a90936124405083b107ca03c446f83a500aa15142da87af01ae13bc2c284b1069a085c2d8812712a113be2778708889b06ec1a4835e804b11342858025122a12b201cc03910f91e9e070852911b11c763e487a70f45177e45982231335147645c827b12fd0bae3fe88010c4d0b9e33a851c85c30b84175857285c30b8417341ff83fe177a28cc3b507561c720fec8c703fa14623eec64b06bd1a5e594852916621a5a3dbc5f906bd0be617c88ba87131cfc45e40e381c6142c01289150f510346068838881833074060475d983a1d72004cc1d00111e7e60d875c8e7725e43f8463f92f2301a302c63f0fe101860308b208017018400541b5836a1812321c1b50c8514e60da8b1e889b113429c46fb889a1f72071c0e30a7101be38f806e850f0a1c39d419f833e1bea25fc4bf11690f562fc83d48e9324ec45e427f84fe22da08fc1b7023d17b61c8879e83cf079c2f646d790ee22f2356c49b125509260f382488177055405d4013861e004a2e6c8450f6e173234dc1b70fbd19ce101867289771b5c25d40df9176179406f87f906291a0e36d87490d3519c6369894e87131f9c4d883888b8f038c3ee4447861a0e021aecb51088e0d7400589a50fd21f9c5908b150ce222d434185c68ce3295c07186710d590d7645a806106ba1f7456480e30bc6295c34285450cea10024c1cb290a52260a1c6c24707191fa6594800b0a521fa24d2c00b16461f9a455c491083d17ce501883489030c944554097925212040bb40759166025c03a80e6826b17cc09a44bf8be6100a09ac685097d02ee09a80ba8f3b1ecc2a8879c8d13))))) (q (q (q (ReplayFast.packedGroup 6 0x59c104816f14da29ac4f185bb0c7907c64b384fd0629001e00388bc82f70ce4497822c805b22cc52a89590059038652b87a701c229b453589e30b7612a2059c44102f200d4277858b050a236c2e180b3010a074c0e68317069a0014123817b07c223dc2de87bd04e9055e2f183d48103312461e8c5119a633043f1868d0dd6215426180cd00d219ac675838b19c63394663841310460fac23e40658aa21ebc2604007917222d400382490bf2019445985450d0a100c328864f09aa16ac35a822a80cb22e445a8007049217e445d80810ca2193c26a85ab02ae22e432b865d0d6a01920abc6b50455020645c88b512f622e445d88b50e46217c2fc8007003e287c28185d70c5e0b8c09384f90c4a096432086bb042e05fc36288b909f2217c3f2849c80cb07cc12588ca803f126c2ec4007800e22d439088ba800f001c45988b905f622ea003c8b51176001c040800700ca22d433e88b5117222ec50685f910be194432785ab106a20f441b85bf111e141c3dc801e8103020450685f91172217c328864f0b5620d441b83cf11f613544b88893111e13fc331861f1342201438882bf09ad02062fc83b680cb001c45d88871151001e00388b50bf2157445c4007916a22ec00388b90bf222dc36a87bd0fe6031c51b8843143e19f42ec888f003d00a625d84d50d6a13f200fc5510e7e0fc2003c8b50bf222e400383b70c9e19442d5885f106a22ec2698c33003e17e41db81bb093204c4391825f024e11041e18377064a02841d5885f0aa20bec33182170052055c53d8317035a0204037888d050d007e45c88bb116a0fec45d873f19822fdc58a8a4109ee2c7437d80610aca1a5c5948b310a522d4446c87e1001611a43ef88b90fd222ec45a85f9076e031c5f185db15b62b24256806517d618d42308c3d1892314466987230756193c32885ab024e15443d782fb0f4612f4185866314ae1f1c10b866f003e0aec01487e30d1a076c27840c78c9e19441be8438800f22e445d88b5000e1c8c39c867d0d0e1a141a485f91172217c2e581bb0ca2193c2d588350466032406381f104be0c9438f423381421ce445c89630612127c3ce805d08fe0cc435c8303110a1f2a0f8c3bb0662175c24888db0239001e45d873f116a22e445d84d306da115445c88bb116a134c342836d03761c8c050834912c6127c45c88b51176134c5fb8b15148213dc58e8b29166214a45a888d915922b6c256868514ae0bfc11a86fb00c2159434b87e117da18d466083b1001611a43ef87e9189214e4230836d0ca2193c2d587af0cba1e8c3e3872306920c2402e85f90142258c3ce81db10be20d41d5867d0d0e334c28a800709762f8c00f8c33187e1f8c346869d09e1001e3278651037622e43918441050a1354348837d0d6a093c24e8007060a232419586b3093607c422e823306c60bca22ac72301920eac05080c7090217e442f86510c9e16ac41a865d037619f4342834908820a143d7837b06d61a7c494845509761b04509888d0ee11156327865109aa1a441be824f08a91a7e41a80a10f3a117424d86b311560fc446d83030d3e047224fc4410786055c24f44f18dd611f46758cc70f490db633e86850692176424d85030bae1cfc39185d9093602841d58127088217e41b685a911b621fc4428551038200a427880c9018e170c38b80ad048e0c02278c85f09e2017431287e78f5e1ba4287830707e11e966608cd30a2a1ff2269c8b50bf20f5445a867d0d0e22e442f85f9040e22ec3d2864f0cba16ac23885eb09a61e5442288b90f3a23243dc83f08f4b22d433a86ba8f3b21fc447841e8cb731443fc45f18be2335a321c82713ee1bac42a879d0986338c67281870826208c03483eb0fcd04a634686eb19d610bc66b8cc70252170452b88b308fa04a432d81da845b29041168338803f2b6c52084ad0a522ca458a801e8be304a4663451199d610ba00fc2ff003d01965fb8be317d630042948b2911722c5403242ff8a522ca458a8a410b1229a4116c8dd0c8617c4116864c803f2b6c17f801f0a210bfe5fb88b915b614cc17f8510895712ac3d240e18d4e038449781b4902b1f9c03444f78df613da400cceb198e1ff666b842f8e9a10ba3fcc48508c21e6a0a7c4c3029d1fc603480cc838f071c245479f99e619aa2aec6e90829108e2ae898087631e7c21183b08fd3207c2958423884627aa1c6c8b3017e0e323d2c4c30f49053e0a780cc843f314410f81a88fcf27a43358cc707151f7e5fb88b91026207430247db8a7231444138517109a27dc26186eb0f4b0334675814e8f3b209c4fb879b909a1bac2618ceb030e053e33580688253053c634812888fb319c23e477f8efe33a2255c4ab109d1e162558cdc8e9b270c427453998aa206a28bcc5518d9002e00587e6898734543ed43c19a2a145a034cd1500d1089624b8224802300441e042e38886130a170c2e305c10f5651688b4840f081c45a42fd85fa22e21e3c3d5116906d629c81b4823f0f1c08f41e78ac6079a124c6ed04910306060874c8a73009429c471390b617e441845d18ba210e224ec8b90e2625dc24e475d824e21ec1f14225844a08ca266c8bd0c8e17e4266400f8446003a31dc2610e6d18d66248634872722dc13d82a114460e4c4a446358f0a0ec462a45db9892206c62a8c330b410ec63cf83b10eb9) (ReplayFast.packedGroup 6 0x216c17d83b70bea198c2a1865111e219e42f987c90612268441c83070672293c27a80ee80af015c0b388b480af01cc02b83c3000e117c22188bb116a28343d785510d4210dc45d800702be04a43d78551141a136c350802882cf192c34085f9076d04a650683250886049c094849915161bc437784d5121a08ac1194029941a0f0c22f8443024e22542e58331115606ec1808863080a08ac0a583f307ea23bc2b981fb00a225cc0148a2905a904a61d782610b59015e45a88bb00ae22542ec864f0ca21ce418485f90d66216c3d785510be623c407283030eda202a072c7c50f9e154425b89a101bb19f43314057878e22d445d873f06121ebc52086fb162a018427b856500162c7434b846916522cc405085291892216c56d8ac9095a30cc00385f90aa22d44353873b02e20d9452b82ff00ae2fb436f8a3308e620d44e780150a72210c06e84210762198c11a821700060afc11c40dd98662c5452084f7163a2cc456d8ac916a21a9c45d80dd0e7e15440c687c7055103760c98c3d18a22fe42fc885b0dbe20d442189cf0e7e15440c687af06120d9452b8cd3024e3304003824108c2121437580e519a6330437588550aa2049c5648c33000e2c5456d8a410d0e19f4194866911920b0415c80dd11761ebc37f86fd0b0a12c428d834d042e1faa06ecbe101ba1a3423e8cc719ae0e2c1e0842f030e338c672806910421044195848a81cb198c50f82170cde039445d87af0e7e216c53686690ad2224c13b82730c99039607282df11f2145467587a5198e11f434680dd17c21bfc37e837711560734042834d074212a2072ccd319821bac42a8127159230cc58a8a4102de1a3423e8cc719ae0e2c1e0842f030e338c67280690826208c24587ff0efe06cc5f086ff0dfa0ddc45581cd010a0d341d08a2280af001c0398b5115b6290456484ad11761cfc3d7830906ca295c17f8c33162a13dc58e86fb00c2159434b800b08d22ca459886a70e7605c42948c4919a6330445b8be30d622fac2ed863f0cbe0bdc31a8c3d08c2314402b8c5d18be23fc21087830efa059c511836b17f219943f1812880af33046198b15148213dc58e86fb00c2159434b800b08d22ca45988adb159212b45a886a70e7605c45f185db17d618fc45d873f0f5e0c241b28a5705fe197c17b863508c2312419c85510bf2001c45d873f06121ebc17d86e90a1e0c2c00388bb0e7e15443d786e90f461c346608cd318922c5452084f7163a1bec03085650d2e30cc5948b3115b62b24256807316a21a9c5f185a10482295c17f8beb0cbe0bdc61e8c51090a1bac050800b08d21cec0b885db08c20a1c6398015116e26b429483b310b60d2415d83490e7e15443d786e90f461f4c38685f90a1e02844d6836d08aa227c02b80e50f3a0b0c1828a2509361acc40583030cd10aee171867d06921cfc2a887af0dd21e8c3e987c70142338c67282bb0822221435985a9093611541b080ac85c733ac2178cd7198e11f434683cd15de0b7c30b836d1012115424d805701ca0c1422e4287962a290427b8b1d0df601842b2869718662ca45988b510d4e2f8c2d0824117d615442fc88bb0f5e1cfc6698cc113ee1bac1438a5705f60ac41f784c70bea17f4328866f0cf230f44788c510f9227a4171430b8f46198c185870f06290ec6343867d08110e862c2826d0c310dde43885070572244a1b5c73f0f5e0d942a885f90142216c37483bf0a1e1e8c00a870d0e1e0dac1a4866306160c521b5c0a106d602b44cb880e86d7246c1b58a1086cb15442fc885b05620fbc26385f50ca223c42f9859f0f92293c18389a08673334c6608b15148213dc58e86fb00c2159434b8b2916622b6c56484ad0d4e2f8c2d082410bfa30f462884850dd621545fc8007116e1ac429482ff0cca1a3423e8cc719ae0e2c1e0842f030e338c672806910421044411848b0c9a0cae0b381b30efd0c5633787e709450c2643f8494860b0c3c362869485c70aec40042bf869a29ea154c5f910b61b540638835139e0edc2ec88430cfa141a143ccd319821bac42a852916522b6c5208ac9095a2c5417f865f05ee30f462889e9198e335c1c583c1085e061c6718ce500d2208420888230916059c32686af0efd00560dd8015003e2122039c0731179037656d80dc805b2904016417b95b6290456484ad02f506760ce82a884eb22d426a851e84b31d2c3e8898d0bea1944478424b92ea252c1e98a0280e722d4039829712961bbc26a8526802b17e40dd85c3076e0d24342801500ad01ce45e8073162a290427b8b1d078e2ca45988b510d4d01ce45e8073116a179c42d882b0dde0a5c2a8867509aa1192039c8b516a201ca11ac56f134e03be2b78513074101ce077807283e715443eb871d134103be39088ba80e7001c52086fb162a018427b80d1046215941f6854117f21f8410485f9024e0a5c366894b0ba62f8c2fe86ef17d6176c26a863510f601cc24c822b046501ce0038adb14822b24256823119a60a5c4a586ef09aa21ec2a885f90382330423086cd0ba6049c5648c4919e626341db86bb1166295c1a483b301420bfc04b8665187e1f8c62881f30f3631cc150879303f6261443785b101de0d9403942338bf226341db822d8a0622ca115c3f707f20f9a104c81f0a561ac449e41f39982334c32188ba81bb14cc06e87610ec6)) (q (ReplayFast.packedGroup 6 0x19441c140d7916a1c8c45d4089874e097c31d404d805222d42fc885b01ae005401688b70052022445a85450d0a14d42fc8401042e287c32881bb0bea22ec2278127085a1094219851d12d6059c53d8491069a1cfc3d7804d11e1035e034882a819b33046248539104e334c5f18beb0bfa18d461e89f703261f6a044c0290a8e22ec4e68069916a26ac4c6404d91ee0a3416c4029805208c44598007009a00a46798a57002a22dc3588be314821bec58a800b00c213dc2b28477163a00b456d8cc117f2204c0348ac90f5202245a883c707da038417f88ed17d617f433280a1103e18d42ed846111760334130849914a103360408c32811300a452b8adb00d22b243d48015116e2f8c52086fb162a002c03084f70aca11dc00386b117f2204c0268c4919e62c746608c7316a20f1c1f680e105fe23b45f585fd0cca207c31a840f0fc6176c2308cc70f0a022420384aa8113334c0a74069805222d42f382070cea15442a9885b1406256a032c64f0ca216aa026c029049622d2005c061001500a60168007009a0194459802906f2294a032c007009a00a413088b3002a22dc13e88b508be22ec39185c90251015e2a886750512147a014c015116e013445a800704fa17e402b81b5117622cc1d7802880af22d404488ba809b14a401680d7094a129c45d806516a222d400a88b7000e09f452b88b3162a0da41bf873f0e422ca40728c33084a01342fc855107aa081c3928056809b0c24564817b06d629a400a8be314821bec58a806109ee15941f68529163a2cc446c800b08ee18145f5863f0a56176c4598007076631246698a57116e1ac46608adb17f217f40f6804d0c6a30f42308c510cca1a343f186eb00d2317447f81db06a20a842e080cc81cb22dc220827d048e0b5c15940cd8be21442034ccd319821bac42a8adb148211f4663838b07821e9406685c111f201a40d981c681af00b42168015116e00b445a88bb0aa2273439188b3000e0ecc220827d086610942fc86f10dde07b426a82750e5a21ec10b805511b600d42e1816680cb005401688b5000e22ec06b87390b96193c328889511560c2419886b310b617e4216842511660ebc25284a7116e110413e836906fe15443d780650be623c402680e505e60c0c40587f5039e1da41a6861881af22ec45a80898aa225d41e9847a802b22f445a801501120f0c5374089802a00b445a80070112035c53740ff8aa2178206bc49904c222d422f80ff0a8a1a140938443064a04140dd864b0ca2193c0838293094e12941d385f90cc6085c45d80c712e60b4c06b82e102a6124423585dd069a0be418d84af04ba21241ef818681ff117c24c8261116a22cc45d8a0d03d206ec063864b0ca2193c09889df0526129c252814d059e04dc07f41e99166283424c88b5121a049c221822b0a0617e41db418783d20ff2083c9df0eb61312082c8b50a8a17e420140ff85c223ba044c8b514de22d400380151176022422f84430bf206d414981270e72225407f8545065a22cc17783af115606ec063804d07ce08ac3e683f3124d03fe44a8015000e117c45a8443005a22ec04485f9094a129c14981270e72041434284030cc606ec063821711560f9c07f81d2820b001c45a8015117602242fc81b5052622cc1d7802881ff035c1ff83a281af110c09383e701ae0fd44b940d7824e211a044c5ff1169005601688b514de10b445d873f116a154411c86510c9e152c5038015061217e44e781f3098d005645d802d116a154411c864f0ca2152c503864b018e06ec119873f14de061c1bc837306fe001c14988b30142041421285f910b620d44e7804d1086086c00a88ab0936163c19e80ad03de15cc06b8089020d005645a8a6f0526031c212804d0bf222cc050864b0376110c09383e3029615cc00a81cf042e0d3406b820d14c603fa10dc1bb088622d443183e91156093c475849b06ee15cc3378964820f085c2354105916a22cc050873f0aa20de41b9837f14de129425384eb0bc619d410d83d501ae12c4343867d12c6271c2e2810708ba041424988c7064e0c244644239923222d435d8675005a29bc43d886308861d740a582170466061c45d80071166028400a42358c6a020200ac8b5086600540b3423391761cfc45a85510a4e1944327854b129a22543de8a6f08861dac3b6875f069a148c455880b10c619240e741f1842e19d40bf41cd89ce1bd425984d4836b192c34083b6829f21541c5814e832731443758ce319ca2154209882309860fac40a80cc830f22d42a88a33117505be5198551116901364598051009a14b207fc0ff07320c5a016c02d1179059e093853681ff22cc07f8a0481df193c2e54073989230f431a865a805b00b445a85e30cea15443928663040e015e33e86870aa222ec3d7873f0cea178c42d88f10be60c2446982c10c2a12c2016c8bb00e6001c02b88b3005a22d407785450f5e0962077c8b50a8a17e419280ef116a0f0c2fc86850a8a098422f844305260e9c21b885b073a057c36283b70bea187c39b86210ca2201c0f888b681df27341f786510c9e280a016c3c7116a22ec02b88b30f5e151c12c852900ae29545208b15159222cc4ac81b5165200b432984f7163a1bec03085650d2e2b6c2568b5105fe2fb431f8c490d0a151c45d87af0e7e30cc00584690e7605c466085f90562) (q (ReplayFast.packedGroup 6 0x1d7c02780fd06820d6c01281bc808322d445b800b11760df42e888b5040a075c32884d0807722dc0058479116900d609684868053135417740258f6a07c41224015917a002c45a87231175002e45e8015000e22e40058029004a00a445c83a7000e002c45a8015006a151401d88b50bf2010201dc00711720054014827b001622ec01d812f06e204e4029402584be00942e180bb0111014e24c8878807722d444c864b0bb100d60b588b28053001c45a800b002a22ec2a889cd00d205ac4594015917a22d445b88bb000e22e4005846d005200d413083a7004a04e4097803b09320e9439b8079078a0a3c4b98014808306ec201403b82aa047a01ac03509da22da01ac007001622cc1e3800e80531cfc07f4025917211b402c8295073500562cb8257062d002e5fc88b9000e330452086fb162a0184669801500161ac42278055116a2d442a28025163a02542b280d107da204c1d388bb0e422ca42948b3111b21f8440f80350032006c16e803b00f601f442d85b501921f0c014820f037222e413d84b908b611bc679803b05ba01ec2da885b003600641d38c490a8a113c10b821509620d640d78181102e2f8c4a485fd072600a45f58c330f8201cc187858306ce1dca01ac8bd016600d40dd887a806b001c00a800b117a015404a88bb117222d439080930166120c244803519e61ac45fc8a410df62c540308b51004a0344409856507da14a458e8b29166223643f0881f189230cc060853905fa15cc0d08cc100a62b2402080070016024c00a8055117622d439080b30906122401a8a6e80832f8c2fe8beb0c6a1cfc2308081115619943568040819319d40c084b0806b0bf445c83a704f6113c093846702b214d4112819b0db21f0c4a987b5006a143433d8099030a062c12d82bc8167024c02a80070016025417e88b904f622d445d87210ae61ac45fc8a410df62c540308b51002a009406888130aca0fb42948b1d16522cc446c87e1103e0e9c2a281a1024e33040e981bb037206dc00f80c902b214d405940c999e6038456488c30f8600d41d285c3021e19ec5128c33054609e45f185fd0b122fac2a18665046902ce09e88c28127085c45a80930029014e00a88bd116a22ec2a2872504ce17bc36186510a0a19fc3458052812b22f445a88bb002a22542ec86510c9e0932012ca41004a14d4564407d8a6a1602035c1bb0f7a073451c4055917a00542a388bb00d22732029c8bd0a8a1cfc3d78053061224944784053910a1732026c8510bd5010613c8588801722f445b88b514de22ec39f8309002a22dc00588b50a8a1b7c38e82b10f7a10b420e84330126268402a8839139e13bc3818659049e1d72006c1f711c1002e00a800b03762632005c8bd116a22dc53780070342049c00a88b5008222dc45c84670f66110c0ac88bb0206066c02683a705260d2c1128c3300a601ac241848905d231245fc8be10e4214a45a88b15148222e400381031592009458e8b29166223645f58c01088a30f46288cc10df601842b28697001611dc2a088ed0412176c31a846107ae338c2488015116e0134669873f1346003410b8092801b16e421384850dd6144466b8cc708fa1a34299858904f2003417a406b800e005445b854502b201ac36f88b680d71cfc0c6830900d6085c02a81f3138213bc41c89cf0b1a09fc32c807d066501ae049801480a722e4029806b0a19024e2fc84c6809b151c5194041917a005427688b6805b31443b081a8802b22f400388b911660f1c0268095116a033400a88b9116603341d7804d000e0f1c111805b112a22ec39c88ab01ce049c01680d70036239c42d80e2802b029c05080c9002a22e4053832d11660ebc02d85df05fa003411180e100820064046880f068204cc04940419166088c44d85ef11720ebc02d85df0142029c13d80b311ce123c16689290202096c42d846f08b61cc438f858707ca04141564015802a06ec2e18849003e22ea00ac44f024e22e445983af00b6177c111809d05fa09ec44d80290032279407d802d00ce203c24b84890bae080400a402985fa22e44738029008104162498a0a81af113c09388b9075e09ec111805b01ae06640fc812d0aee25b43ab818911c2216c10a85911022098c08682d108de254a06bc31701ae261a073c1bb0b95038e1318337118103860dd8266819b025445a8cf31172013435883c70a52290437d8b1500c2260c5948a5717f2002c639855116a20fb42348541117630cc39f89cd0bc205c437886ef17c6135447682670ece2b240718b1d1662236429380cc81af22e42478317028a19ea059c16911360c5a04ac04d000e22e4459805b08ce044c04a83af01960a443444095917222cc1d988b50aa222e4093846704fa22cc111805b0a1a21ac16e8197012a039c45d873f15161bc437788290dca135424881c113090136003804d116a22dc0ac8a6e809b22d445b8a6f000e22e4459822300b6119c2218113009a0ebc14980b90a5a24c4035819713320a4438f404d82de22ea016c5d513ba039a014c25b0e0d005642d83430cf5001e45e804d005222d4342813501c2001c00a802d0052013445a86850a6a151406b88bb116e113c093813510ca140425384a5143e17e452784330ca209bc20080550b56085c0f884ef03be067c05981b103561e5435a875909060aaa070ca1f0bf2) (ReplayFast.packedGroup 6 0x18e41f480af0239004e0418012811b02ec0cf803f0119031e093839503f900ce45b83910626257401986a2818721ac25040c1917a1b1c2d481bb0936225c00540bd807e00f43f640bb89d2067a059c62b0632173c0ff40a5917a225c29e409f810e01ba04ec8bd0eaa1944399409b8236030c06d404b853a058c02540958f6e22d2049c5e30125020601f821301022862049c5fb10190246224803d02ed0236221861a8113133445a4081922205da03ec637117900b64808c49005901ee02e895480f31eac3a589bd0ce101ce09588ee805b01cc114802c80eb00f42278335048e0672016cc49186622ec1208517005a076a039cc330b42240461988bb0482145c10f856e80df110c09389d710c501ae45987d50fdd005600a840c8053223408c4007917622f445a806b000e221c39f88a9083e01143278651112622d42a888bb0e7e1ebc42d85f9005217cc47886f70572268406e896080d718dc45e4067814222e41d9806703da02b2033c8b900a2235202cc8b500b2001c4a58713117a1bc437784d50ff61fdc20c877880c70d542b940598c6e22f2004c0590caa002202fc6eb0e9a017c03187f080cb22d42f783d480c733ac3cf405f99e6130a004c0090a710166004881880af015c45a405581ca240a029c0e51391013e38d88b2808b0c2445e40418dc2108a01dc281116d00d605e81ac805320dc42985f2804b160418b4011804a004445e88b50aa2191c5044025916e155c45a4017840a075c031400f9176221c35e400b8032002a003c0071179002e010887912161382003c00b000e0bec45d4007800e22cc00b800f116a192c0b24017809e001c00888b3008a032c01d844f024e22d4012800b11761c8400b88b30142088c1d580cb089e049c0ac828507920f2c2c08717085a170c1d2871f0d9e15443d8889b069a0fec1c2838f0052027c02f829f03e21c0200bc035002e21a402a815b1105005e42c80a104460eac02980a104460c7c00b81b7014a0f9443382bd0936007c0fd82470ca222743a286b511560102029c3a500a6126c00f864f0ca222741018745115621642ec82c509aa000435a875900de0102029c45d0b262892020c34f102100d639c8895008217e401a404f809e001c459800b002222d401d80451176032c1d583fb10b2014c2f7867501960f241e587170e3e0e94367834d087a1854272405392b61bb437384d5003e0f941d28052809f22d439088ba808b22d40058723117500ee459800b116a004445d872300760eac00380cb089e049c022869b074a013c02c80070016004445988b5024e22ec391804501961a6c0508223089e126c00f81bb113600a41f1873f1155016602c886900aa019429f40599166028411181eb025a050c27083170b8601d411f8191030a0f8c0df817e80ab22cc0508223075621a44b1809702b60cb40e0404f800e004400588b511761c8c01d80451166032c34d83a50142088c42c83ab089e049c2f7820700a606ec327889b0b5600a441a83e30386185402788b304460eac196854d06c21e541ba82f4809f1c8c33a88b30142088c1d584b1009e0bd424d841f08e21e52029c8b30142088c00f8267028607ac196812d06c21c22022c8b50e4222ea01dc8b500160fec45d403581de25ba014c8b3075608fc123871f00de1aa2012c00b004a0bec45d40258022002c00388b50076009445988bb0f7a1b54227812706fa0b2c246885d0a7e0b1c4b884d50f2a1bfc42188390a4218742ac88f7014607c439083090bb2126c44982230756159c0f581850bbd009600388b3004a0f1c0074025800e00ec00888b3019622ec3de8159089e049c45a800b06fa01143d6802507920f2c38b87210e3e0c742e1809b006a001c00888bb116a01140ac844f024e1eb4005837d0e72225401488ab0bb2153403581fb0ae6091c4168090806b0eac1d2832f0ee60f4402e834d003e193c26a89710772139c51086590afd009600381590022113c09380450f5a002c01d88b3019622ec1be88b510b2014c1d58035116600ec003800b002222d406588bb02b2113c09380450f5a216402986510a92009201ac3330446016434d80a1074a031c00f805503d60cb401a405591660284093801f0cc207040a181eb03e21f6402a831680b31c8445d40538e7222541388753077622ac2eb886311b61044416852f0826170c1118321063207d412482b6808b002c23c88b4808319443a88732807722d400587231175004645e8011116e002c45a86451175004645e8007002222cc1e3800e802322f40058011116a151401d864f097d00ee45b82a50089004600888bc802b112c1f183e70296102c18b40118022002c45b86d5129622d2008c8b3002a22dc0058007116a22ec1be8223022600ec09382f102b20eac00883a5008206ec32584d511362164339805d0da6177c04e871f133a0a6c38b872b00ce07d418b85d7011a1cbc4044041802a001c089804100220e9445980a10756088c45d88b500a60cb4390801f006a07aa029c007116e005445d803b00160bc4020802500a6044c00883a5116602841d58159024e088c1be88b50bb2007c2c781eb066607040bf80550aa900d61cf803480ab061403a405391761c8445a40259166044c00883a501420eac0ac812704461ef445a831d0e8e148414d87bb0e2e2434157872b0b3a)))) (q (q (ReplayFast.packedGroup 6 0x10c39f81170b5202f4325864f0ca201e403988bd0756001c2db804b0e7e045c2d480bd00f219443278213014202fc2a589bb00b60df435b88b90d8e0f74105849b02360cec51281d506c6146c4dc806280b722f439f83ab000e16dc02581170b5202f403c89bb0ca2193c10980a109aa26f4448831b0626046c0ea80890976016a044c573002224141cb84e70a36137c1aa8765117101ce45b8449072200f42bc8089116e00f422480bd117a080c34886c71172126c1ee857b03f201ca044c4d506360c4c4e589c5015602d44d188ee80f31944327888d000e084c05f824f0d4a10c4008854b0d32110c093808d14c2135418d8313023a032408a8555094218c40f3404b800e22f4000804b11761cfc2d4864f0ca2135403c834d0112000444889bd061a010c003824f0862152c1e482370c5a098c45c84d70df2137a044c781007501e60008007042602fc323864f0ca213544de889100f226e41c888b70872016a03cc00704260eac53d873f061a001c4db801104a61eac2a584e3001e281c0de876b0681016e3ad838d1171012e45d88bd0e7e02f2013c3ab000e02fc45e804309220284542844311761cfc4458213002216dc09383950172009c02e8007117a2a1445d888b024e16dc00882130e7e028424880bf0016010421f8573037606dc0e5834d010e0c5c027804b0f56016c01880d30b86271c000808880b7001c005805b024e236c04986e30cce182c251405b824e084c221807707921674431824f016e05dc2f188a30c0e199c3cb80788097049c1098443116e00ec01e8093111a016c0c14027803a1c5c18080c500020c3401d80fd0f56012c0dd891703960d3404380c10a9e03a411380f5004d012e0938213014210fc2b6893901ea0d34078875f03ba012c0d240c5824e084c2e1843f0ada047407a81d901e1009e01384a08183222447940b9800e0e5409385b70022084c22180a1075602fc02183490d0a264c4b189c7062e10fc2b981bb0396035406980b9000e0f2422384a7004d02e644686ab0a06126c16240898f4223ca03cc6110e0501de09382130886223437181830bc6016e0d384a2809f01040038213002215cc21f81b7037601742db81e3009e049c003821303960d342db873f088602841d587ab00b60a641ee8717074a212412d804b0ebd016e00385b70996016c186816d0b39016e0ab86e2809f22dc218803d11421544173404b8eee0d12020c007024e084c221815714b1009e22181230b52124400a83e6804b218c0938443042615e418b80b7030605dc49a851e803b057c062891e80271a1442f85f90479002e45e80070112084c0ac805b11761cfc0138491017a01040448077000e22ec39f8027092202f41cb800b024210ec3938933002622ca005c077004a001c45d873f004e124405e83970016012c458804f004a001c02588bb0e7e0e5c4588027092200744db84350c8a0d5409d88b8809f0c5c05c81031172191409380128083004403c8127088621ec530817d0f6a000401d86dd0306194426a810314f6033c06985e91172010402740b98426056445340279176016c02580270112001c2db80430426049c22187bb0e2e1b7436b872b0171009e45d8089000e16dc02d821302b20044013812708861eec48b81cb0dba00ec043831702fa20cc08180cf01a622e4322804e817b06ec2d440b9837610fa045c127039501de45d873f0149016e00382ed1166105c45c81270026191445d404b800e0224109821d06de0dec45e88bb00b6105c025818f1172157c19f89b711ca004c0908077062e1244060405b843a22f405288bb061a001c1098159074a170c18f8133023601e43a483970ca21afc45980130c8a152c45c8443020620fc05e8178804b001c01281b70372022c02d815d1179016e003802511ca016a045c8b711ca00ec01e816080f3001c04482130022049c22187bb0dba020c53d4025804a009c24888bb0e6a0cc2012c0790dd202e40038861004a1a0c04586011462180c29d40258426056445b8025024226ca012c8b7136e009205cc0070112298203cc00700f2016e45c846711660e3405f80b900b6088c2d9819680f3001c2af812700261b2445d406f804201da013c0070112084c008812708861b7421f4013916e00f44db807d042611240ac81830f6a23944a34011800e26dc45a80110192057c1d6807b08f222e2008c0070886049c45a8153117a004400389b7116a22f4066887b0ca2193c2a588bb07121eac221852506fa01e445984d5137a1464050831b00260fa40a281510676126c4554011917201ec00982b511720e9c4da8255002216dc2218127116a0a4c0a982d310b600840088213116e10a44d4806f075a124448688ab066206ec32388bb09361eac013824f13aa08ec04781e50239004e00389b7116a22f4066887b0ca2193c2a581bb11760e2408b87ab0922084c127813f04760524047846b0026001c10988b5117a033445d8389022e21ec0dd89b70f561244127808f08d608ec065811d03ca078419883a713a9004e45c85250e8601e445989bd0a32004c050833b03c20472066c443024e238c43140cb8b6e001a064c0070b6e1c5a03dc443024e084c149815f1242105c01883ad018a22cc0c185e3123e1a1403d40af917a16dc5308443042629ec18b834d011e25a4127831b0e2e) (ReplayFast.packedGroup 6 0x1cf41da86870802114c4de83d901d20d1c0058316801b003445c400b80ba0c843824009801217bc361873f0562157c022867f096a002c46487c900d21e8a005c885108a19dc3a74009800e002439f88b3126e22e42f7886d10e6248c42d82970dde13544e8806d10de0d24281860911d2175c3df4009926e22cc45c83b316a2001c2f7885b0d9601f43908a570b8e2c54030898307da256c37984dd08a222e419a852911662ca41ec85730012001c42d895b0de6137422885ef0d9622e419a872107b215cc459805d001622cc0dd85d90936028402b400b814200d400f86510c9e280a004c0e9001603cc07c84a101ee0a8405388e90e320d2411388cd11b200240dd844d0992183420c8560801317bc3658be3000e22dc1ae860517f2240447688b90d621b44004807d0022312409284dd108a256c379884119821b0c4688489090602a4619802d08b2254c20581750352118466982d10eae314402f82630bae121426c88090ef6141a005c5ef10b61b2c45b88b9000e01f426e895b0de622cc074852d001603e407b82db11d20d2411380a911a206ec22684c90c1a10642b04011800e225439c80e711562342007c01900dd003634384bc8017030c0744005916a25f43ee88ee8007135445e4001916a001c000807d042622dc02183910026246c4db800d11661a1403d81270076024c3ba81bb14f6032453080830a1600a41894001917a003445980051176000429883d31211000645e821d1176045c3d58557024e110c003801300f6084c005800d11661a142af8005002203242db800f00060d34043875f04d2005400b80010db6170c446811d140e175c2aa8599099d005e45e84d50dca229439688a300b5000e00688b30abe22f42ab8013043a003c00385b700220e9c45d81170c8a049c22182130006075c10183bd0dc21794044819f037600fc0388a7a8007001c10e88bd0b6e155c009801100f6003445980050146002c00180011092005c4ca40039176045c3d581270886084c34285c3111a0474235893914c229ec2aa84911156000c2f1890f0c16183c13286e505d602cc36d8692802b1a140eb82030bee13ec37085e5033e128c23a80808027003445986850abe22e400a801b001a22cc00588b90d0a157c035898b045e004a00dc6e9116622e428087d50e2a1c441418250802b217c45c400f8c9e12fa006c8bd043a22ec08b8127000e084c00784430096124454280b9002200742b9800d010e022a006c21d1176006c08b800700962a1400884910172003403f81270426003c1b48443017e010c005843f062e06ec0db801507921c5c018891f00ba01da00ec21302ae25aa00ac491000e084c05f8301008e009412788a30c0e00fc01e878b0f2e1c0a007c8bb001e221c025400f9176001c006821d0036045c03f888d00761eac0938213085624d42528373094e110c05f80050146004401085630dc21e8c2cd800f002a06ec00e80ed00ba288200ac127000e02fc10e80050146184c486834910c600ac34788c50029008610e88bb0036001c006807f111a0004093842b0886135448683e301fa0bbc4d78a24803b03d407c84a1087e29ec0fe8491069a102c12183e88037003445d821d000a010c0038381072222dc00d855f0b36063200dc8bb043a045c003804b150a124405c83ab024e084c05f80050146006c48b81cb01aa03a402780ea803722ec10e8117000e012c5428011092202e41d58213017e10fc06c804101d1003e0e481c50441003645d800d1116012a006c007024e110c10988bb017e087400280a30086002c187800d02221c5c052888d0062247c01783ad10b6060c02e85e30c66189431185d7069207ac24d8629058a22ac008843e801b001c10e88bb024e110c10985f9001a0044362804b092202e400781bb076d003e0428065008d003645d88870095001645e802700c6193c002878f0ab61312002c007117a018c32382130ca2193c0dd8027083622e445986850abe010c45d80050036008c4a081f90242020c2b68491001a001c45e80630c8e084c0028941069a04840dd81f90ada124439483231176009c45986850abe1a940a087890f0e156c48e85a709aa09b4145876e801b003400387870f5628fc2d1803b07b601744468115003a0c4a006c08f049e02bc21840059176001c45e806304261944327800b004e106c45c88b30d0a157c03983a7001a008400289b7002209543d5854b0d4a15f40078571140e0d541a086c50aea23ec0cf8875100615ac18881270b4a203415382e50329003645e80630c8e001c45d85b7004e106c45c83a70426194432781bb1166010c03c87ab14c20c5c01b849100f6110c49c8127072a022438b834d0ada00344b9875f08ae118c06382e102160d4c1c340378016009c20d88b9074e001c01b8003117a018c32786510a9616dc45d821311661a142218127011201c442d85e301761c2c1a380df0d320c64135851a8113152c105825b111a0232038c17714b201c203cc8bd0c8e06ec45b8449072200f4530857a80e7001c45e80630c8e084c328864f0376009c20d88b911661a142af87d11212156c2d388b709aa11241c8803d000215ec0438a5f0212026a031c0271166157c342809480b7124409383ad1176051c38b8887013d009e01388bb0097001c2db804b111a084c1d580bf117a)) (q (ReplayFast.packedGroup 4 0x26fa00bc007116e00f42fc80211172008c01388b900ba0b241da83b31166006400b84fb07521e62013c4a3004e0d2424b849310ce254c0dd874103a1009e42d85f90946293c11640138af6005400986f10dde1e3445d86e50006029454184910b5e21bc45288db0852057c1a486850b86019c4594025800a22ea011c8b7055a165400a40218dd217e445d800d082a0004545401f916e0b5c03a401d8c6e22f200dc87b1179001600288bc803301a445e40178bea22f200ac5ed1179004e52488bc802328cc45e400f942a22f2006c73f1179002e081884a800b1cfc0024009836e170c0198048800b24c445b8551001a126c022800b001217bc003800f0206216c0028009001e001c220827d066a003424d872106921a1447488b300a2028407080ac800b10041af866d0376194432785f3140620ec4698609149212d431380550f46175c3e480051165003e022800b0bde22e442c86e90bd620d442284f30cda19f4200400d8a12011400580090bde001c2ec86b3115602740dd864f140601342a88a49001a22e4279866d0cfa1002006c8d104fa014c02a800f0cea02642b689650432084424b849312a605cc43e400b801a1cfc33a80070012224c2ec86510c9e040c46788b704fa17bc42b8907066a06ec32388ab11a20ac445984a11406) (q (ReplayFast.packedGroup 3 0x113c1af88b3115e05dc05f85790a0602ac0044001801600044a5400b801622dc00888ba8017001c007800d004222e4093800b1175003e02c800d06ae001445d400d801e004c02c807d042622dc01e85f9004222e445d800d0ba6248c00282970dde000c372886f0922007c09381770806025433088b30692140c0a380a1076602ac0438097062d004e537800f801e003445d400f80fa001c109800f010e07ec0458491017a2982007c00f002222ea007c025000e084c45b8449007a008445c827d0026001c03e8213116e112401e8021117209f409081f901620244214843302be02ac0d381a3001e005c12d888d0b86) (ReplayFast.packedGroup 1 0x45a8551000e002c01088b9003a0e9c00086f10dde1b7c3c88793000622dc01c80150e66084c00d85f91176126c00285b7131a049c00f803b007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000884080000000000800020000000000400200090000004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000884080000000000800020000000000400200090000004a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000884080000000000800020000000000400200090000004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 84, 87, 101, 114, 157, 175, 219, 226, 231, 235, 250] 0x4000884080000000000800020000000000400200090000004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
