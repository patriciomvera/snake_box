import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xde1a433863) (leaf 0x121812))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130830))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17e2c45782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc35867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d639c71863)) (.fork (leaf 0x16224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ba36c6a8d3)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340880d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61dc39853) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5b036)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xbd5732e4)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce1bc33827) (leaf 0x123896))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2744681d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635c69853)) (.fork (leaf 0x108a0f) (leaf 0x12a824))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb4561234)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846e8a1)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d439835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1da2f4568a5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc4d82302)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122894))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2844e81d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3746d8cb)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16625449883) (leaf 0x13783e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ee3cc738e3)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19231c62889)) (.fork (leaf 0x1d61b43584b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e891) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be36c6789f)) (.fork (leaf 0x13a2444688b) (leaf 0x134838))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1161b1) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c63897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc157b2f4)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124898))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14227c4d897) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc56891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61d439853) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb8569236)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc8589310)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e63ac71863)) (.fork (leaf 0x16228448889) (leaf 0x11862926c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1d239c728e3)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d61b435863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19623445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x79072)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x20220438861) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c436851) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744a815) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb6565234)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10c147) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62744d81b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc6d8623e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce19c31847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2744a81d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021f43d85d) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1722d41c835)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635469893)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da394628a5)) (.fork (leaf 0x16a2644a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb255d2b8)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d232462889)) (.fork (leaf 0xf61bc3582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15a2744888d) (leaf 0x110619430))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21d439835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12620c09803)) (.fork (leaf 0x1d62ec5582b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10215d) (leaf 0xc357f23c)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3546685d)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba35462895)) (.fork (leaf 0xf61dc39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba56d236)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d636c6584b)) (.fork (leaf 0xfa1b42682d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x115623444))) (.fork (.fork (leaf 0x101153) (leaf 0x1ba36c668cb)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43b869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc5388f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xca58d240)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c31827) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16224446889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61bc3686b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c457831) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x72064)) (.fork (leaf 0x1d62b45588b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11d80a)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xa213c2684b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c437851) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb5563234)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61ac2582b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d639c728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1d42a835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x19222424809)) (.fork (leaf 0x1da2b44682d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11f88e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd159b244))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6589b)) (.fork (leaf 0x10817b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d2394628a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb155b2b4)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c22844f89d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11e88c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4781f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d89d)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc56831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235462895)) (.fork (leaf 0x1e61d439863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb956b236)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639471863)) (.fork (leaf 0x15e27c4780f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2c4578ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b627c4d81b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x120890)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219c23827) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422744681d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xfe1ec3583b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1101c7)) (.fork (leaf 0xf61b43582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1962ac45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b22644a889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc568a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1d439863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023e460881)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11b806)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b43584d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce39471863)) (.fork (leaf 0x15e27c4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc758730c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19631461883)) (.fork (leaf 0xee1bc33827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021fc3d877) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1171a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb355f2bc)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846f8dd)) (.fork (leaf 0x15a2744680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762d459893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfa1d439835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x18620c21803)) (.fork (leaf 0x17a2c45682d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1762744d893) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c59873)) (.fork (leaf 0x1be27c4781f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c457891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4f01e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbc5712e0)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3746684d)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d639c718c3)) (.fork (leaf 0x12223c46889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1be36c678cb)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e434839) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd216424809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcb58f240)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219c31847) (leaf 0x121892))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224446889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc48831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61cc31853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x6a054)) (.fork (leaf 0x1762b45582b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x125643484))) (.fork (.fork (leaf 0x109159) (leaf 0xbdd742e6)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c632c61883)) (.fork (leaf 0xee19c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3b86f) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb4d62234)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x10e18d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d459893) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d42a835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15222414809)) (.fork (leaf 0x15a2944682d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11f80e)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x118a2f)) (.fork (leaf 0xee19c31847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0x102a03) (leaf 0x103e00260))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16625c49883) (leaf 0x1378be))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb0d5a2b2)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0x12681c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f89d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239464869)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11e80c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e2844f897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238460881)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb8d6a236)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d633c6588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ea2f45a835) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x120810)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3983b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1de2bc5588f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3384f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a228448889) (leaf 0x118629450))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xf61b43584b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b454831) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc5588b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbfd782ee)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x20220430841) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c69893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc60881)) (.fork (leaf 0x1722c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6d66234)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10f1f5)) (.fork (leaf 0x14e29451883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xc758723e)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c31827) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105e04262))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc4782f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1d439855) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b45588d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc54831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x87)) (.fork (leaf 0x1762b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbbd702de)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1da1b42682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11518f) (leaf 0x13683c))) (.fork (.fork (leaf 0x10c153) (leaf 0x1da3ac668cb)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23646b899)) (.fork (leaf 0x1021e43b839) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xcad8e240)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde1a433827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613425843) (leaf 0x14227c1081f)) (.fork (leaf 0x1de2c45782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a224446889) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c4568a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61ec39853) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x73066)) (.fork (leaf 0x1762bc558a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746d89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1021c437831) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5d64234)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822844e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1762dc59893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x101147) (leaf 0xba1340e80d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762744d81b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc658523e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045f8a1)) (.fork (leaf 0xce18c23827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021f43d86d) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e29c4782f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x13a2644a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a2344580d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16e2d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d439855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x102145) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3546689d)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61d439853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x85)) (.fork (leaf 0x15e2b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb9d6c236)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b42682d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b859)) (.fork (leaf 0x1ee1dc33837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea1541a815)) (.fork (leaf 0x17e2c4578a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc9d8c240)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde19c31827) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1101d9)) (.fork (leaf 0xf61cc3583b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10a13d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12e25449883) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1de3ac738e3)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1181c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4e899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca31461845)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde14427847) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023c470881)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb7d68236)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16629451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc7d8830e)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1dc37867) (leaf 0x123816))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17a2744681d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc4782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c69893)) (.fork (leaf 0x10116f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15229c52889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x138840))) (.fork (.fork (leaf 0xea15422815) (leaf 0x11a804)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2744680d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc2a835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12222408809)) (.fork (leaf 0x1da2c45682d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xc4581300)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21e434867) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c457831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0x12c828))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x5602c)) (.fork (leaf 0x1762b45588b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbcd722e2)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e32c6384f)) (.fork (leaf 0x10716d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d639c718a3)) (.fork (leaf 0x14224447889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1de3ac678cb)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e42c839) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2fc588af) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8921e8c09f14fe2b02147c8bf051e230a1e7c37306e20ad219bc885066d0f1e1ef83c3910a24721e0c34f06aa0ae21dfcf631ee50c5618a8db8877b0c546db43bb862a36d21dcc3151b650ed618a8db085c30b8466543af85c233221d6c2e1198d0eae1708cc487530b8466142e585ca32f21d3c2e519750e961728cb8872f0b9465b439385ca32d2174c2e9193d0e3e1748c9c87170ba464d438785d232621bec2e9192d0dee0058c8e86f30be461c437785f230da1bac2f918690d8e17c8c3286c30bac60b42f185e2301a1afc2f118090bce1798bf885fb0bcc5fb42e797d20bf41738bda86bb0bf45eb435b957615da1accab70ac10d3641b8ac4867f24645be891c8673227419bc947122d0cb615f85a11126165218dc11315790c5e6e788491ba10c566d680011b5d0bee55e80510692011408942f5811201fa177c985130e0ada020c31f00820c9a176cc0f182216a2174cc9305823252172ccb11966059e34b86991582059c56342e1997e0b1466042d798fe31f45828c5281d3319c0748c688017002c63c8c6718d20b7400582f705f231e416b8c291872312c00582f905d631e416b8c7b18be31846298c47186e0c5461342dd987a2c0c61f42d798d2319c60f8afb1841002e18b82e105f230ec17b8c2d05ea30741788c0d05de0b7417282e905da0b5c0058f711ede2e72005c00b17550b5e16b8bb885db0bb45e142e985d22f42172c2e517c10b7616e8bf085df0bbc5ff42e185f20bdc17582f105e6313c6288c3d187e30e46148c2b183e308460c8c0717f20bec17382e117b22f6c5ea8bc902fa2f1a17dcbe917c62f9407b82fa862f0be417b82eb18c631946298311189630e46158315982e303c57a8c108623314c61e8aff187d0bf617e8bc5057a2f1a17ec2e117910bee31c8abc85f330bc1618c3085ef0bac17a8c1a85d70bdc17c82eb05ce0b845f58bed17ca2f645ed8bd5179205ec5e342f985e62fea17bc2f118110bd617a82f305de2ff217ac2f118150bce5f9800317e90bc660082bf18050bbe16e82eb17dd0b7617282dd17bd0b9617482e5179d0ba617682e917810bb617682ef1ede3db45cd42ef80162ea2176c2d7176d0bae16e82e717b90b7617282dd17990b9617482e5177d0ba617482eb1eda3dac5cc42eb80162e9a174c2d717690b9e16e82e117950b7617282dd17790b9617282e71ed63da45cb42e780162e92172c2d717650b8616e8bbb05c20b947b38f6517250b960058ba085c30b5c5d742dd85ba0b847b48f6717290b860058ba285bb2ec416bcab91759002e55a8b9e8013002459d800a85ab002459c800a85a7002459b800a859b002459a800a858f0024597800a800f002458f800a800b00145728006858b001457180068587001457080068007001456f80068003000456e80028583000456d8002857f000456c8002857b000456b800285772aec55b8ad085732ae455a8ace856f2adc55d8acc856b2ad455c8aca85672a9c00542b19546002a157caa100150ab6548800a85572a3c00542a99456002a153ca2700150a864af800a8533216c003429590b2001a147c857000d0a3642a80068517214c003428990a2001a13ec823000509ce40f800284bb207400142559032002a128c817001508fe40a800a84771abc003421f8d5a001a10dc6ab000d085e3548006842b1a9c00342078d4a001a102c6a3000d080e350800684031a7c00341ff8cde000a0fdc66d000507e62e9800683d7174400341e98b9e001a0f3c5cd000d073e2e58006838f172400341b98b8e001a0dbc5c5000d06d62e180068367170400341b18b1e000a0d6c589000d06ae2c280068353160c00341a18b02001a0cfc57f000d06662be8006832f153400141958a96000a0bfc549000505f62a3800282f715140014179800e150c0024177800e15040024175800e14fc0024173800e14f40024171800e14ec002416f800e14e4002416d800614dc000416b800614d40004169800614cc0004153800614c4000414d800614bc0004143800614b400041418a4a002209fc523001104f628f80088277147400441378a320022091c5170011048627f8008821b13f4004410b89f20022084c4a70011041e2528008820b0f9c004410187ca002207dc3e3001103d617e800481e70be400240f185ee0012077c2f500090376179800481af0bc400240d385de0012068c2ed0009033e1758004819b0b1400040cb8586000205bc2c1000102d615f800081670af400040b185760002057c2b9000102b615b800081570acc00440a985620022053c17f000902960be8004814705ec002409b82f2001204bc1770009023e0ba8004810305cc002407d82e2001203dc16f000901e60b6800480ef05040004075827e0002038c13b000101be05b800480db02d4002406b81660012034c0b10009019e057800480cb02ac002406381520012030c0a70009016e03e800080b301e4000404d80ee0002024c071000901160378004808301b4002402f80d60012016c069000900ae033800480530194002402780c20012012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b02112c2251581089e1138ac08cf72684562467793462b1233ac9a5158919be16a8a9c8cdb291c564466b80122aa2334ca411591192e4cd8ac48c9329245644647948a2b22322ca43159104460888abc821f043c55e44cd899a2b22320c6471579165615f85948c7b192c55e45278c822af21c5c64915790dd63228abc85e7002429342dd845e092c26b40c18716030464382d718fa31fc644865718d231b462b82f3187a179c61f40c18c7a0dd46348c6705ba0dd4633863d01820bcc62c8c4106c616bc176835f05fa174c1ae8bd315d22f5216ecc5318ae0b7417940c1987a030461f4667853609aa331cd7d0aca35ea32fc7c316ca1f1a0dec1bd157d197649685e5067d196e185830d056919663ea85a70c55045608a8abc8ca3011415c4643942a27c45bd89ea8ba7174c5f3437586ea31c22e3c5c71e6d18fe2e38f348c7b0dd463942ed85da304a2d7c5af184518e601f8049064118ce7888f130c6612645634637892a121456946339e22285c78946319c420d5c71146259aa21e5c6a946239ce223cc739461f900e253431f81108c37027c30ac94b15791846499851f1232219c15b425d9232097445f460f863e0374190460d90f22462304c74303ea0aec303c005057118166c988071b21180e6af8d611aa2354c6a28b1b1a7918063c28ac08bfb200c3e045fb8be61f022fac32715ce0c8a2f7c1630ffa2b022f6c8ef11d62b522ebc889111a10962128ac88bab2b0411682268ac712440c4846a8a9f2a5c2b1442d8b7619021bdc4cb15910dde34a872086c3285421b431182a214ba17ccabf02a209fc0de42f78daa1b5c15b42eb885a2b1a174c2bd0a9d0b9636886c9056d05460a88abe85c3224c44782b681d3246c5c08916801717542eb82e105ca0bc465782e906ee0d8400582eb05ee0be46478c7d192230f418880e9187e31fc2fd8c1081d3305c61580e9187e30f463f8c7d183e30840718631157903a661c8c27186e313462f80e918e90d861b08c4706f60b5c62d437786f60b5c1bb8c5f18ee002c64845d78b8633622eacceb19b90e3e2e18cd685e30e3c2ea837518ee0bc41bb8c608bab32341ba8c7118ce31a46458c7f160e31f21bac2f118ba316c18882f385ce310a178c2e706c23122173c3750baa175c17882f30ba60b9a2ebc2ed182917562d78c248ba7174c55e8be50aea2f8a2e9cbe300be2f922e8cd9f000e36822e7cddd000a377a2e6cdeb10f237b22e5cea1129a3a7a2e4cabf1e0e11ec78445c7958a3ccc2708f308b8b3d4c16a8f5486f33d6c0048f5c86ef0d8462683790b5e0bdc614436186ee171417683608b8b16bc61345c3999a1b6466743179ba2373c18b82e3158d17061108ac08b7f118c15b886b122d16f656086950ffa1e322dacac908fe118c52045af983e028461045ab98fa31fc332865f0575169644c859f0b29166e0b380a10f0208822c9c437056d10e677384391dd1164656289a116e6268a1b7c1f715a5080e39082030e450da61b783690571163e560815d0a7916365648a411706291a114c2291581162e0308065041516264f68b6713e5161e2708ac489a313445644585957a17cc40186408b070f0415c858180a2115a2bfcac914f625ec520457d957e064423981be8aef25c44b982b689c329542708ac88a8b2af432285450adf194415d456b94a2259c524456585062afa2b0caf7041d157655f81890ab72afc0a781dd03851566117814f0421155e0708043157d15561f282b9007a03822a9c163044115364368873056d030e06180c50569152e1ff83fd056915261a3834b15da256455e4121800a048408682fe8a8f230c5b988c48a8b2af432281b50c81150e1e083208a8309ac58e87cc8a7f2674562453d845e089a29dc221044a01f429cc231057114de330866315a914d64e389c31382271415d865b0cba2b52299cee713923ba2298c907120a242c15d873d15a914be1058af1041d14b60e08b13037514ae2cf86268a5301ec15c44639156118a292c7670eca148e43082b68a3f22a428f45218d220ada28fc861123114763ce879915a914663938b410e49145e4bf897d056d14566838d1a8a23354411a8d528a0f23a45a488e2822f045c55e450187b62b4a27fc69113650b3678d82cd1e3913f634582ba8233046455e44fb929610d2089cabd15f2044a050c0a10b7a2af227cce451cb513d675582c71d59133e79e84ce89e72af414f811289d72cb426944d78f1e2b02250c4a11e8d133e2508f448993270c4e08ad4897f26e456344bd8c8e2d0432444ad958e26d45c889b8895712441a344a989be1342253c75b0ce112065438480894b179448e44a391f62b52250cf4105a63d0a244c7710ede0ada240c6950f0911fe3b6876b056d11f64248ac683d707ac15d447194de29e456a446d91561db42ef859488cf22744a3892088cb200c3e2446391520ada22bc34916460d12229c2d30a01028605085bf158111362678ac888970c1418082b487d70c241f5444591be0a2c472443d958229fc3c2443b82ca10a221bc6910e4110d64738b7711c9109627884ca883324fc4a48ad4881313cc5458ac087eb23b41fa4403851e230c1fac8f105750fae18382b487d32b04278809f04410f9e34889830ce10f9608e811f05710f8e41989c5133d0f86443888b056d0f4e5608229161e) (ReplayFast.packedGroup 6 0x11166978d4483d72af42dd88e5088a07ac320423b8b3a165210bc53f042e19d2103c23b040e1a9a3becabd0c9e16c4320477b95921de626f84cc8eef120c235477382ce146a3b6c927126a13223b5c47300860c7a3b0c223161a0892155c2ab15a91d6655f860f0e5a19fa03ac07504111b2e36586c7056d0fee4c48ac907f626045634161829605840a2474d8296060c0a2474b8d9a286c4f547498cfa0aea3a3c82b0d3d1cf64e289c705751cd655f81e1007e06fa270c4df09c21912399cac909be1342254c4a915911cc61fc83f705691cbe0dd8b1103791cb60ee81e105711cae43d887d0a7d13862708ac48e3b2afc13f814b03791c6e5648a5112de19120cec037033a1a022f5c5eb0b291b7e4bb8979056d1b6641f869e84fb21dc48b427384e609f428d46c5925222fa1d2c6cb0bf21f021b1c6090dd2357435883151ade0d8c2e686f11a920e9470186b30dee357c2e88e2d0d6a13e46b98e411caa1ae41d58e051c3238bc7218e570e0239ac3838e7b0e123a2c38783bb0db63afc2508ecd074e3b7c1bc8ef1099e172c31f46c39d8e3b721dccebb1d2e0ee2360ce751d091afe7278e668d6f393c73046b59c4e38f2359cdfd1c2117466fe8e16874b17441d245cd8ba21732358cd571ad51abe6ab8d708c1334ac6a045c39a56351a1dac5c31a350e5e6708cf886fb0df4679435f99c233ca18bc3170db2398a18bc3170d8a394218bc3170d8638fa18bc3170d8238a218bc3170d7e384a18bc31706be0e5c1da8dc2862f0c5c6ff435f8ba60d7c35b8d828ba7172435a8d6c8b93171c3598d588b8f17143588d428b8b17143578d2c8b8b170c2e98d1c8b870ea42e18d0887530df41d48cf485eb0afc00983cf05e90df61c9837d19c500c6007800d057a015c22580308af71cec0f68608894f1b1c4b582c10d2219e4253451392b615ea1ecc51307b10b9e17386de85fb0b9c63682fd0b9232121c9c2e70726171463742cd859a171a36dc6db0b8d1c667728ef68e273b8c77b47119dca3bd2387cee31de91c2e7608ed28e133b0476847079d1e0ef2382ce6f1d011c0e7368e808e0339bc73f46ff9cda39fa37ece451cb91bee7238e5a8def387471946f59c3e38ca379ce1f1c691bc61d68e088d7b1af470446ef8d7a382a18acd7706291bb66bc83148d7735e435d46eb9a9e358a374cd4d1ac51b9e6a78d648dcb348c69b46e39a4a34e2005c00b1a291b860058d128dbf31b41c942e78dbe0b9c62246df988231621bccf4b06f10ebe7a48378874f3d2c7a7438f9e923d3a060c0c119f90d760608cfa801703040058cfe85e30d7467240c18dbe0e3c1d783a701820bc465646df86ba33a236ec35d19cd0de67a6837889433cfc25045c79e5a171a31fcf290c7d0b3678282cc8db73c0c16645af9e0216ba2e5ceff0b5d0ef674e83bc87773a6c1dd44f59d3213d42e58ea489eb13d475846d99c9a1b1671d86c39c4a1b0670786bf862e37ea1d6cdcb07591af66e683ac875737241d543a59b8e0e922e7cdc5074917366e08396862f0ed42e685cf1b7e0c5c6e945cf8b9e37822e6c5cd1bdd0c566c683148d77363c18a43879b160e1a35ccd89070d0d8e6c383628c0b36141b145d19b020d7a1dac6b7076a17446bf86051b2917462e88da28d6f35a435acd550d6734fc358cd290d5f34642e9cd050b8733c41d4c37d19bd0e4e64182fc86fb17242e183a907263294640837c8b87170c66845c998d617166208c5485db2f5417643bf97a60bb21bcc3bf06f217147ac437986f23d821dfc3bf0b9217147ab45c986f23d7a166c2cd1e32172478742cd859a3c8a2d7c5af1e2e172478645af859a3c821dec3bd0b963aa21dec4f51d690eee1dd85cb1d4d0eee27a8eb287730ee42e58ea2877313d475743ad875a0ee418b8dda8773173c6f443ad8b9a37da1d5c3ab075a0c5c6ec43ad8b9e379a1d5c5cd1be90e961d283ab062e375a1d5c5cf1bc90e962e68df2872f0e5c1d283171ba90e962e78de2872f17346f84315862a0e5c3028d9c872f17446d54387877a0e1c3028d9a870f17446d4436387760d8c3028d9886c717446d3435f87720d7c3028d9686bf17446d2435d86ba0eb40608ca907490d762e18cd485fb0bf41d58397070e329a17ec5c319a50bb61b185af05da0d7c17e835d0ba51ab64bc86790ec219c2355ce951d2624ba1efc95907be2af20d2c1a5034e028c2a14531921214c229dc53b158101fe15f809f00fd17ee40185fa8b4b12644f8456b857e02ec04f807e8ac30afc2d2453d845e053c2b085588a6f15ac56445359582056429e452b9382270c29b853488db1774295441f857e11b2110cac1083e108411043e785820f9a354c5f70eba0cb20e0c629168a18ba0dfcabf037e2c240e041138226045a05cc2c30171134e2698ac88997132c564442988522b1a353c78d15811a963c48ac08d471e2c56046a18f0e2b0234fc00110491a764cf8ac48d3726d45634699937a2b1a34bc9b7158d1a361698a948d0f001442e451b93662b1a1f6c9bb158d0b5616a851a85930004164414585820512163c2c707d91a0e15f807e8d030af401842ff800a0bfa215c42b158d10ce2198ac6886310c4563442f885e2b1a0c0c2c5030107160e28abe8cff06fc55f4073800601ca0ddc1bb157d070e0e18abe8ce30b0433842238446))) (q (ReplayFast.packedGroup 6 0x34e0a1843c808322444568041091221dc412409b828a21440b38155158e0fb434b83c1144621242a44041916222b42f2804111220b0428784b3098a026c32e892d12322474306885f028a06540a28167095a034a0cac1670ac20adc0cb81950f861f043ea87e30fc20acc55f80d3041211cc24984910b522b140e187250a8e1cec3a2853090bf063455f40d3957e217c23983c10a9227a406987c305721f8c01744ad8926122c46d84ac81eb0144089409b8bca131425d892d158a294403888910136259c53d8a4a81370cfc48e83df123221e456387d901ea026c47348f987820c8a47bc14b157d239e4a585831579237e3ea85a70c4d22c645685e50082143c25984c5157e0634458814b157d22c60a288f7112224b448e8919157e237c3af848911ce065c14188b10f89237e448892d12322afc46f88e7050627a43e148f7958e058c2f78ac10ed21b343e048e784122b1452888f30b52230a46fc7d50cbd235655f8473115d234e00182b881f703ec1a548b1946a1eac3fa8ac51382270c458898f0cde106245ccac7068a0d2424988b79092146a45ac91d067e1522458ca51112222c2459c76914fa292a458c8f3009522be02181bc915b21d42f28891125a24622a1c3030a8504060808ad29157026c17540f381de03cc2fa48a990861a7a2dfca53149510f619c894710e216fa020c0410a1e12cc262843c914b2b041138af90445225602e8abc911b052c13f8208887b2afc0c6889d112a223443b89e90bca122421e87c29147179444bc933123110f655f814b0aca051421e8208912b227443a888d8bca24644964883879a1daa43ec91704fa21f2440c87710fb21d4244443d80ee10f4562444f8ffa170221ec07102ce294c3af889d0722292c4b38ac70bde058c21e8ac10b720e9436f4041889e01042f28933113a219448c487b8ffa0e921c8ca7f14f60e421cac96714f6292a1c8cac710a22b02020c50f0966131425d830307220e54193804101e60ae40a4c5e510fa1d7c3b48ac1029208bc0aa820f028a1b3c3bf887a90fb217c55f487b8aca1f1242fc18d028e051403e865f0faa1f8c107431b8636018c087485d808611dc18f485b95921e6c44e864683eb340468181ed03ea0ae22b7c64f0add023e0de808f0cfd21662398abe812f082404b820c90af0b4419348158292055c0a24811959220441ff873290232b2426f84d28e670f3c399477f900e1ff411344658be611923a3c2c505751c1e36f87468097012c46046dd8bca197a1dfc3bf102118ce319877e8d571aac38343b9902a1aac1dc44f58d5613d22e7c3bf0db917363c485cc8b931e242e742ed877e0bb42e48d7087571e241d546f18f121bc2178c3bf05e103061df80c08b8f0efc17685c6862f0bb43c483bf062d0df617683bf06f9174e1df82ed0ba50ed61df82ed07690ea61df82ed07510e4e1df82ed07250b5e1df82ed05ad0d8e40a87890c661aac1b145c5877e0bb42e28d468dcb002c37246e380161b8a36dc6330db50b3631982cc8b5f18cc2d745cb8c66172a385c8150e151c2640a870887771aac1dd43bd8d563a441de4855902a3af2429c8151d7d17862ee85e1056d21460b18144909f1f54420402f837a00bc0e1484d82ca089a425c5111abd21164fb89fb15a90dde55e81730ad21512139c7650ece1ff4563869504e60adc365819506ed0b1e41182c715a5210640186cd0f9920fe4608b7111851fae49687ea9077201c3fe83d28d7b35441278d528d770d5401e8324870f1e2435588150c662b0469e85110c12356c3578d75070e1aec1d586bd1c0a1bdc70c84f91c5e1bfc72187071cae1c24734870f1cf61b6c74584a10776204c75f84cf1d9a18fc76f8ef10b9520e62d289f1142a2b1a41bcac90ed229fc334482f98fe195c63e482b9de23bcc2998ed71db5209e7738ee9139e274420c4825925a178c48c482386a20d4c5694821928e248a40fc231045e160c40ec3c105b60d2a40dc34d074616a445f40958126025445f4819811a08c410848178c6238ba154c4a10c7e133c40942a7854e0aa41f644439392110c56346e193fa27ca1aecac514a220b429f400b877e1b841ae8cef102e2044005435d86ba002a40bc1e519b5205675b83fb1d710efe650815119450bb655f83bf008e0bb2409cf5106f1204617880c0900302fc0c780348ff706443fcc48b08d51fde4ea89d305751fce15b82e50fe317c42b682e8851b0a341f6403580ae00d20bec96f149500d601a868082f705f40bd85268fdf19040cf85268ca7194c32a8ad48fd7169c45f404b968a231a019c03300961a023f4c847137d1f9e16f82c8851b0a3428d42fd89e21352173cd510f3e354a16bc2e705ae0bf23efce2b0fbb380470a47db9dce275477441e59a020794681421f8d160fb410f87268fb32b1c1758b2308611f4e7648eda8f2b0ddc34a87948f9f34043a18d028d13349c697421b95821a24393821b09ad1eee56086890d4e086c39347b7836e0aea3dacd510f46354a3d7c6a3040a18020f3c8c703ce22fa3d6c09d01711e76680873b1a051e6e53d84f7158d1e6634a8a1506ee1e560d0872682370f9408d47938ce20ada3c7ce570f1b39a473d478b919e230a3c4cdbb069a36f23c3c2bf05691e1650a83768f073b343c0cedf1de11dfe36d85cb094218fc1c784cf075d) (q (ReplayFast.packedGroup 6 0x1bdc70c84f91c5e1bfc72186ab1cae1c247348e7b1d160eec4298ecd0e32215427a8e871cee39947298e411c56385470085c90c0a35bc1318d668ec32b040b385391149187e12b8e0d0cc6349c68b83bf1a4234cc55f8cdd00d2052c450892d123226144b18cef187e24744a58c6905ae0d7c6868d1f1a5e352c301847d1ae61ae41d586bd09622c244af806b12d2356c6b786050b92381c70c86e50dd61bb4377805b056a000455e83cf1c92397c76180610c46008400c8e3909723ce474184c71e4e18c437b84f90dfe1aac384861f01fa14ec4c48ef910ca255230fc069157e3b0c741814b1cbe188c1e78e49114238e412b8e0d0cc6349c68b83bf1a4234cc66e892d123221e44c2896319de30fc48e894b18d20b5c1af8d0d1a3e34bc6a5860308fa35cc35c86bd0dca1bac37683ab0dde18c437b84f90dfe1aac384805b056a02d40008abd07be12c4584806112be12e479c84c71e4e094c30f834108b6383477c886510ee1b346fc87c11c0a22f470c8d3d1a8a1d824aac9551bf238024c4c50f130f1ff443b86cd12c125a64158d271a8a170c69d83b512b202346294963914224b448e8987125a258c450894b1239258e02e88a1096201a455f8b0912be018449689690972195c48c891d07be094c4b186cd0f81261e4a58abc930b0bc461f839705ae31a44c043bf99ba0efc1788abf1a1e34440f28cef19ed260e3e8841884bf0ea41da851503ca33ba12bc94710de162a129c25f04ae094c18d425f92be0184088825f022d24e67618e551cd639ec74589388ec3356c6b78760930322844a5897d925a247208ccabd022a2bb408c406180c20194106497990d621c445e49759cee25b642a8e8709e925a648e805d0c3d258e43b8875117924e61dd88531d9a1c6442a84f512723a1a4b0c8bd0f811d8630285c91c02255232bc02100322b0429c809d0ec104a60948657157913ce55e805d09e501be3b08ac080d701ac037820c92bf019c036820c92bb008400c8ac1053614ea4adc87910460c9a4acc021003214e405c809d0c2922f63b38765056d22ee45d88bd0a7d25567618e0d102e18c470a8e431c56395c7208e691ca639ec7328e8b1cee0eec743885309ea3b3442a87188f5b008400f80190a721eb2415cc7f18fa04a44178abc8e332b147618ec91dc21c6436d84a11026133c31f882b0b9525464378951122d01a60348abe929f297c33745658aca25363e28b6d0f85250e43788b8927339dc72f8e64926315dc416869e8d8338845958e2287731b041dc40698bca01a22c5c8a1122d01a6258858b097224c4034820f04de0a0c366891e926312c4104820b04622b04141826f0cbe2db436687c4924721d417b491f8f8a1f0c4038b6d0449148e4338522922717e42fb8516921f1b544bf89ea838b2afc0e28aeb038524363e08b4f0f911a8e3518b590d49242e45682b710ea245a2f4c5e9187e0b5c6348c67105e02fc62983929213177c2ce875710bd24160c5818f056923fe50a82e513d523f61048069041d23ee5608d3b0c4a239e6a28d5a8f07214c3c148978bd2225a464c33916a2119a45cc92116a2245a45bca570fd51eb61f287ac8a7308bc29c40d78852035c21848b1941e28642f6448189022b02456c89b113e0ada43dc8751136246242fc89f0b72165242cc3710ee70b3c18087e68c0735843018d3b1a8918e656389670c231cf41f644bd897a2af229bca7b0a6d183616783288bdf0ad4061868085cf0b9c3da82ba887f10fc56945319122147e496891888fb09a46b34287850e09c423242e385c611f20f9c32316420c820f7c1ef03e62b4a22cc0bb017a0ad219ec3c915a50ace307863905710526497891c81bf214c766409b8a3e246443384888083037c06d8208804f009c0a58abe804f1314259809b0976143c02082b3147e2b1451c85310292009c25d84c50a1e026c29882b3147228d451f84590ed22b0456282b9000617bc2d187691582116415c80030bde05d422c82b900060d3449683f51191009e32e8027031a2afa013c5e505821dc430883c106061da4560814510a2059c56389c910b20c9c191892f094a0f7c45c802705720bfc19e8ac710fa285445b854888b30d342f280cf05a20374025865d125a129430685490926116424588cb0ee605122f7c7f70e7a2b1c428816308b210c2231c1630fb10e462d182ba85672b14496887b11ee294442f81450a621f443f08391113a0aca1c8c85f05820e94231839114950ace25285ef05662b1c49f84c890f7179432f44418882272456345318a6223da04dc50f098a026c47b8531947a28dc562885f12ee259c2988ac6909317e42fb82b68a630b040a2885102ce14c42f78ac1056e16e430046c5812616a4362481f821e2bf4088464b82a2192a04dc5e501351f8e3b4819794fe292a069c49309162b1c53d86988137026c262819701a623da256c59f105a0ada069c3910582118c0698a4b158a2942069c76901a5065e0c68abe81a712b4560402f838600bc294409b8a1e131404d8a35145e2afc0a5818d095a21ec560409b898a065c16084c5147228fc0698abf0296026a0cbcabf031a052c44e81968ac31ffc30045318bde0e92256c14502ce21445638a1507d9065e1c88a4a832b0f7c4a5881f1579026e3b48ac1060611a404d887c82ab2b1c34c8b5b0d2d) (ReplayFast.packedGroup 6 0x34bc47348e38536064413a80bf0a1e09aa145c28b05320552470c8e3170a238234fc2b7115a1a7a523c53904510e4e1c98a31987a179c61f42959a623514518428985120a540aa4a459ade38ac2e487dc90d3215470c486390c621a415b4a438eb61d7415b424587820914411439387260b5c4178c68948324a446344ad809612b42a34a3f8daa19c225fc4bf16ee0fb251dc1510a7d28de0e78546805b00b40228322946b2afc01d80290375219e3ea865e8f071d7c32f43699c420da4711433b8b92356c6b7433586760cd419146ed8d2a26fa2e4c7890b9117363c485cc8d731e2435c44db8f121bb218ac78906290d8e3c4836285ab136c16a452590ce14920cbc89d032d016602c85c08df7380470d88170de6390c37d8e570dfe39a408a8e7b0e1e26143c18632902f386c40b4a339592227433445d98bb21f543e6468992e6247a221cd5f0c06189434444418882110c15c421b9582086c5a587ba946314446ad4a2f89ba0b5234dcac70a362e2434d4a2d90161a543c84a2b94a20e5204dc09b0ede2122514c8c90621289e49789290ed5289600282ba94470234070407d95820a6c112807d0b8102060408432943b0fd447485b30869285e244839487230e442014a0b811a1eb24d7c8ed135d282639e883d0d31281e036822492bb02744ae44ab878212aa4ffc16711492326119822d15a5032e065886f1191130604e81188197032c53d897b114200042f2853110ee12245258a5115890bbe2ed89808197228450380b505de2b0456384c11142032c00088390d9a28241a783c106aa02744ae853b100e179448689ff0a61282620f86cd125a28242f284a50a6224fc43b8489158a29444fb89fb02fa11c43fa87d10f992826563847f12de2b12503cabd1296268a455cac702ba22aa4ffc877091120e6560822f02ba229223fc48b1071107e1a58aed068d0bbe4ff8a7f114211fc43b89631496107c177447f88fe14c2502c49700ba0d0223fc5e30002228453f89ff08fe292c20f82ee940705f45624a0187aa0cf24ffca51158927e63498670887710ec563446790de119a4f3c499088e27c219bc86f066d10ee24b843a93c72b24453866893c311ec55f470b959225bc38547899afa0a0c6bd40c18f1203044ea8cf68183030468749d59a02340c58b8cee93a71b7c3c949d1938e1cf42d1840287e70fcc42849cf8d9a24324e6c09304fe0822249c49309160fb24e5c4e1138725bc56247798b761fba367c7fd0d9e1f0221dcac709e210ea0f1c86512ca28544fe89f483272b241e78778806b064c01a41df83c6077c56949bd92de1224525495f8b3e1652007c013001e2b1c39884f102c60baa035c2b90a720244030c95f00d6018405c49bb99ba0e5c55f8d0b1a1a0794677835e937324bc461451f85c2147a4dbca830cd5070e55f814f03da070a47ac2e50e41128e47a84a28aeb083c47e80a30781017e2ba805f157926d65638695142a146a4d9c093041126be419804a91d30fd415d883d11d126ae77685ae934f2bdc108470b91221c2a4d2c89d1296245a4c4cd510496354a4b1c87510ee11fa385ca510e151bae52d868c8dcf1bac3738d511aa6352469e8b1b1a7524c643b89ec838f18a40e3862690a709c413542ab855e0aaa156c53f055a19ea385cac90c8a2dbc3244709958a132456a8a5b0d3906564a381948a8315043e146ab8d561c2a1dec3bd0e1518161de87088b9318142e4478981823442385c8530e1513d64298ece875b13d473a8e8887570eac3c483ad1c1523fe1d58e0690ab0eac70244f589ea21521ddce8d0775126624c8a15158d13de54584f715810a0e1418abe90b715dc4b1485982d624c2427c153028621dc47f470782d61c1a377c5d9109d087e10f8ac68bd705ac37745a189e2216a1bbc17106ed00d605e803486131d742d085ea82c3060c0b0419d861206721f1c3e315890bd600682f486170c2c4c4443f87ee216221ccee71dd210e421f43978b9e0e5a20fc59f0b72107a4d1c92d0bb624723abc3ed11b212fa258c757096126860b3869504520a6c560499f90ee21d415b499d94f6192208bcabd022e2c04088499b94fe191a4c5cac90a9613324c4c3f10fcd261674583ba92d311e416a495b90ca2b4c23b895a92c70adc172868f0eaa247a4acc5e7077d25564b78a510c91247e33c86708ec32b1c4e2883d0d2d1d0614682ba8ddf054c44388431261198e41e87990575187e138820c89731cc456344b18b42217a1e1c26f04190efe49683c284af031c06482b484a715dc2c441158d561c22034c963157e01a4450892d1232247456284b1161201ac030895f0042006425c887504ae22844968115123a0f7c258894b157a015c1294257930e1b34560853b0a7225644038223123e16a404881670a8e1f843e88949116217b439387410e720fd208ac96319de2afc66e80690296095c450892d1232261435e8d171a4e1b941df8d211a661bac48e83df1c1a3b0c2588b0900d601844af8c3f0c46198c71c84b91e723a0c2638f27079e397c724894b18d20b5c1af8d0d1a3e34bc6a586030dda25a46ad861f1aea045435c83ab0dde25542588069157e2c2403088a1125a24744a583df12be187c08a8807157a045c02f89631232008400c84b90a1e21d44f489df130e1d8439049559df221946fc86311c0a)))) (q (q (ReplayFast.packedGroup 6 0xae2340c99f0a6115063478670805b00b455f450789d2208a22ecad5071b1fd45504385907a141a1bdca4310cd0cbe49e81c685531d9c56641c194e22b520dac7fd0f99039e160899e81c7267c46d895e805b17940168891158a14c443b887508be116c22a845d088e1fe45638a51142d00b6442802c81ab09bc2b2402d805a24b456285e5155a247443b8875117a1ff455987e10fa20352016c88508ba111c0168ac108b6197455688650bca24b448e83df14ae06d46298e0d0c6237e469e851118d20b5c2e780c10dc61ba422a89bb156a2adc69a884b09b61bc437b845f13d221dc43a80e714aa35d435c88551c3238bc4e386fd1a4e2af456287f9158e14cc76a868113ca3a0c76184991cbe07043fc868b1cbe167c19786231c1a18c46fc8d3d1582144416b85cf01821b8c37489bb156a2adc69a884b09b61bc437b87f9158e14cc76a8d2714aa35d435c88551c3238bc4e386fd0dfe045438782a90c12038c56484df10220e341e7814b028a086410540e38a8e23b447985ab1576314c13f85f50ed6036c3d680e2865f167c15f81690ff2158c3458ac9099a0dec1978ac909be262a197c5870812100c25688cf1196257c28d8167028a0ad4164832f064617d42af87ab03310706311868b133e1bfc34881150eae1c3c4e282a90b562aec30441b58bea1dac06c8a6281cf1f545218a310a81038e2ac83c0805b2214562802d0bce24b455687fd0d9a21dc43a891d117a2a843f087d101ab117c22d845508ba111c3fc8ac7155e24fc4a484c8805b221422e8aad10ca03546298455088e116c32e8ac508be1fe4563896515ae3a0c761849914ae31a40718a650059038e24c8ad708ba1154223845b14ae31a4556886501aa21d443b89db0cba2b1422f87f9158e25947418ec314d6314c56385e7125a00b434581c1094e2a9c15d82b7036a1aa2016ce0d0c6237e469e8d270dca2b0428886e90726173c0608ab71a6626ec55a884b09b61bc437b8a551aea1ae442a8e191c5e271c37e8ac70a663b545648e5f0c461a2c37f81150e1e0aa43048abb18fa16ac01680e701c600144e2883d0a76102434c42a98a2218c46fc8e0d1e4e2b2435785c90fbe2ae472c8e691cf6261406f8edf1de20aa42d78eed1db63b244b68e771cca394c72a8e490d6a137c54586b3099a17341c2838d0d620c9c6b3834f0a720f0a56cc1670b812b5e52b8abc95a306a431547df9c1a37e431887de959f1b2434786888db3153436c4acd8b72257a3e5c28304de1f2a416c3f50b46151a2b8c57105d11b6641689710db12b2e41686d8958723241084a2b8b520842120c24105711eee4448a2a8f6f1eec2de828d0f6e180255dccdd04bd255e4ab866a904322144104ab189921a624d5cef11db626ac1544a6b958a20cc5354aa5935e0e4239dc73b0e860aea1f9c14b07e519263cd84f10c911c8e14180a28c7b35441258d5286ef15bc1bb8569035b2d2431e4145829605120d5c9650d1506660cf862d033206ac391419f833e06b4391424f849e2a9431547e58fda1f9456a4aa3958e2ac415b4a9195462b1a3f5c82d0fd51a0601c868106660c8a06ac0d50ed52a3e31f84ce94af22144a589a294630a0c13787c290272a445478d17102524e668b8a568df72a3c54886fa84bf345c518825e8f132a4449c471995221c621c3ca8f15220e1a319ca910c651ad654786b485db28c468b82ec8dfb2a3c37e44f9951e13e22e3ca311a2e171a18bca8f1a2e28c43c4831686fb28c41be45d39462345c2e943b59462345c1da43a994620ea216bca3105ad0d8e5488a8f06c5145668b85148b8b345c51885c48dcb345c372400b9a2e002c6918d3889432a4425044cf9522133a55cca8f1c812ade68b8d20956b345c68f49c7951e390a49bca670379157e2af89c7064d157e49b855f0c4d20864378820956727a43e64aa78b4e1f540e081a90c4d07063ea8659154e0702558c5170d26146a557c455088e117422f845b09321fe4563869512ca12fa531c3330225148629084be938f24f4531468b958e1a2c4e384be955b24b42f28918955700e40184aa9813a0442553ca67154b24f418f4aa3950e26d2410c92d0bca2082550c5e50f990aa654882cd05512a7e2888d3a81472afc0a781c50146083a54ec44105861fda325c1510d3a2e2c3254a9b9aba349c30448af93c222bc55f4a999592224438d4a978d5e172254ac1670e412a4e4f089ec93c72c9418e464785720f04165832482af191c5c689e2828f055c0a381448d831b047064a9195222b1c79c8a891e752a4679c84f71e752a3e71b88a11c711b8e68b8d210dc52a366a586028f2f2b244bd866c849f18ac59f862e84831e5c1208ac08497093c12582b8948b221449688c290972b0469e8d491095182e01f832086eb0dd430582e89027349c37285110dd20c5437886f709f21bfc2e780c11a4234cc6a48d5f1ae61ae442a8e191c5e390c72b8e691cf626141de870f0db6128440984cf0c7e172c7788edf09ea25b473b89bb1cca347c7298a55148a3902545c03f06aa07ca541c03f0a8521c606f8ede90d721ac43882b694ef2b1c53b883d02a929de0bb81730e7a2b12536c6cd0c8529ae56289c50ce929a635885cc94cf011c55f4a63808e189a52ec30310462b4c241834a94af28c455f81f51056097a52acd270a22) (q (ReplayFast.packedGroup 6 0x1ac42e488550b9a38043ef86b5102e2ae472a89c71cb239ac37e87011cf626141de8ac51daa2b1c31185330e1e043c79386db09420e9c1bc84cf0c7e172c7788edf09ea25b473b8e5f1cc9043e24487ba808f17945638781008d041655e817306ed038e1fa8547154a16a42d1858707860aec002853880cf0bb42e440478cba18c47068df919ba0bc406086e3156e314c1c989bb156a34d43738cef06be295c63489391a622a3426d86f10dee1edc24c8aad10ea21dc1df821f1a7a0a546ba86b910aa386471789c70dfa188c0238e5f0dfe2b1c53d8e831df2019c5218d270a22182435785c90fbe2ae472c8e691cf626141de83d880cf0efc02388dd158e1264556887510ee1b344f8895f056e1a4425f867113222b12023c65d0c6238346fc8cdd05e203043718ab718a60e4c4dd8ab51a6a1b9c677835f14ae31a449c8d31151a136c37886f70f6e1264556887510ee0efc10f8d3d052a35d435c88551c3238bc4e386fd157a0a6c36689f11d06188c77c82a700ce099402384891486349c28886090d5e17243ef8ab91cb21c04793862308da39ec4c283bd10c5011e55f8879158e1b345b1892d157a0f1c43b88750932038c3d0804706460ccc08780a112be0adc348867113222b12033c2a70cba18c47068df919ba0bc406086e3156e314c1c989bb156a34d43738cef06be295c63489391a622a3426d86f10dee1edc24c8aad10ea21dc1df821f1a7a0a546ba86b910aa386471789c70dfa3a0c3118ef900ce12245218f271a4e144430486af0b921f7c55c8e590e0211b473d8985077a218a033cabf04de1264556887510ee0efc10f8abf10f22b1c3668b6315ae1edc52b8abd053624b41e389f10f42011c191808f069e0ccc1e0809d022204a403680670cb20f0c112898f09ba04fc082446d9cbe39a2153c7b714ae2af414d8ac70d9a2d8c49683c7077e2ab443b887510f212644f8813d04ce096c1348505054e299c3d087b90f62071c2368629056e067c34887408f4324b443b88750d9a2b1c07187a108da0adc348867113222b123d0c949127e1f843e884c91589038e56384bf0d321a4407142a7820a07cc047833306360f0210fc6cd158e2a1c3fe8695136a22f4393821f0cc6236c3e68791054e1f843e887a108311ede24c8ac70d9a2b043fe8799150e2ab42f2827310ee0aa428b87b695e72b1c3668ac10ffa1e6457987b696d32b144fe88350a7d2d9e4a5891c96cb20f42b7498f8a7a137c03549438bbe178c15b47ad928e250a356c21f0f59151634886ac835b2af42b781ad0a89263637f8e69022a39ec4c288639daa2b1c5628ec30a6618ca414c86310520ada27dc5150b85127e49783cd0a8d12760ba84fa81b3295c06c811287b33c9c76a8ac7158a14cc38786db09420e9c1bc84cf0c7e172c7788edf1d86037a1ebc3c10649041e4c6898e820b12641958323020e041424e83d707b2127a5b1c9e113ce2d864b28ac496bf21d42f54b5d94e221125adc5b709791a1e41e88330d0d1e3e4e3878f13092d664dd8ab496ab38b455c4b538bca2ab443b887506f52d464828666969f17dc4cf4b4d8ea61f542f281b58d9a06d25a4c6251ab52aae01f831c825f31fc0978c7c948321dc43a885a920f010c1ea8479065520c641889071481147e0b4851e928303245554921924a25044904b47853e09aa5a2c1e100e504ce63e813102652d0e4af82b68f6f2b0456386cd0ffa1a543db46258c4a34f25a0c9fd12ca27c2588cb110b9909063548845163508f611e82408e931d242c84b3f80720c8a59ec86f162d2cee27a8ede96232bd435840558eaa015249ccc5319ba2c4428a800512711ad66fc8e0d0c621ad2568cad10c4d2ce670a8b04966f2c5c5624293852609aa59ac8fb0a22356a597c4b304112cae4fe8b2710ca17dc2fc857713e52c9e494886512312c866b986b8963f3b9c2208ee88f8f1d4c3ea87c6963b1ff445e890c96370bdc2bb89f09633342c55a432b86560c7a58bc9ef171627aa58ac1ed0a592c4e2bb82e513e1270e4f089c313e12c466298cdd157e145412f879d0b552c361a788569617052c4284b09930a39dc06f896d0e312c1e2bd8d02960b38ac55c432b86560c721b2c36511912c0e42a85c90df50cf6411833c96030f7c198891d125e2aba28fc5df0a3d0cf619e8aae95ff0f2455742ff869e0bfa57ec7691219194e4fb86528417082c584820c95f7052c5714af78a2a34c257ac5150c112bce13989ea95db21144f8459385ca164a54aca9504452bae3048a6895d338ac55c8e5295cb1e543a04ae3957e09bc0c281c485cf18f400282e69537340468181f505861cea47dcd3111f5273e3fe89ce8f6f1edc56348fb9a7623ec6a28a9a95c339944ba4adf94a2292a56ecd6f0b912b6e15c83c105fd020e041868295af00fc1aa8322959b27844f8413382662b4a559c7df15712abe1938aeb064929ce4fd8ac7108a132453983ec8ba7174c2e64741843e1d023c0c965158918ce38780df0f0218ca4c7c98f118d2a9e41a8a5103cd247e7738a9d1dd1067614c88c680ab1a4c48f403780aa02f40ce4031806e00c2531c94710de2482517c28507aa28ba4c5c2b7061316dc18448f389d222a626c84d28d6b1acc35a4829905222a23d6cac7150e198c4da44fb82de0fd42d884fa8f5720143354757813a) (ReplayFast.packedGroup 6 0x2b0415183e88237179443b887506f5038e0ba816f072102ae2ee82a88083011c55f865d155a295c2f2887910ee21d455e83bf16021f2c0208b5304ce098c282818f0faa1b345218aa10fea2b042f285a7129224fc24c8ac514ca02ac3988b0b056a10fc52288ef119e211411d8b1a8083197470686311bf2337417880c10016295c63482d7072e011c24b8cef06be1e8469a86e7157e2ab443c85e516021f2c42586f10dee2b0469e86cd077e2af443a8877125a3a0c3118ef914aa1ae442a8e191c5e1bf45628041158a2c8c706826704c60bec55e818f0a0a2b042888d271a7a18c45918df90c463be405587311616397c15a86ff059210fc2638e491e4e1edc1ce8b051c2a380454b86090a2a1e743e780e28083359c56e8e011c2a2c143e68701102616947938e0d0c6237e466e82f10182002c16b8397092e33bc1af87a11a6a1b9c42586f10dee2b0469e8a550d72215470c8e2f0dfa2b747008e15160a1f3438084f11072010420783f907d222941ce8231103d010670686311bf2337417880c100160b5c1cb849719de0d7c3d08d350dce212c37886f7158234f452a86b910aa386471786fd15ba380470a8b050f9a1c04761811509e220e42888d27090a04f455f87f302361ad453486090a2a24e46808d03120e09fc0f881a30081046e5608abf16163b0c08a8ac50a2234f416b8cdd092e33bc1af8f270fe61ad453486091272046c018839c903f015c1e084568b4b1b342f283bf155a21d443b8a5112de12244de85a50cbe29bc4fd89f71305204e3188e0d1bf2337416b8397092e33bc1af87a114aa359c56e8e011c2a2c142888d27090a1794311813d100e0a5c48687c509121f443f08813157e145449c8d011a06241c19e874505a61062409c60914d21ad472a8e6b1cf6261435587f39e4e1e223e5c4970d9a2ab443a887710f2179424c8abf0ffa0aa445e86af133e1f2c13382630d1e1c84393805f0636115c1e0814f03da071239dcb071a011c660c58b0a87af1a3c47a404180860cf426c804111fa0f5a23dc5a7117d0486680873b1a05040638c82b481572b0455e84851646125424c83e9013e11ec203815d07a6046401f806d01560f0415c8adb155e0484080447b95822af415f83e9013e2c4c0ae83d3023211ec03688f8873b397c7348e7b130a1aac76182b5087e397c72483339cd20cc6729839c82372b0415f83e9013e15dc0ae85f90bea0d3c198833302351c6621f87e71cbe39242638e691ca63c9c73d8e65130a39dc355896d09ea1c6237dce5f0df51f7e560829b031e0fa4398451f84ae295c55e44db8286147a1d5c4db07550c5618a83aa8de3136c37844a1862a1bc21d3c4a1074d0e3e250838e8dfb271c37e47cd938e39623dbc9c71cad03060608ab68d7335d435c47a19a1a2ad21b1c6e506c5196632c8ac08c7f02fc31f4755913a285a3a0c99f0fe5155e14185568e2b221c565470791e62b22371c47b126d055e0ab8ac88d63251c1ef894b112a0d12357c875130d1ab60a988588d0f054c383405592d60152338c755159d00c605e80308c97192c56244bf897e2b1a2fcc9e113cd0d6e02f835a86ef0ddc47d4295852a23ea0c7c18f1281011e24c8ac7008e17e4338404f8076047c0f0804f00e517e643289130bf217dc48788288ce32c9c02346618ffa1e122dccac10ece16e43fe84808cb334f442582951ae635bc35c8b0281eb2af408f80f48c7f09d45a845eb89be27322e6c08704111726043856a8b1b1ff45638a870d590b6616c872c8ac32b042dd85608abf0b641644047808e1e045634047958e011c5648a7b0b1a1dbc3b8899f15591486045807e8107026404145079276253a267cac7097e1a64544859a88db061c0c182b4873b39ec7328b0886cb17ac17b43358fc21f44264432b900e2432189c8db06c9074e43789ea808f2afc0e98043008e072c0e886cd093206fc4f089f083a72ab432e81d31589087e2e08065044d076654087aa83af2bec55f41d389321a2c0238487093621e40e981cb03ae07640e886cd158e2afc43a887713e224b42f28b63160227dc4fd891d15ae252410f8ac70cb21f54521852b0f9a1c5425f421f837e299c195821f073a0c4c1a482e315220cd4560439d955e0d3c1ce85e510ee21d45638a87117a1e821cecac1131e14e414082790a0e089a19ac3cb01b10cae1fa85ed0fa2198431440d989be0e741e288c90415011e2f28ac70f02011c55f8ac70d9a2d8c021832b125e247448c887906460ccc1e68e4910f63a0c19a8e0d0c6237e424c846d099e12640238abf00860cac236892f123a252c43c832306662af41ef80bf01b1133e56289871a7a359c4a58c6905ae21dc1ef8ed5158e188c77c8533021e3c9c2678e5f1025133e55e88770d9a290c25387c1133e201c35480a1103d11b65638ac1150e2bca023c6cd158e12642368ac70f02011a236cac914f625ec2c689eb0ede1dc44cf43d98abe0c8a023c5e5008d0f0e6ad8a9686ef2d2414a436591ba1a62176c3650a710a9e72f8e64843f2b1c2a381070b3e148209fc3f50e7a1a1c15d40479bf2337417880c10dc62adc629839313762ad469a86e7008e359c18a86f10f6e33bc1af86cd158e188c77c8e83155a197452b884f10ea38346348b1d06f618c449c8d3d1096349c52a86f71ae614443048d6f0d72))) (q (ReplayFast.packedGroup 6 0x16b42ca498b86862ca41a4478f92961e3a0fac1f5157d261e56082b502c6089a4c1c75f041515fe564889d0afd253e5648a7b146524ae495894e80cf0e4c2e78cf716320d7c28a81f11a4e171c0338a9f152d1fee23987fa92d713c4226495f9592294436f864481070ad422c808281a30d14068834083d7252c0f5495592ce2b1a4a0c4890c8909164488244824f13e437f411195822af41518657013a13a4088812715a511be281846e926f2b04274893692770f7c07449378466089206cc34f06aa03620f5c7ef03d5241e0c488fb8e5a076a124c0350569036612480d891f313bc1ee82f2870b0fd41c282ba91eb0b6c15c40618a72018415c42198432083a479cac90ed2266a472c0f111c9239e029834491cb033c21548d587be129229bcac9111214da459c955159109ee56988c904f6083211bc237104517de3af87ba896317dc258424d87c2262a124c24d04920ae2254c3ef0951225656082a31129056e0ad81da8d4b1a843528b6d1581037606780dd068d0186046806091530b8c4238346912b2b0427881650b81213656084f11099221e06780dd0a91218669788e715b9158e239856288df11bc517419b8a1e02fc0cd44c1957a04742604853819e037420f419b83360a7c42948598faa17943e148299ab61ae2125c79f144a092a40fc7a50d19205e563896b0d260fb23cbcac90ed229f43cb48139c5e1bf2406c1dd03891fce55f827f11a9081e5608ac70d2a1e5430086a7036e081a3efc7b50f971af439d4793860a2cfa198cec30f6e39a4381811506611e3e2dd88e48317010c0c5871c8f1338343188b388cd71ff43668738874f2524542880d0cd50a365288ac4840f0fb4146820705750de61d383788e731f545504133826631fa312ca970c4a019a082c17102090eee73b83ba8e6f23fc70c403b807606fa020ce79077500b60168040813724a404d4733946e1a8226bc6cb0f250fce5a584d6848b2944122418d831a0fca38aca3104111b863e686fd13191b6604782b8875f161c52884cc871f0e3c1d746878ebe1f5436e468584de095c5a3467390aa1bfc70c81151c5e1e3c43146598b3e22fa301ca51032d177655e8ac70d16252c25f81050efa1cf22d2c7370e722b52207c0951585100659884cc873b25c438a438d85ae0d7a1b5ce2f0f6d0cf604f8682866713741ea896885f70b5c120ca5718d1010624c8b2b008102f626f8093041901061c68df90802011c0208cdd05e203040058abf14ae1eb455685e5157a31a4706887905ae241c24a8497090a18c41cb8cef06be1e8469a86e706d61eb449685e5123a25243188485092a241c556887510f2383452b8abd1d0637e424c80bd14ae2af40c7892d0bca24744a48aad10ea21dc24c80ab05f62c6c207839c817b2b0442584f10de202f437b840f0952090472f83330b4a0cf21b5cd670d5e1284560884b0dee13c405e840f0952397c19e836b0b4b04f428a44a989ce22a2200c401093212a2200c38d080112a659388650bbe178c2bb86e0871b294424c8aad125a179443b8875094a26f42448949127e29bc46e895f0d9a2c4c42287d1071911f64b987650ce61a1451f44019cbe1eb43188e0d1bf2337417880c10016314c1c98397008e125c677835f0f4234d43738a5718d224e46988d4b0c061bc437b8b23157a24b47418f270c463be40208abf0bca246443d891d10f22524366836b07f62cc4208840f080217e423f8ed71d863b9c56b839d1ace1abc56086591072392445284a904620e0456d439d93ee27ec1fc8b3107f61b3443b892d031e1cc43ef82bf0ffa22f44cf8aa10d1e1f4451f85ed1332265c39988c686d724b448e894910f624643d686311c1a295c55e8e831e4e37e431184991df2090469381f10d72215470c8e2f0dfa1bfc1998d670d5e2b745608d3d1c0214443048e151d8629a458281150d6a1f343c44333831e18c47938df90c463be469381f10d7221547618e191c5e1bf437f811505f62b0469e84f1084a144430484d3152e2cb47008e491c2a1edc582833284831b34496891d127e252448c887710f612645a687d50b4e290c5608aa109e210943fa84d3165a151c47788cf04810bee366887701561ff445e899f162615dc55082c10d1e27ec4fb87d1032628fc2f68999132e012a020c45b0081026e3dd809b10c2210c34342ed869e2aba122c9671165090e028807283e3349c69785c31669069e7358e7a827b34040f88d028083010424c88650d9a2cda05ecac1017a229209bc94b0be6247205ec10115fe2322020c04104d22d4c36680bc820323241b582ec81b309141218822817b126455f8047166e21e46fc804108fa337417880c10016349c69986e709422b142f382690c463be4741865d14ae0efc2d2887710ea383455e8c6907be3c9c24b863105ae33bc37b839706be1abc3d08ac11a7a212c52a851116422b7442a8e01102e385437e8b050f9a1c0440980d913c217e45898ec307f60afc08a87f30d6a29a430485151272340405e81a71616040206ccac109e22afc56b8391157e2b5c56084f1107234f46938cdd05ae0e5c24b8cef06be1e846978d450a2218c42428e0d05e203046998ac508fa37e409e83c1163e3b0c55784570bea04dc06c80f71272392411082fa872300841b1c09d0a750bee76b836285531b5436c82f684cf) (q (ReplayFast.packedGroup 6 0x1ffc2f98640813325bc04c49b9957e06243f949ab88e626aa4d9c1f914fe132a10dcac1090216cc543869504361e5415d873d107a26fa4d5c3030ff1257e564888912bd02665298644810b021404c8682933b11cc021860e844702842dd8222903b207415c499393c22d844fa498d86662afa334ca7b12822dac334417b8b7605ea436ca7f13150e76436839c88032b2420084d0931722244b78ade9307161c50145738d9a03ba21bc573144210da4bfc2a300ba076a4aac4f10b41222e533862e806700cc15a46a184be2afa27bc769036907e627b8a89158d06e60fc81b90d411e8e4dc834d063d1d4e28887b515811c5655e85db129612f2382c5770e291a161b387048bef03041788cdc86b3299c1ac45c7971629ca2d0c5a115910ed62e3806683ff05342fb41fb83fe07ea149c1850d0909b6136829286ef0ed41bb40a7958e2b040ae88a5014e1f62391c7d50e45180e3b486028ac706444f344a989522b22199c3030ac50a1614283328cd71d4c33541d9943e0762071c17701c519b623989c289d70fe442844cb959213ac2654645959219b45c386448d471a8c560446994922b22231c37308d10fce43c846281a71b1c069430d95820fcc353424b8f46092a01ac30d006902ae44580aa8613222c1844941933a2b22489c01d003207d2479c023003e07d20e6c167039a1c9238ec0430e39234e021872e916f0d2c01583408b6b2b2453e85b491471cf415d883d02a9165e2cb898c843308640a2472f8e5e2afa204c40909e22554525487f94b2297c56a4853893227c23cdcabb157d16863cd85a1171a19a23f7c7ef057520de4a08ac890370d24577834a87e30ff41f88ac9158e12242bf47e796ba1a623aac1510cf2083a38acac7142a2b1c34885f713260fb231ccac51d8618e20c0c22f03ba060231ccec90c7115be0bb8173158e2854504438b957a15bc15d85b107151c161378a8b00d507ce0f98ac68dbf208c1a2465b81ee0f4a31ccac71daa14cc4d5461b9192083a2dfca131226074a2b5ca1713dd15260218abe8a53125c02e8a25140913fe5238ac089fb2b24259c89d11e62e3441b4469811215aa231c2e310fe0d021f3cac70e620b6c21d420b8122082a1ecc89f0f590f467358705022a1c3c36d8379151e172c7788edf01be26141538e7c86db161c26f866c86cf09bc29e431987be15245778348858f27f42c44081810210a2146c27109be26ca0f9c97f142a13fa080cac709e2118a077c965139901fe41c807e81cb214c1a785f481a71dbc1f340a385a20ca204dc75f0b7d01fe181807e804f009c55f407f8916160c00e86ce809320e42c14027958a0c0c28785e50c7211cc14684b30a06142403f80270416012429880d90bea0f642cf865f0ede267a024c4b3051a009c105807f0a1e196c31c809b0976140c2848283165e05440a585e508e62244528853101b221dc4f488750f2612244de82b50f820f4415f89cf100e2b644e940278bca16a4013889114a214c449688c3123a097446688771379009e234850f0cb618e4239828d013612cc25d85030a12022c0488027056a00e40f9834f0072024423980a3158203f445281bf009214a203fc101051a12cc281850904160364259828d0416179432d809b098e140c28480d3007e00e418c807f0a1e1da44e7407f958208c411682330a72009c06780ef056a01fc27e892d10a60f1c241898b01ca0b1a051c76906aa028a080c89114a224b440d40fd845e0402069c50f06ce18e423981f311220d34190892f14a222fc2cf84a507be13f40f388c709660a34105865b0136131c25d8231045e009c07e861b056a232c15e80570dbe0d1422b898b01a62b1c06788d313a103f6117823107be03f41178231000600740288583068a262c56382e312ce1cf406940fd8572214c06788cb119a1264245898b0d362b1c02b89c7056a03f403f436795821da44e74101846204041b3836d05711b3e41c869785720f0416d841e8cb72af42f989a50cb61dc43b7899e8cb7143c32d468788e6006400d8a828cb71b342fd463990ca18e20fdc15103f61c5231cc89d114500ee01d82b88c4f09fc4d944fd91221972124c65b04910b260ac8906851b143c34340af94a602b644e83948147024415c85e50cbe0a0c4c7828d0145026e00084b30a061424448809b069a02b405782cf05962b1452882c901360d3444882cf116d0b2649688bf03ce16a410582c90c4e28f451c876f0ed2212456088b50a721264001848b158e29dc27e462791221974252854909161eec56344fd89fa18e2164c0d904150a363678ac084f31fd440285ec848b09e4107409b860e2ccc26382c905c612cc518830b14f6224400084bb08e60a345628967048a1eec04d87550fce2b042f1882502fe2b5c2af892d094a295c29c893f12922af44c188a50b52059c31383350d2d28c6263830b158d17de34884d6813709145608891002e005404d85f708e60fac2af8ad7145f09fc29c8061029e14ba3f3c017002a224404d8ac70cb61f9a4b5c96b159107260e581c9068128965928342942f2e3c4f649e78da6273650a89f0888734bc4258d4b0885271e0b386950b8126ee2d3892d0c55266e4968885148a232c48e45c58bb62d9a1bbc3930b9e33dc58c8d310b8a0ddc03346e19d861b82312c75d0b29171e2e38624931b) (ReplayFast.packedGroup 6 0x408741ab94622b1a05bc499091606ac563407f82960862012c07f07f62b1413282610bce009456480b7096622743d6837515822b242f38165092e25fc14a84130b420d9c29442959582059432b85c101f214a416d829486eb2b1c32080c5133e14ac496436787be21f214ac72d157d075e1fd84491525071e1e0849711ce207205bcabd14ad02ce1e082db068d01d60a48aae804b009405b84df06ce01fc56285e704b2295c1df892d110a2af41ef887b0a560324063805d10f221dc3988ac7142a071c012825901660e8c03a851e838f00b435883f314722b0454380ab154502de03f8a57110a2af406480c70e62152c05b80470166147c0e581d6816f179c496852b10ee2b1443d8a57157a031c0648731158e043c7938e49066e38340128d270dca071c62983930b9e030469986e706b237e45ac84430de218c437b84f90a963be443c807f00ba0efc1ef8c690c4633741b38e8304d21ac41a083c1016e20ac28f86a10582267c055829486cf01fc1b0c023003e2afc0a7872d15c50d664328896865f2b8c0f08abe835b2af4401868b0e2e06b20e9c2f703a5094617b8250864b12644f54229869e0c920e3c0bf157a295a066c9e10a920c7a03fcac500fe2b1c0668a57157a032406381c70bce08a43b8868084532b14064807f158e031c3988a98838f1cc40a681690ede257a0d0c9fb0fc224d4527866e8207283c4fb89f081ff21bc3a540cd80fe2b1c56483f907ee095c55e8a56818b2b243b7894e80ff031420a841b142a1b341fd8ac504c2179c066807f018a0fe41fb851e80ff2b242bf84b30ede089c2e0899f00ca27ac3b7889d10fa10f41ef894b00fe2af2066c0c5057e190439880c9157a295a062ca150d9a00941fd8ec3158a179c12c85e903c6033415f864101fe227c15f86cd07f609942f380c5017e2af4401894b0b6e04dc48b8527125e21e402f854b13e227842a4871d045217ba07fc19f0a96032432a40cd942a1b341fd8ac50bce03343dc8803129e2af406480c70c56152c0b6869103fe18bc4f840cd958a1b340f18a1507f609942f3825906ea02fc06381a1018e032450a86cd07f6179c2cd810301fe031c56286cd142a0fec132825905821a4421b836104ae033439384bf0ad202dc39e834106920b0c2fc83c103850686315814d02da0b04348836104ae033439384bf01660fc40d0873d13e2074c1ad82c313c226442bc8abf038607fc2a783c10f620d641978aae833f349c3728cef0bee34cc37386cd03c637e45ac84430de20f643188e0d0dee05ac0a18d2f1d063b542998ef919ba0d7c52b8c69127207c42e186b910aa386471786fd0d1a1b3450a89f119ba2afc4f089eb10f23be462986410b72144444f81e31bf21a2c76a853319de349c54584df131e0d9c51c800505a20c8c42b85ab14ce24f40a4819f0b2e1ec40e3419f857604842c680671a7a38042e987890d6a0f444a4893f0d9a28544f885b903c6067c3b880ad0fea19ea0cfc6cd142a27c44f089eb10f2067c0cc86290b521f4419a84cf041a211446c88cb046a19ca1e8c7cd1caa0f42346ce49021e188c0558f271cbe0e1a1e8cf2707a119ee52688448ce729343464655957a295a320cac90ee215fa317c991097d18ae4cf852b1259166e4cf89a513d6152c5644375942a177434883748ad72af432a89450c81133e3e883350ad500961fd85e7004a1ee43de875f0eb61d7456484cf0b360fe41fb825706e9166e563899f144115b633a8b570cf515ae56387e713e114ae48d8b851231133e2f380250f721ef43ad875d0ebe2b241ff83fd04ae0dd655e894b1216267c2b683751235094643289fd0ad508a6059831e804b1f541fd8ac50bce02643158ac7004a252c5c28abd017e0324063854b144a244431784a7133d009656280990d9a18ac39c802507f609842f386ef157a0324063854b0ce62b1c562873904a2059c3fe8805109e285425385731582242c45689fb0476247429580a10b36249c267822903f221144688a5b143d19ce5638805142a15cc25f89fb0a5518be563859d0476165c56888dd11b61cf40aa42959d8634f414a8e5f0d7219ca315c3f907ee095c3778abc804b1b342f3862b158a02643778abd018e03243988ac70a9602fc01287d507f6099412c87390fea20144278a21094e15cc4cf88ad13c227ec4fb859d123a093c55f862f124e0d3438486e292af22b43d6470982a21c22315c6ef157a02fc5628099018e03243988ac70a961f542f38a25122218ac2ce84a7133d20261688aae89732a044048a1112ad0096230802510f20fec56286ef157a031c25c8ac90e622884563409981322b2225cc0af0972026251cc34f06aa01aa518ca150d15074e50981d2944b0fec51040cd819a009415a4a218d9a28544f5434388460d0c0288ada912f24cc2f38897170a246a50fc7a90d19225e4328896942f22843d640e791420f3c0738918911722742e24629864e24f4314424f9116093a314c32314ce17d43144a0983f229fc2694a0382ee05cc0bc8a87070927a63ae899e85d321dc17449e787de26aa4e9c47306062a2a192c2d1064925863fe89608e3b1c7455f49d18042008c18183c105b61a9e245841e836f1a9c0db8600884f3b542138ed6939b201c14f8798938f07e4269495192a22c9c7068df910d1270e55e85bb1296))))) (q (q (q (ReplayFast.packedGroup 6 0x182454b8e010f12394c7358e7b130a037c76f863912da39dc72f8e6482e3161c4a040918122084a03fc07f157d055e44e88a10ef5005e36680551582009413485e702e207a402c8959002e179c134802500aa2b0402c84990161005e00b876f0ee202c44cf848b13d5005e06380c900aa2b04012826904ca098456484f109a6055c00b885103fa261a0f4ca57157907164f48aac816325640638055158200941328261157e2c2c12b844b05be02c20b8c17100aa2b04012826904ca179c02c81c510a223da0e2c95900aa2b045628b8512aa055c54c4171957a295a0abcb8507be032406382b505be112c02a8ac504c2163c05880b50b060b2c01640b592ba2b02058c3df15820d040ca865a80ab00440128ac504d209942f3825902ae05c474185e9110a071405f80c9018e314c05581e907be251c1ac80b70e162ab46fc814d02da0b044b986d510f20ad402a8587075e299450480b5016206d438285410e4600b40a888b711fa207202acac510da0b0415a89470c6221e436a8973129631a470683df125a173c060800b110a188c7248ec3135e2a9407185ab16b234d4373805510f2277c4c682010ff2163202acef903e2080c5638055157e3374693825f08861bc437b84f9052907c62d58f27129631a4677879b0ffa19ac0da81211a6207c43cc8d270fa21f8466e83b5151a1ae476b882711fe1bc437d420385be2812100c473157d07a649688850bce24720e2cabd1296221449684a482f31f84283417182f2055c13480251366071451980c7019207a40b88ac504ca179c12c843f056a1ff416089b30cd606d436687d10fc223dc55f836d028a08244d5820f02ce16a4081830d10be1e944cf84190b1622e444e877a838b09a401289b30022179c0f5889d11421dea0bcc179158a25bc100417983d205c40ab8025158a09a413285e704b22af4064896f12e22b24265843f04ae1ff40bc81c50ef6285c55f88a1102a137c27684e7028a052c0b3807104120c341ef83db07060e24123891712d2256a100cac904d200940ab8171136615840b3801104ca179c55f877b028a22841b8825703d507a65628ac712ca2b1c50a8269004a26cc0f48ac70d2a0fb20f4cac5158e05c413480251366055c2f387fd090226d450a81b511b6235c3d587d10eda24720b8cac50bce05c40f48ac7040224fc4a48203066a13da101c1e9158e2854562802502e207a456382691366259c34a83ec8403227448e892c83d305c413480251366055c0088ac50bce2274259898305fa032c0f5826503d2095a0f5cabd0ffe16ec0f541e996162afa0b8c269004a03dc0b889b3158a2b1c41e89c512ca05520b8c269004a03dc563869504d2009407b8ac5158e132c10e89b302ae00442f38259142a1a6c421817101921ff40e24171957a1ffc2dd81710f2107260af8192838b05e403a8abe82f3242417b873882e3270c4a581e90fdd055e3b285e7016d033656087ff0b761eba008c0111582179c562847d016d01c6038841d11fa08241c4837f0782102c1a140b7925a02ac4cf852a80eb2b240c984df0296083a033c9e30199004600885e7066d016643787ad067222842124011957e0d9c05b8059004a1f5438c851f05be0d641808e0d0c6217a42e780c100162d6469a86e71bf2349c22186f10dee33743f087d10f621ecc7418ef9058a05e40ba8ac504d209842f382590242019c1808011087e1dcc1678193114e055c4b789cb14de040c51c841900e9019e7248a570c46175c49683bf153213e455e8c6912aa0f1c49f80bf140a314c677835f0a2a07c435c88551c3238bc0b88f27084a134c38380b109ba397c0168331083e0bcc3c483531c0204cc033417192de262c081847081ef2b2427884ca80b30d9c012826500b20544428851f06ce0b7c05b830100b20544562867d04ca09640e280f70bce05c40e483df077d05c6366836705be0c0402c821504020b142f381710f721ca4393805f09320d041ef83be82e31b3413085e7036a210455e8171069e0d541b183c082e30b7c180841f09321c9402f845707be256207bc265004a2144562825903f213c4564896f113a28cc23483a30b0e15d202dc4e512d101661b3805902c6147c18085e704c209a4562802506ce016458781630a3e016c16283c106aa0d3c0008a570bae2ab455e8877013a0fc429d405b80b606d44208abd05be107c2eb892d15320f1c22b80f700a20f4c01682cb0a71016e1b382df016e009456282690bce0e8c5648425130222840588abd083e00b202cc367058a0094134826504c2179c585805b04ca2b1401280b706ce2c2c1ac8a51113a2b144b7802504c2179c32487e300b2089c2e0844b00ca05c43de887d0ede1dc40ca899f064905c616283c108962b144b7817502e219141ca87d90fee19dc34e89e1069a2b5c3c982b906ea0ad202dcac9084a13c402d88a10896295c4968aad0a3e2af443d83c710ee0b7c3668203078202741f885c0840728142f388b508ae126402f80f7089e080a1f8c8bd03690f46119863687472274562896f0bce1ef443e876f0ee2252c4cf8abd13d6031c12b849908960b7c20f43758196157a1b3cac5158e25940d542959e4e3b0c0f886b910aa386471787b70e02045443189851cf6397c734415f82be1d3205bc025158a09a413280b7060611ac2398abe8433) (q (ReplayFast.packedGroup 6 0x2a060c0c11a65133e060800a89831a842e144b38d4218221cbc6a11a610e4e1c98396884b0e4c2e742d785ae0e5a033c96500cd0ed65728ac687071d6c1c1437786ee0ed218ac6cd084902c633c80b08523007c148425987960962173c6e705ce0c52256c6cd039112965608d3d0a221ba2235c2d70b9d11465608d3d0a2206b20ffccdd05e203040ff8cdd05e20304005866b1a4e34cc37386f108862d6416b8c6914ad07fe5608d3d08a214443788d5f1a9234cc69a8d2716b20b5c0ff8c690dde1d743ad899f129614ac48582fb8c420bea234c5bb150e28b2228cd3d1582002c28886e8816f179405b444f8eca1d9c0fe444987ca038221ec76f0d0110de4cf89f4870b12741c241df83be19fa216c9330bca14aa212c7fd15f9106e32b81c68617032c18544158126137c446441393221fa2205c17502de287218bc31707e720ac09786070b550d8e141815106c50fb655e80bf053613021d7cabd017e03d21acc3591591044e6808d0312261d0c48f40458c222b1a015c02b008a044a1d1c4df03a50e564428a6283a7074c01383ef09a90e265828b550d821aca1c3c093012d0bce1ee849505e50e0e36385d886ff2b1c16f843a82d705ac0a181690d9a21244b04375957e09bc2be4157957a252c0ab4059927e01621b8c27f0ab10db65ad8abc86cf179446f436391a62afa1afc0c70a4108d63cf823515810d661f780f68687383431886f686830b8c5584339958213c42a94331834a06ea192c14f0a5d0bf608e8a2285f71b4443b87f085cf110c59041d389a22ccc226415382a6050c0e942d594a22b12163c765147d0a562c384df0f2d0a4600c802100d509de3cd860884a32c9c449888f04a109a64e986cd0426015454542658fa21f8456a426190f22784228858883c71b340f1425f90861a7a12cc2770a0a11e416a416187f20582123c6f30dea1b0470c423b87260d7a10ec5e50f8d08662f28866842728543668acc841f1b342fd42018ada2b120ffc2d70bb631a20fec99f0a2e2882037c06f152907de148829d15a507c60fb8abe83d3267c160843f056905ee0a98abd10161d044a5817a83b724d429541c994362cf20d6cd491abd067e09782e6833314ac48e889f133d064e432852a82e72194163417191360b92012c9fd0049057e3cd8aea82af2af4405842c81932b1c4b28a1507d902c60a889a70ea9024669385110ba501fe50a86ec80cf288437784a713d10166493891c80ab21e41818b16804b15244f08066802f014c0f081da8023004455e8a568023015456080170022009413485e700b2125c058401180fe009402a8017158a2b1c4b28ac1109e2afc008865502be05c2008cac7142a00445628965002e009413485e7099607e42b78091157e09a40128055002e004456080c90391024655e81ad1006177203fc269004a005c1998abe805f19a45644011925a221403f85a71a4e1b9402a8d3d158214443748011005e05cc2d586231c922b1456385331daa005c0128ec304d2179c741835905f6295c19b8aad1bf2173c55e8c691c1a21d443b80c1017e18c44c6810f1a66314c77c8f271a92397c6af8b591a5e35141c386a119b901fe0178ac5158e259400b802504d2179c2a388ef11d6295c48e8abd1292232c4c680bf15a21ecc3e887e1099e283420c402f958a2b1c4b28011004a09a41fa8885125a2a942a3858714a2168c4e3856f0575005e3668055158200440128ac504d2179c00b896512de25cc5638ac901ee109427888a109a6295c49683bf155a161c55e887713ba267c55284ad017e167c0cc88cf0f72165200bc1931d0633bc2fb800b0bd22d6469a86e700aa212c56286cd002e2b1c0f18df90de214cc76a8d3d15823b0c2f380bf005e144403f8d2714aa1ae442a892d0a5621bc70686310dee386471786fd03d22afc12c85e704ca09a456280250022015456085e9002e02fc064802f00fe24b40ab891d07be04dc6348ac70afe397c27086cd03c614ac43786311bf217dc5ac8d35109634f452a86b910aa383470c8e2f00161b9c37886f710ee21e443d8d270a22314c50a853d0c4628e4048800505a216ac557879b078a0f2c3048a971c021e24073819f0eee11ac247861b1192052c0b88074833f3a0c5638a150d9a3b0c5628ef913e2067c370899f03fe3c9c4cb80ac812314f451c898f0d0a014404841e99c92188c52b87bb0f6e1c046348f27022a1c3c66e835f1272182454b8e010f12394c7358e7b130a037c76f863912da39dc72f8e6483272af452b41718432095a073c9e108e627c2048c5f9068901fe56387d5094e02445638a1510ee267c456859d0b2e08ec03f892c812314ac496407f958e2474568873d062500be017894712b100be05f80c91d0617dc00585e916b234d4373805510962b143668017158e078c6fc86f11a7a2b040128ec304d209942f382591c1a18c437b851112b2252c5c28c6903d22b143668ac703c62854017876f0ee21d7c4cf852b13d6264c55f892f06061a1c586898f02e21a12017cac50d9a2b1c0f18a151592064c3bd84cb09be0b0403f875d133e039c4f58993125e2afc1818687161a05140a58539012200ba0f4ce490c4624b455684f910f621dc52184891a4e295479386b910aa386471787b70e0204545628ac70a663b543878e4919de3b0c66e835f1272) (ReplayFast.packedGroup 6 0x8e40b3883b03a61364411845713be15fa2c5cef9085a2acc72981a7130a0ef42c58e5f1cc91b960d38985077a162c72f8e648dc72b1436d80270d9a22244b7843d0bca0684081898b00b229e4370ca6f08b90dbe6808d03027a0dba36dcac51592227436d871a88bb1b34132845c8db72b2421e422595820274118806f844a01ba20dc83908351b264fb8a0f086d13fe00c84fe85ff0b4417f46c78f462302360c0b50d9d10f62f2877108791ae618187fa8b9725bc0b9420795821ff456389650d9a081a0c0c3830b9619ea0acc15903011ace15182b08a8b1b242a246ad92ea188a164c40105921a7a103cac7142a081a10ec7fd0439177e2f185df0aed1a7e39880f68b1725d459d871307060de419e85cb1d86162a339c96507ed0a9e15386728303053c0c0466784de0044333463d957a252c3be415b803e008c0ad45298032006c0e3430d95820adc45e868f061900ce225803286030b7c1808346816702cc15c4465957a0174294831b11e909161168244846b1b34232412f9a4e31a416b8d2f1a8a2af462982350676141c002863d025e12ca11ac2d71a5e314c6a2833b0a0e08d434f46518d62034432846a595a6121c35846598a560f1c43c80488c8322041074581961a1a12267c0c1099d00ae55e802b0b0116c6318836a897b16c425e457198a615c230eccef18a62afc66e823b0b6d13fe560829b003e008405a8b0f09fd03164bd8641144203144cf458f8d5e28820cfcd2718d22afc69d8cef18a6337411d85b7157a168c6978d4515820f0c0cf87b50caa163a30bc8850f590dde41682ba833f349c66e8abf19de314c11d83770b4634bc6a283c30d7a067a2dbccdd06ed1636008826f16a115c655e8c67105e09da28ac8290b1a14521d2c9470bca1ff41d289470bca25e43b38765123622e444d88ad0d9615c430e894c874b0e94486865f0d8e22b448b891d10d6185c42f437798a61a9457a419f9a4e314c2d18d2f1a8a067c0ba81770ea60dda0cfcd270b4634bc6a28cef04761cec2db819e86ef16ac32c419f86ee067c1e145e79582144469e8d2718a6179c53486a58f3a12cc2db81770b55163e6938cef07861f2c1bb44f59d9613d22c5cef10a66162a1cbc58f19ba0e5a350c0df0e2614cc76b469f8b5612ca2c7c5d10b1d1a4644e87ac8b1f34ec6a28ac106761f7c2c744e189c2212a017cac9113a25ec01745b9901e254c2dc468d911e1ab2341cef90b9517c62f8827c8d030d441e48328875b3b0c3e9438f8782165403e42ff8d020bfa020ced7008221c43898383071e0cf42e58ef31db63b2431183ac8d030ecc1db8ad28b173b5c7798edb0b15056e396815b057119ee19e83788cf32d3c42f899e830f1bfc3c68115030d19de7648676875b39dc1d644f589ea3b8206fc0df0e2119de06f8ee08ce739ac73e46699cd21c0a332c6e50dd1133e26786e68017002c373465b8dca1b9a260cf25151d0e0e79386da859b3c9c166433d9e4e2a3a12fc25f056d0bde28b82f682f7200c1c140c7818e0cf20a1c143029a05ea11cc23915810e5e2608393072d1556043855487ef285436689f087cf0b3c012439b89f21c021bfcac707ee0dfa051c34f0145060e02e8ac105462b1c0c1826795820594133418387ce2b04563865b02ca13c424b81830735196e563873106fe0ad2304c1af0c110d9e49683668cb312cc1e144a58016129232bcac514ca29ac39e87488b5b16b41b54237846e0f0232acc7f0cca31f2324c75b0daa2162029c3c100a60ae2322c4eb056918ce43789208b5b20a443442359aa608d46a84369804600841b4409995921d7c04c45998b5a16643124187930a3c9c3194031830e00c231cc7d713f624aa1b2c92306c918be386871f13e118ae3d386ea8c530fec4b784ca8c43033c016461b813e1cc21cdc21f11f50b2604f839b0d0509ae008826a815f1d7c05742b185920ae20e0c2b1038118465828526885b2194216460985a20c7227dc7370bad0f8657b84fa85531b5405583e10551181e509890e8bf7112c1144391958200641c845f789b207ba2f7ccdd072517a64448a4a8bcf2b0469e85111621162e2c58ec88bb322f456045d78c620daa2e9c51110c11746288833a8b9f2af4560809d0b9d089640387fd0449078643c83df122d01ce43c892f1231014e0f0805300e5147e700851e8aff017c2bf42f7856e0bdc4fc45cf940e0462217ce030ba110ae563842b166210ba273c4e709b2074a2e1cabd129617cc3ff87788b7328444db45b789662bd4415873a89ff2b043ab84fe8b4b2afc0c484730e69168e1c98cdc841708c4105454b99de152a2d0c5f31349166e0c8826f04d50a2e44c865885130a2c14488c4839f0b842a341b38366073c352439387262c643d089d50475165e0fc84f10d31165627484ef1045163e27d833b0a0e1636288855e8b1725b43118e768aff017439045238a4610b22bec01104d515e647785a48adb0f3c1d1456187ea238211cc2970472027411243a389e20e8a2afcd3b15e9156656087fd0c01123624689068aa72b0469e85111a8a20a22a7c6cd0f810b5e16b8b190f4227541c6454b88d633dc3d08cdd071914be1cb8cdc85cf1b9417345279c621f32290ce310df9091e42a82468a3f215470d45159aba1ae2283cd5d15b913de2fb8d3289c317dc69a400b8bee))) (q (ReplayFast.packedGroup 6 0x24bc0cc42578c22095c08a870f0c460ada163c2a7130a095c73281150d5a0b1a196cabd0c9e12f2191cac512ca195a0e4c62303910c5e4e087e485ef27c44f788770a2d0b1e06f8677058d0ba60c6856c838b1d6c0e241d39296176c377817b03a50b3647788eb11622bb2038c89d12de1b340818070843b298410e40fd8a7203f430542679dda099a00bc017157a295a164c87104c109de59d871304b60de419e83ad04ed0ade3c6825b130a0adc1bc40859a4e021455f42c784c6098433d42b790e2098419e42a987be251c328405b87960a0402d42779de61a0a133cef30b5d098e77882cc84c33bc4341425d9d921b0a12dcef90705095e4098668844b13e4334420590261bfa0eec8130e0107262908700832f0e24293415b87123952042c085072d051641f86c68227006c0ad40eb917a0bda063c50f022503160628ac8810b168c2974017958a005c55f407192de17940d0848900b2051422e4017958e031c56080170db60214038843f01d5026e4b785e503421b343af809b00b2040c0a28a7908b903ae0ca858c80e31b6c03880c715822b1c27880ea818f2b1c36d80c7032e02140898abe818f01c4562889d011625bc3b48145018d065e18a8070818f25bc44e85e503421b3402c810308b9021636d8085002e2b1c21f8071098a131c0638ac106be036455f4145949a29bc52540d9831e1c6415a40c780e21b6c0138ac512de17940d087690d9a040c44e819700b2293422e808b94320e9a042cac700e21b6c56284bb062a03aa03ac9e1064501c65628abf002e2b1c36d843f0392022c0388ac101ee0fe412b84f10c520a6c0c781dd079e1a7c164842d080202141f480c70782101420b8399073e2abc56d8261155501c655f866b039208140c78ac70db6005c12c808b087e137c137840106e622841e789050e62051440a84cb00ea179427680710846107406c81e1083d087649a89fb0cdd081604580170db62b1c26f8a17080107260e485e5023614ac49641c9840a285c45081c90bca1abc5564205802e2b1c04586db09be10020e9c75d1215022e36d81d3158e005c55f80f90115077656384f100fa186c053408b811619ac56041d38116179408d852b125905c636b82a881f3063c0e984c30e320f3a045c08b02e20722019cac109e2099c44a84970836058423686cf01f200ca0e4c6db1582005c26f8ac5157e082c2f28ac70db62b042788839002e22144968aad0cb20f1c43c801d05a200b440e415f9a4e20ac35e815e81172b1c00b86db03922afc0c78ac50115064e499819283a7137c4b5835f0e61022e2f284df0156221405b8aad039e07a404581fa825704ac23b8ad2839f25cc34782c68393273c3b280b682e31b6c00b8ac5158e286c50b8171074a1b3456083a3167905c628783d90f5a05c40e4419586e60d7a0c1c5e30da205ca00bc183002e2b1448488850329061e14f846483072afc0e786db158a060c00b8ac704de044c0c341cf802e273c3b280b68307060c00b888512122b140cac0491482209442d41838db6060c2878017158a096c0c3c885125a02ac05b85e5155a248c0a6816d12e61d944be805907e2040c2a089490fa21f84132815110fe17b453a8547009616a44ca881f0421060e00b89cf0eca02da0c0c50f043905ce2a8856705d104ce43b892d133e167c0e7411387de1ae2024ca65111e1faa020cb270bbe05ca015c5e11685005e55f86db158e2b04278802b092e099c0b282a306fe01740c1846d12fe0c1400b81dd0c2e087c059402b958a392462985a309c2129436d8ac7009210b46fc86f10c62185c70686f709f22214556887710f217941df8949125a21ec1e3805914ae3a0c56086cd0c4613c476b804100220a6c034802b0b9e3be458f8113110a2ab443b85e500b21b3421e8a5112de06844de81030dc1044e08987d50b4e290c31c8aa10a8e1fd447788cf116221143128b1a822738346938d2f0aa621a41b58ec31cbe061a020ce4918a6168c67784e1094a1b6c5638049085a37e437886310c2e383437b84f90bca22145568a5718d224b47418ac10c4613c469e8d6702362c8469388690a2234bc1b58d450e020cec5598e53034e26141de80eb008221e41e386cd158213c41f7848b13a2277c25484d30cb2137411c8391044a0a9402f86de80833be40208cdc81d7221455688770bca0efc4a4892d10f6016430b86cd087a29444b789bd0dba24345378265100e040c1c889d10cb101a61f787fa808337e47068ac10db62b1c2788ec3107214446938d3d1dae314c11d85e70d6a1afc1dd804110e21c4c0c08ef10fb6044c18b4049958a1794442892d12320efc02487d50b4e29941b38ad10a8e09740bf8aa5119e290c33e832d0eea1b2c15b82050d1101262f288850db624b448c88790cba38341e38a5718d23a0c3718c530b46138425286310c462b1c56084f11a7a392476b8d270a2220e469785531a8a0eac1a184f90092143c00882630a0a142c27f8ef900560f0421686c108ae37e4242886906d61c043728e5315660f0c13b8c7d026603ac49b40499c92221432e8c530b4613842528d271a5e154c1d5834309f234f46a28ac10a22383474186e30c463b5c6b3833b09f61c042c586db110a197456085e5125a246443c83c7077e2b1c27885090916140c4e886cd032a0124452809d00d2) (q (ReplayFast.packedGroup 6 0x25944278a2110ea0fc43e888bd0d9a285434a803f0ffa078c03f8abf0426163c2b982950116086c06c8581097e171c4978991127e073c0cc40d395921e5c2da899701a501c61f0807080ff24b456280330e1600fc00b89650bca01fc54380ab110a20841e38365016e04dc02c83bf08fa1a4c4a480c50ec20ddc00180f7129a0cd450a881681ef221402e8011053e13cc18d83c105720aa4310881a818b00fc2f28033002e2b144b285290b1e00440c3407f925a00cc00b8ac512ca15cc51086cd0ffa213c43a8799015622144cf80eb08fa265c552405b806602ac5628017073a05c402d40718ba201c202dca13150e25944f889eb10e6153402d80ea80e3157c283405b8d26104a01fcac5002e00cc2e18abd0bb61ffc31e873d0b7615ac4e185b9150e259436686730286113c234807f020627ec28e8b6480672b0403881a9054603e400b8067158a259455f803f1592137c02d805d0066005c562896510f22882019c03302b2053c29e8535142a042c122828109de03da019c8851cbe019c03880f903522afc01f8ac91582137c105805b00663b542888c53084a349c06084511a7a33741c98445105238342168df910d23a0c31884cf07560d0c00b8ac50a66031472f8067002e2b142998ac100e203e455f8d271a7a314c66e8393088a144421280c108a220a401f805b1c1a133c1d583431d0610b456484df04160f040d480331daa37e4434863112ca3b0c12b87dd0786084c0d5868510ae0fcc49784b30b8a31a2062cd6706761f747618256806710fc019405b802e2b144b2886f02a6181c4ab403f802e03140338ac5034217940d48071157e1a4402e80171582227453d82a301f2259426f819300b200fc00b8ac512ca21e4510403f825613a427784bb00b600fc096814f142a091407b412d80ce2b0407c84df04160f0415c8809158213bc27484f101f201c400b8ac512ca05241c189490d620c640038499068104ae55f869100ce2b0400b80f909be082c03881a9054614d41e085e503262b144b2812b158201c40d482a3002e227429a83c10bca29ec07c8ac512ca0f2c1e2892f029223543588319038e1264243849b05c6146c46489fe82572abc16882b904262a2a07bc0f70b2a0b8c4548349090e140201fc05d007e04b40958a8a83532af452b41318f1a188a07bc0f7158103e607c8017158a179412840f9958a005c29b88210c6239240338ac10a22314c2128d270182114469e80f9088a20a46fc8e0d10d20dac72f86230f1a133c3788247044a17944968131078e01c400b8ac51d06295c43d852b130a21e443b83bd021e06a476a827712ea399457487dd0676359c2f2892d10420f1c038805d15820a8c00b801106c20c6c0e38ed506fd06a656084f1083506564c283888263295c55e40f998a60e4c66e40f78a6a05644e4859680e3005c56281e3002e03140338ac10a22314c2128d270182114469e85a3088a20a426783ab1bf2091c3188017158a259429984ad144221dc43a8e0d10d20764741807114ae31a430e83c30fba06a46fc8067158a12b47068d271a7a314c2d184451582144400b8a5718d218741e187dd12ca288443a887702622afc07b819503b201c4741842501821144414886919de337411d84cf0756091c318853301f2359c76185e71cbe0b1a0d4ced51cbe3b0c12b419580ce2b0456284ad0262137c00b8abf04161b3450a805512ca084c5458a2110ea21dc2f28abd100606540118005069e215c4978137111618f408288a1113e0aec2c981ab00be25ac20880b2832b2a2c26f8685032903de0338ac10a22314c2128d270182114469e85a3088a20a46fc8ac5095a3834434813109be005c55f820b0d9a285402a896504262a2c510887510ee133c1d582470c6214cc0d48e8314ae31a430e83c30fba07640388e5f03ba2b0400b80f709e2104436741dd9daa3b0c12b41d9929207620d4c0671582144462984251a4e03042288d3d0b4611144148df9158a12b470688690262137c00b8abf041633744b28a2110ea21dc2f284cf0756091c3188cef0a662af46338571105e200c1e187dd1d0612e431e80710e76024472f8ec3058d065611a8283131d04c603386311582144462984251a4e03042288d3d0b4611144148df9158a12b47068869099e0eac12386231c92005c2d881dd12ca288443b8875021e14cc7418a5718d218741e187dd15d2069c4c286ab1cbe39944ba8ec306bd03660ca818f087e1cc406c406780ce2b12094c8ad0bca01242d3892d14ca0efc3c5802a81c717942ce889f0c49019e07187d5043a005c4b2802f0bca28543668a21094e190c33580670206084c4278879023621d44cf88ad157e2b0455e8a431516004412c818f05360afc2ce86251542028402c88050fea046422e81c10992296c09480a1119e0c4c37587a907a504a615b8b0d02520d34167864b056a241427581550192234411e89a082532b041278327025204c41c740e38bca1f5402485a706ce24b444289bb14ca06a446180e313ee1f5410e801712ca1b34427827914862a8201fc355007e2d12163c6111bf21ad40ad82c6847b08f4375432392ca0e5a071c017158a0c8c53280e2872f2994345840287130ef413b435f81be19dc1af438387960f140a485950d490dfe5628ec30a66037c438835f84b6098419e8378856f) (ReplayFast.packedGroup 6 0x9bc562804303ea2a6c0a28abd01862b24287896502ea161c26882ee81872b144b38a5102e901b655f804304de1e743e783cd014607d4161813f079a024c03483290c1a0e8406180e100da187a0a1cabf158a00cc1818ac912ca28540638259027a340c68081f10f3a1f3c479891302560b0c0bb81f50782064c56480330a1e1a5437c8ac1007217940a141938d3612fc1718847153a0bfc0a0848f0695061e34d849305c62a7417f4135957e09bc6818d0103e20dbc0fb850d04d5018e00b8ac7026a018c0fb83d28303252c2b485bb0c9905f63b4817c827f0d5c09f411b93c2046a0bfc8eb128a10d20bdc0a10b762b0427885c082eb29ac1f1847505f105ce0dc8ac1110a16cc3994171958213c441c4163939a2b02062c16f0189055655f84730e39054e4f089fd0237152408d41479bf218c40ff86f6828b02fc17e412d957e09fc4f085490e5d048648089030241046e55f83210782053c0478331042103b643a83d7133d0316442892d158a01260ba817706ed00be43880ec800b1f540178033002e1794002804903b21b34062850f0f8a192408d81db0a561fd456289270eda259436484a3038218ac56a40c5958a179436687d5000a04b455f866b158200e43e287f50236192400b8a1503b201244b280c50d9210dc251852b124e1db442281c10c55050e55e894b0715012644f8598800b2b140a180050bca0d9c496804906f605fc2954143958a1794019802f028a143c08d852b03b6005c0ec87d50d9a1f143fa892704321d743ad8523157e24bc50a81811582142428189650eda1b240a18ad5038213c41698147057a0ba20a3c80704321d743ad8ac10bca00cc181801706f6097c421834d137e2abc0b3877f043e08da0a2cac50bca1b343ea80050f8a1fd401987830cd62b041ac82190eba046c324801703b22594364852b0287005c50a89650d160314493876d03821a64095884302e60dea096cabd100618f2095c8a3002d00be01780168253142424788f881db098c3e980ec82330a94179410d84c603b613380ec82030e6c0d38115130a1c3c438825b04c203b619e8378807f01a4442803e815f24bc233409b87d6220a04ccac512ee0d72034c069013202bc562409980d22b1404c889d0135026655f8ac7018e026456240e3958e057445582eb014a06ea06bc15d11e9029e2fa834d03cd01a603485f3129605ec0e982fb033101a60348ac9157a02fc053843f0d9a03b4562866b15820a6c23183ed09e22afc12c818f0c7e241439882b50a16058c0a38339044e028407181e9162e126450a810101ae043415c80f501fa0f6c0f740ed814e2b240638abe814f2af403483cd15922b1c3668a15014e118c1f68119158a25940f18055157e084c134854904ea03b458686d882332af40538ac911c62afa053c66b158101a6034817b00d217cc053887710ea0932053c94b01d101f6442813680d301a40958ac9025a13c43668abd05362afc03e8499031e2b1405382c10eb619c4344816707d21cc415a82df0851029e562888502322ab203ecabf0086221403e812b157a0a6c0348ac9025a13c43668ac514ca2c5c43c886510ee21d41f6818f1486046433889730d12039c0b383e90e62029c1e085f506420d34497847a823321d443b8a43025101f655e812b1592238c55f4069910a01a43ea814280d301a42538ac480d32b140958abd05361b34034814907da004450a8ac9025a13c458b8055133e1aa425880a1023201f4110811f0d2d01a60968ac90a1e0c0c0348abe825b054c4428ac7157e010c50a86cd025a2b14532863912ca129c02a8b17020609e4073899f028a06c4354412d910a1f540964153957e2b2409588e314ae2af2096c6cd025905262df8336828717cc420894b06121d6c2f8890a825b0714550412b8cd62b02085c8ad157a252c2ed85c51216184c1b64105910a1272076c965079a24141f385628113022417a80ed01c103f608f80fc81ff221445d891c81fb00f41aa824281f327442c140f784820e32069c419143901fe16f8248800b19ac5608005002e00bc03f8abe800b005c0178005157a00cc2878abf007300cc0c88666800b2afc0198017005e143c06c829b1296176c1968ac5018a005c50a8965006600bc28780d306b21a2c12c84730606201c14e81050bba1cf415d8167000a20f42b78597150229c4408888500722474499892f01fa0c7c111834d0e2a194c10040d984de06442be40d3802e176c4a58a7b158a005c2a28a53113a09f40be8763121503163f6821c80ff00cc063892d0bca2b1402d8949110a01642d3801714ca25942a3807f133623bc4668ad1062e055203fc017142a169c19140678472208a01fc11b1559002e27b800a806700cc43c8017158a25945104033807e00cc00b8ac512ca24b403f85e500ce0d842c740678bca0b14019801700ce2b144b28a150d2a03fc51085730b1e084c36687fd109e2afc43a89f701aa1e543c28727089e053c1f881ed0a5a1f44533874f0ea2144c1ad86350c7618b416e8a2a80ff2af452b405b925a221448e403f80662b1427e8033002e01fc2f2803f158a25944968885078e016c0558365016e295c1df80590d261d9451f8949018a0544069832f01ed034e4a68335142a12fa03fc033002e2b144b285731442213c43a80d30066179400b8067158a)))) (q (q (ReplayFast.packedGroup 6 0x12241aa835106a60134204853909ba13640fb853b044e02840b38a3f0055018e0138ac512de029c3668ac511122944013896f0a7e0d340168591013200cc5b48abf008600fc1388ac1001a24c44f68489137a21e4008840913522abc35d831f10ba0d3c02684790a7212d426c80a300c6288a053c6cd13e1028e56384410fb2035c219409794fe258c2f440759cbe188c570400d925e222405185e5004e01844448ac5001a2b04528887710ea1224204809710de26f443c803312de2b9c497891d00ea2224497813680eb29ec03a40a38bca246203ac3df15820ebc1f68abd158a2b1c36081710d9a233423f83c1020e2da434e8591069a01d204bc92f1112025c2f287710ede267c48c409791122b144b78a511496025c49788890bca0cfc48e807301460f7c013806111122b140068ac114a210244b78a4b02e2197c366854f0206201c11f839100da214c01689fb069a231c34e82a10555028e09b8abc812f29ec5634061957e00fc013803304fe025c26f8093111a2b14528888912de003456085eb02a22da41e68043014600fc0138ac512de29440198889001a2b042f5815116d217941e6827f09be0a4404b8093014e0184057834d1476046c43c89a4815f00cc1e68ac50d76009443c88bb1231028e55e84630bf6028a053c03f004e2b144b780330bd61794168894b00660f340a88ac5004a03fa051c033079a024c030807f059e2ab443c86ba812f00fc01380330126137c04b407f88b21122036c0450d2d012e1ef891c808b006400e8582804f009c0258ac10ed229fc44e80448097009c560804b002e2b144b386028097012c0cd806c808b2af42f980448097012c0138ac10ffa1da42f2854e80db009c18a8ac08097012c013c027158e2b1421e87ba80cf010455f404d86aa0d3c0204027804e2afa01ac3df060605c44a380f8804f028c181803f04fe0634444848b09e20fbc013806d157a00d403380cb096e0ad402685cd158a08341b8815114a200344b7823116d211cc3fc80430346150c07e80af0d9d019e0368abd006a009c2788119031a222424583ef09aa17242738ac509ba0ad403f800d061605c4033892f14c60c3c20f4067801a019c2f28b268147005c56285e50a622d7c43b810e80cf2674343847300860ae4033832080db01b444485f30d9a17f44a5887c807f00fc002406d818e2afa025cac10ed229fc5628abf018e081a022cac1157a03340f540418a7209fc1928060807709fc0c4855d0075005600c801f00420182009c2710ac900365288a7f02f900263e78abf0012005c0198ac50a6e031c2878a1512ca295c06c892d157a201c01c8ac10c061a54543814302e60112004cac5001a2b24528896f0012224443b8875106d0026004800d159225bc2c489fb1a06340439f8745112222cc009892508e1004e0068ac911222a643df8918801b2b140258abf0086002403487cf11e6340c6808885001a07d42bd83c1125a010402483cd0c120a32006c7cf0f3a2afc021826f1a06340439f8745110a0fd400a8013001a24b452b8abd07da020c0a28ac106e6127c0458aa50bfe016443f404b957e010c1378d031a021cfc3a2879d0f9e012c43c886500da0b04496888507ea295c55e818f056a028c0a283cd093e2a942ff8a5f14b210644be40a3957e010c3e788f31226340c680857b0c8e0f34024406d809601b455f879d0f9e028c21f83f50265028e43b806907ea042c099818f014501b65638879157e01a468080a7082a0a340d7806c814f002443b82e1133e167c43a8943125a247405c8ac712ca219443c8abf0086340c680873f0e8a04cc053812110fe0abc1448a9b0426183a05cc79d0f9e0fd424f40a7957e22fc147834d05da2a6a051c4150569012e55688848013002455f87cf11e63404442804b0a1e2b1406c88070146029c0258abf018e2b1c4428abf0322028c562879d0f9e010c4b28175093a0aea053cabd11c62b040638ac70d2a029c55f88e315822b1c34a8069158a09bc3ce87cf122624a441a86c50bca246429285bd036e1564125873b0576028405e811d106202e2053c47300860c0c4b28a15008a0b0c0dc81b3093e0aca051c04b158a143c4428009157e06446818d010e7e1d143ce87cf13ce2b1c05183851579028e52c8a5f11c6034c560404b958a0024459888480132afc0c8806904de23cc489847300860c0c17c8ac500962afc0c8826f158a010c03488f31226028c0618abf08e606440aa8303158a01b40fc813d1a06340439f81f10e8a00841a7857b014e161c16a8ac90a1e134406c88a103c617d407980f1019e03840048141091e21fc319834a81c30f541e481f91402114c4648a871581029e1a7892f157e2b142398303014e20d444281e6814f17d41a6888503cd028e54d896502ea161c0308a871581012e56380c7159225bc528888914fe2b0409f80a30e561dac4ce834d1536018434e83a10532012a051c30311122afc0c8826f158a2944239896f00860be403488f31226038409f8abf158a2944181804308e6340c6808021069e028c053857a81c32a6c03080e1074213942718681026904fe1818889157e06445628a5108e625bc02182f90f3a1f3c49783cd01c20aec54d834f014d03865628833033a1a72053c889154e029a061cabf03f20c0c0618ac503c62672061cabf0322) (q (ReplayFast.packedGroup 6 0x2afc020c2d1069e024c26f841500862abc18e8879060a11dc0eb83cf00820ec2030c885164d010604984df07660edc1c08061008204ec091827a804f2b1455f8e5f004e2b1c4b281ab03c62af43668a15066e38340a38e830c6237e476a8063007e09fc4c78a2f01ce39242c384d909ba3b0c3118127022a019c151805d013a09fc1f681850572156a04ec08101c212442ae810105620f941ed8aa88103359c76a8ac7007e163c66e809880cf188c7248e5f03c637e401f8d2718d211ac0608abd0a2233bc2a5844300ce359c00488e3010633744c2838d0f1a0f842d64067807e349c634846b0182152c22185330e1e2d7c44286231d86392472f8abd0a222c84434836b0f1a2614041802f11c601d457487dd0676111469e892d154a060c58e40278d9a009c496852a804f397c08c8e0d1d06018c278803f0a72349c634846b01822af4288887910ca37e40a386310102359c013808100c614e455e82a30d5e2132013c54b0d5e110c69e8839114a019c59084450572188c5628ec309b2137426f88690676027450583910472009c72485d7040a1f74152878d022a2ba44c280750cee1a840508ee70872101c20680fa814300bc04a84270d4d020629c83ed05722b1455e829b00c613c40ae822b013e21d443b817110f20fc404082df157e053c40089050c8902061b084f1007e05743bf8abd053608ac04f80a110ea21dc0b888bd058a09c405e88790236186433c897304e213c455f804310021cc404085f901c5046e44286950f322a1c3c88a1d07ea15844888a370cc504664378947122e2212087c20b0d650436021827f03120c0c239875880c7018c54c8ac480ff0f34049827f008610540a7822900fd02667418ac10a2234f43118e5f1a4e0bc40608451164221a41b5878d013201d457487dd0676111416b8a5718d1042e497807c821324b41ca4101957e09fc0c4804308e6077a006c4590019022605d808881ff202c0c0403b80762afa07ec12b1589011600d8044809305bc02440f384e20512070c2a50251035e4fd8178800b001409740d3800a067a001c0030e0d0336034828c815b0b9c1a140978e1e0dac04b878d06f2261416480ac810b33bc1be808481971c3c04b8261015a0de2061c075005d01a60348004817300146938c53084a0302057c0170a662b12056c4c100060cf2017c003005d029e00181008147000c08640998006065204bc00304b50256001835e8107000c1bf4063887a2b22030c00309990106001844c80572ba403a402786aa14ec1528297104500962a58c6914ad003615a80830aa9000e0138033157e09fc0068151158a25bc0018499005621e40138ac512de00340a88abf006609fc0018061004e2b144b7800d02a22afc01f803304fe000c24c8025111200b41a68a51087a292c0208a7f1582206402186d30cda06ec0848063092a05c4159892f07920f542074063958a294421e80ad158d018645786cd10a500ae01989f313d61b4c4574025958a294421e8025015a2b1a012cabd158a2224001802d069a00fc0138a5112de10f45258a7f158200cc55f827f001a054424a8485041e007c012892f0792103a012c027157a10f40018497041e2b14444802d069a1264528896f14960104019803f157e09fc006815114fe2b0440c8043004a26b44d8867513c222bc0dd86d305662c5428c4025804e10f40018b23158a0184444802d069a1264528896f1496010453f8ac1004a27842fc85890da221d4589892d0515000e0138033005621bc4448ac514a225bc21e8a4b008200fc53f800d157e07e443c8003069a018c563809514ae2af204ac27f02a22b0440c86cf02e2011435d8ad701fa0f741ed83d508ee17dc5144063958a294421e80ac80072b14528843d015a009c0198abf04fe22245628a5112de10f45258063042e19d44968027006600fc006815114fe2b0440c81f9158a0184528888903ce02544638209053212d415d80030145018e5638027005621bc43c806111122b14528896f087a292c0208033007e2afc13f800d02a229fc560881903f2010c4f088af13b2275c0dd8063125e0f241ea81e7012a15ec597820906e213641e08097157e010c0dd8a3503de0d1408c83df13462af204bc0b30bea0ae402f81cd11c9018e5638027006600fc13f800d02a2206415981a5014a057418884b5086100ae0308889004e2b14528896f001a018c36989ed133200ac0194063804e00cc562896f157e09fc0068151115e1622020c0270b962b12012cac709e2009c0198abf008600fc13f800d02a206ec40c8321056615d425a80e2803f1414142400d804e01844448ac5003e25bc5288097001a00cc2c48025069a00ae49685310bfe22fa00fcabf1112007c43c8aac803f2b04562896f00c627842c8802b007e009c562896f0066006c00f8023008212bc25a86cd07ee214c051402b801a009c562896f14a22da403189e10a7e0d34557802b15820fdc56384f107821b3404c86410b41026655e8391087a0caa031cac500c22944013896f00662da4021800d063e0d3429f802b11122ab4528803310ee21d44ec8489125a179445f86190f8500ae44480630056275c556404d83162afa015c02b00c622244ec8aac8057009c03189e100662b144b78a5116d22afc021803f158200344448b1710f221dc43a860f0642) (ReplayFast.packedGroup 6 0x1b343fe87c1036a01145a588d1119e03a443a88770cf20c342bb81f304aa031c16640458116018c36687fd0f8206d42408ac7018e011446680e910ea21dc186857704aa0b32022c8ef01161a8c30082550d1e2114458899f13dd00662f28336801f018c01f8ac10a22349c69e866500ce00cc318800f000e1b3425684f71dae11447618019163e0234222882907560d0c2f2806900ca01cc1178287017a392200cc0450bca221443c8019006501160038ac7095a295c55e804507be013e2f2805a801f003c52b8abc801f003c56085e500d200cc03383c1009e2afa007c5e50036003a039ce831cbe188c442812712a2045404b400f9582003c019401980e603a400c861480d70f7c4a58045157901a6033803300060ae2033cabf14ae2af4010803280a3397c03b40418c220722012c7dd15d213ec0534007800e295c55e4007807e188c72f806b158a259430b8e0d000e33bc03d80511a7a2b040198d270a2213dc0d68e83004a359c04681e3144211140a38abf19ba21e476188290c6203dc434820500ce01a2012c0071a4e13dc0288d3d158214440d684a516420eac30b834300f6188c72f8ac50a6625943668e0d142a00cc4348a6d157e09fc3188025040a01bc3ee86110f1a26141de8ec3010602540208ed480d72b143668a15168237e2020c17100ea2ba472484df079a09a4020806a80d31f7408a8068811b09042a540078d9a05240288ac1013a00cc0468a21157a29b41fb89e110f20174096854902a22afc13f800700420f042fa804f057203740e581d10cfd02760288ac1006602744b28ac4813b29b451083f710f204b40a88abf000e00cc2a489e102160c841e08021013102364b28ac480f72b1429b407980f201ec0dd407f8d9a1ff4393405180a21ff436680ab0d2a285401982f713c22a1c442807f10ee2214412407f8a2e07f422789eb0b1e05b426b87c9122a0d8c20587270f3208544744051958a2d7c0198051157e061402189650156285417280e705f2213c0754051815628540198ac512ca2d7c1728051157a02fc42785e50ffa113c046821a80d32b142998ec30c46397c74180690c6200cc308878d130a025404180751daa2ba472480cd087e01fa028c5b9142a1a544058727158a03bc4fd8799110a04145018a870b760aec3c7817f0af1011e26f8626807b011c560402b823e04e44e1401d9c9200aa00cc5e5110a0784562803d00322214556401980a20d5400e801b003221e4432886f068a0c842c189e1088e15cc563408d80ca03d41ef805a80cb000c0134021803200842f28063110a295c04e892d004e21d443b891d1582252404f806500be01740718ac70d9a1abc1f88ac5018e032a032c0210032179408e8a57004e0274560892d078e033c010801904fe17940468a57004e2b04032803f016e08445628151039d033e08b86ae819702dc3f086190fa225cc166849e813f008400c85e514ae009c04e8875158221dc45e804301e6273a04ec8851559026655e8a5681272afc0a7880c8103397c3c64077840a188a037cac11a7a174a033cac11a7a002457a85110785018622280a0809b2b1c16f842a808f1ff4186402d8d2a0ed2007c003004e252c1df4007829e2b144b2812d0b2227240ac4003866e001c02686cd0042018404e8865157e2b1458f8063007e349c66e82f101823b0c021800707be188c7248e0d028e397c0938003069e024c1b4851102160c844f085731dae00b467780250886397c4328df910ea21dc01f8067007e349c004800f01ee011a033cd6712c20262026cabd125a0f1a023c3e1105100b656382db069e0084011843b092e05941fd841f016618bc55e81d502f61612007c8651bf221a41b5878d0c0a032c4388e831309001e031800709e23b5456380610c463924706809d10ca051c72f8127110a000c1a78df910ea21dc0498369157e010c5628ec312ca003c36681d90426285408181ab0bea0c8406782cb125e042c1a48e83123a020455e805f022a24fc0c7804d00ce0ad443f82bf0fea164a007c063000e13c4563809d10ca2b144b28003069e024c40d80cf042617d2003c003013a21941a780930042008c00788850006001c59180cf008d001e001809d069e024c0308e0d0692206c003400f869620740678ac70bea1e0410940078d9a017c24c86231c9221940a38e5f024e22141a7887510ee0da40318abf00862b1401682cb01e2038455e8057000e2af402b8865157e010c031827f0d9a37e457c809f056a0b04007814b133e2d8c4b281bd0642013403b83d5079205ac04088a50baa0f42003c0fb10ca017c0708abd00ae1b3424c8df900c624bc1ea83c9000e1b3402f8499110a392403189650ae6040c4fd80e300de059c210857f097e09e4083406f914a1704119822d053618dc0404007958e003c2428495056a001c15f883b01da01ba07dc32113c22d8c58d800f0f0d038e366866081c3126436680431006042c390832102ce17e45b183fb05d5028619d83c31ace002457a4007808608cc11688c9140211e41904003910a018c04e886508de276c4f2834f01262afc4ce8473125a010c1e485f5123a2b141a680cf07be221c245845508b6123c22f8ac7000629743f982f9000e28ec2c882ad14be270420c409d910a24b448c409390f22214556406180c60f3401f80610d9a))) (q (q (ReplayFast.packedGroup 6 0x2b144b28303015e3a0c20f82e315222b0469e803919b6024435a815b054e26141de870f0029007e287801b02c6036200cc00500022b140c18abf00361764103401580263b540578e8300ea3b0c0174007800a00040638abe800b10b46fc8d67007e001c3fe8ac10a222afc52b8c691a4e33bc0098c5319ba08ec69e85b714d2000c21781090d6a056c00584f70b46110c3788b21048e147c0cb81c91d06188c0408985077a0012003c5e50d9a1f040038765016d001e0098cef18a6337411d8abf1ace295c634803f1a4e2b0469e85110b6e29a42168df9000610bc01f8d27001613dc0098c530b46110c3788d671642091c28f819703923a0c76181150c46042404086b5130a056c002c013015e3b0c06f85e5125a221402581090c462b046b38a5718d200042168303002e314c01f8e83000e01d4724802f09be082c0028ed48027004c2f98885129624b448e40138002004c6b38ac5157e238c063888515822b1c5438a15040e09cc5564013807e349c27b8c690a96110c5908abf0042004c0158004802710b401088210c6237e40ff8247000638343ee851f0082184401f8001008609fc2398ec300260f34014854280272b1c56285331daa3a0c7248ae9054e26141de870f003d001644285e500b62ab4357802280072b1401f8d2714ae2af46348abf19ba0b5c0018885000a00646b38013007e349c52b8c6919ba0b5c00280191ace01bc0018885157e2af40008ac503ca06242d282a300e224b402480150002295c00285e50b4a019200acc53002e04241d48a870d2a20ac32a830300ba1cf401280c8802733bc1c6807111e61f3c3ce801304fe24b40248aa50e76161c00a401398a60fcc042400594ae31a466e82d7007e000455e8abf085a11cc6938ac11a7611140028a5718d2337416b803f1a4e34ec55f8ac10ffa359c0198cef071a01843a986cd00590016009833b000a0e3435e804319de003c0c481bf03962084006c30301c9000e52b8c6919ba0b5c2168001157e11cc55e803f1a4e000c677838d001a009c52b8c6919ba000c677838d157e2af401f842d09be0b5c0008d27041600646b3807111e61e740fa83f305a20214629841508c6026a013cd3b01a6004c030827f00860f3420a80291ace009c35e83750566143c2cd808907d500660008a57157a2afc2878018801b349c5608d3d0a220182001ca5718d2337416b803f1a4e00cc0378abf03ca295c6348cdd05ae00fc693803300e2000455e8035006209fc1e68415006e00a41e78885000619744e8800c806b314c55f81e514ae31a466e82d7157a000401f8d2700e200c400283a91a7620ac151810905d2059402b89d1091900ce55f8a57157a00046b380270a1e0a7c2cd403180022afc0c48a57157a179466e8c69158a2b1c5438303092201743668965136a06ac2b780d5115216ac04983a907820084629402d80022b140638ac7150e259450a802c8057031c00040278022359a012c497022602ca011c0350001001e76180df1a7a00fc7418e5f00ea00bc0038ed5077205c407c86b702be1ad200fce831daa030a00dc50f0536036200cc1910ccd004e6938445014201c46a88d5312261f3c125400f957e1cb401d400789ea2b1476185330d420974051400380060c1c55f89b9031211cc13f8043029e19fc513807d072a2af402e802105b212aa001c2cb157e16944dc814f0572008404c4001958a17940318001000e3b0c76b803f19de003c36680190c62383403380330026000c4328df9028e3a0c00f801b004626240148b1f1c92188c04680251296013a012c03f1a4e13dc221803318d2009c69d844510520094050838d19b9007e007802b000e2b1c00f801900ce00c41ef805a8007000c07440318782115c036805f02ad00a626f83868007018c00f8067003200ac366800f000600a40a680b68053136c55f83df000e2b1c035881d029e00cc021801304a62784014807903760294026842b120a0b8c34689608053023c33f83c1103a00a41a2402b8006112c160800f016d000603186cd006600f414385f3000e2b1c00f80030032003c0338abf19ba0584225802b000e2b1c55f81610066017401882b5110a252c00083010be225841b083c08057319c16b802b007e349c66e82f10182110c0198abf000e3b0c76b863106aa0f0458f814f06c2011c6b38e49164202b4039402b8056017c0ab402b957e0d1c18082db08da024c015403d8bca006455e805d000e2b1c00f8003001e018c0338033157e0584018844b056a080c180893b07820d84357402b8086014c01582b8803f126400f86cd00a9007e55f803d0932003c031803f00ce00cc13f8043000e1b343fe8ac7162e21d443b88bd0bca2c74550801f0c3201144f08153079202dc0e7815103f608440dd84d9015218da01ec033157e036c0198af10b5212640078067008600f43668b1710ca21d443b88bd008a278419083c1029e06ec0f6807f0d1e19e2022c6cd162e21d40078877117a2c4c0b48678807b125c0038ac680072afc0018abd14ad000e003803304fe021c496807d001e006415f85e5016e21ec02d8949110a2ab443c876512e61b540a6805901ae02ec563806b00ca0fc4081803d039e000c36688850195000e30c82650aae1e940588547024a23b44788045000601941f280ff0e8d011642f808b00c6) (ReplayFast.packedGroup 4 0x24b4556805b078e1abc35885a501a22b041a98351054604441584003817202bc629800500023a0c59983fd07fe0fbc7618ed50c62000c387811500120a4c55f4003800a00041fe8b3307fe10b431883ef1daa3b0c05c80af18a6000c6fc8e83157e0a4c6b3800b1642147c008886f1c1a001c001842d1bf238343ee800107fa2ccc00283ff052600fc2f2805d0c6211542308e83003a137c4e98885125a2ab41e386af01a2043c56040078fba00bc3088006801300fc693865b000610b46fc8d67001612845908008800f001c4c240118bca14ac496400b807e349c22185ee8013091c28f8050800f397c0984005957e042400380050026005c50a800108e609bc00d819115821a540e1807e800f001400086cd0026005c5628965000e06ac00483c10586002c0fc8a870169002e07e801f157d00260098ac5002e259400381ab07e60014000850f0012002c41e8b771086006415d80150026031400080050586117c00c8017158a259450a8695157e0004241848f0a1e10b456289d304b200441368187057100565608039157d002e00080050a1e004c562801712ca2a445608039157d0026001842d1bf238343ee803f1a4e33bc00584f70026314c2d184430de218c437b8a5718d20df4002800907c2145428f861103923b54000850f002e)) (q (ReplayFast.packedGroup 1 0x2af452b400180062afc0008005085a00842488473001e0434006892f0729000e002800100062afc2f2830309220174199850f0a061424442810914ae) (ReplayFast.packedGroup 0 0x630002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008a000000800900020000000000000100440a0000024000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008a000000800900020000000000000100440a0000024000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008a000000800900020000000000000100440a0000024000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 77, 79, 86, 90, 100, 157, 172, 175, 187, 213, 215, 219, 235, 250] 0x400080008a000000800900020000000000000100440a0000024000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
