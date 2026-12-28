import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x165ec4298)) (leaf 0x1822c456891)) (.fork (leaf 0xb615c2a853) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17e2844f88f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61dc3a873) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2b45582b) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1538f6)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xee17c2b817) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x19a32c6284d)) (.fork (leaf 0xda1ac3284d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x18e31461883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc32855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x87)) (.fork (leaf 0x1de2c45782f) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1706d929e)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba15429845) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043f879) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e3346588b)) (.fork (leaf 0xf61b43584b) (leaf 0xced96242))) (.fork (.fork (leaf 0x10a13f) (leaf 0x10e1ed)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822fc5789f)) (.fork (leaf 0xc21742681d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239462865)) (.fork (leaf 0x1a626c49883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233464851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x15787e)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642b849) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15e2444788b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ca31461845)) (.fork (leaf 0xd219431845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14e8ec)) (leaf 0x1762d4598a3)) (.fork (leaf 0xb615c29843) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be3746d85b)) (.fork (leaf 0x102a03) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232462889)) (.fork (leaf 0xf21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17e27c4d81f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e639c718a3)) (.fork (leaf 0x12e25449883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c64851)) (.fork (leaf 0xf61dc39863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19626c45883) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da374668c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3d479873)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c634c61883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d432835) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x176ee65ca)) (leaf 0x1ea2d459835)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14624c41803) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4c821) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc217c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b9)) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21642a849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023846e8d1)) (.fork (leaf 0x15e27c4780f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3446784f)) (.fork (leaf 0x10c16f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x19e324638c3)) (.fork (leaf 0xd219422825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda1341680d)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 56 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x168eca29a)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1a615c2a853) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646a859)) (.fork (leaf 0xf61cc3585b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d639c718c3)) (.fork (leaf 0x16228448889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66891)) (.fork (leaf 0xf61d439853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1548f8)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1ac2682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a631c61883)) (.fork (leaf 0x10aa13) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21d432855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x5b036)) (.fork (leaf 0x1de2fc578ab) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1736df2a0)) (leaf 0x1e62ec59893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043c841) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2644a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x1da2c45682d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x18ff1862e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1181df)) (.fork (leaf 0x15e27c4788b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12689c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca19431825) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021e43a869) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x15222414809)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14f86e)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xe615c29813) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1742d81d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ca38c62865)) (.fork (leaf 0x13625c49883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e234467851)) (.fork (leaf 0x1e61dc39833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x15687c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2344580d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619431843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1528f4)) (leaf 0x1722d452835)) (.fork (leaf 0xee1642b817) (leaf 0x20230440841))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15224444809) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b435865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac678af)) (.fork (leaf 0x16629c51883) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xbe16c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439835) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023f470881)) (.fork (leaf 0x1622bc558a7) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x63e)) (leaf 0x1722d44c839)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce394718c3)) (.fork (leaf 0x11318f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c437831) (leaf 0x12781e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x420740c815)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(finish h)⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14d86a)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xe615c2a853) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235464859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x16224446889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x10e1f5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e6f52a6)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xee15c23817) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x13623445883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x124818))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x114a27)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x4f01e)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1508f0)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1aa1642a845) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043c871) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x122814))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1161ed)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xba1542681d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x102139) (leaf 0x1ea3b472865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e234466891)) (.fork (leaf 0x1e61cc29833) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x18bf102ae)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21842c857) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1141df)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca334648c5)) (.fork (leaf 0xda19431825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de3b47586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43b869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12222408809)) (.fork (leaf 0x1822c4578ad) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16c6d129c)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xb615c29813) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13e25c4781f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16625449883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c234467851)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1857032aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2444688b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3346284d)) (.fork (leaf 0xda1942682d) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a324628c3)) (.fork (leaf 0xd619431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1776e75cc)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xbe1642b853) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x123816))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14e29451883) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023fc7e881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2bd)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xf21642a849) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d639c728e3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea19422825) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822c457831) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1696cb594)) (leaf 0x16e2d459893)) (.fork (leaf 0xe615429843) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a232462889)) (.fork (leaf 0xe21a432829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d639c71863)) (.fork (leaf 0x1a22c448889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc29833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x181efc2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b43282d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e851) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x114197) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfa1d432855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x6704e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1518f2)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14622c41803) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844f899) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfa1742681d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c718c7)) (.fork (leaf 0x16a25449815) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2b5)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023846f8d9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be344678c7)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622a452889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xda1a432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021e434859) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16f6d729e)) (leaf 0x1762dc598a3)) (.fork (leaf 0xe616c29843) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1ac3182b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x10113f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21742a84d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3a472865)) (.fork (leaf 0x1a625c49883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1887092ac)) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215c2a819) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3584f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19a31461845)) (.fork (leaf 0xe61ac31843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17aeee2a4)) (leaf 0x17a2d452835)) (.fork (leaf 0x1ae1642b817) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21b43582d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc738af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023045c8b1)) (.fork (leaf 0xbe15c2781f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x85)) (.fork (leaf 0x17e2c45782f) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61742d81b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14224447889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c434831) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14227c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4568a9) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x165ec4586)) (leaf 0x1622b448831)) (.fork (leaf 0xae15429843) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce33c63847)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4781f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b617c2d81b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718c3)) (.fork (leaf 0x14224446889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a233c668c9)) (.fork (leaf 0xee1d439863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1762b4558a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17def42a6)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x11e23445883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19631461883)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e635c69893)) (.fork (leaf 0xea1cc32835) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x4e01c)) (.fork (leaf 0x17e2bc558a7) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x150870)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba1642a845) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1121ed)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1742a84d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1a62cc49883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234466891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1578fe)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21642b819) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x15e27c4888f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1aa334648c5)) (.fork (leaf 0xda19431845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b235c4b857)) (.fork (leaf 0x106a0b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16bed029c)) (leaf 0x1762d459893)) (.fork (leaf 0xe616c2b853) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba36c6989b)) (.fork (leaf 0x104a07) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b234464889)) (.fork (leaf 0xf21a432829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13625449883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234467891)) (.fork (leaf 0xf61dc39853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b43282d) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1111a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39857) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1776e72a2)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c48821) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xc217c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2644b893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2bb)) (leaf 0x1822e45a839)) (.fork (leaf 0xc21642a819) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021c43786d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d22c454889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ce324638c3)) (.fork (leaf 0xea1b432845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c457891) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1696cb29a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xe616c2a853) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b23544c859)) (.fork (leaf 0xf61cc3583b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d232463889)) (.fork (leaf 0xe21a432849) (leaf 0x120890))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17e27c4d897) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a228448889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b43284d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c631c61883)) (.fork (leaf 0x1021842f821) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10d197) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21d432835) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x6604c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x173ee02a0)) (leaf 0x1722d459895)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x12622c41803) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23bc758af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1da2b44682d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2b3)) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642b819) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846f8dd)) (.fork (leaf 0x19e27c4788b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22a453889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa33462845)) (.fork (leaf 0xda1a432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x17627c4d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021e43a839) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x19222424809)) (.fork (leaf 0x1622bc56831) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14f8ee)) (leaf 0x1e62d459893)) (.fork (leaf 0x1a61cc2b853) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16625c49883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c48851)) (.fork (leaf 0xf61cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1568fc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b855) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3344684d)) (.fork (leaf 0x1da1b42682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619431823) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a6ed2a4)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xba15426845))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19224444809) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21b43584d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x118a2f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61742d84b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c436869) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e2844f89b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c457831) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 57 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1686c929a)) (leaf 0x10e1b1)) (.fork (leaf 0xae15429813) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a224446889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61d439863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x154878)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1151dd)) (.fork (leaf 0x15623445883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b43582d) (leaf 0x124898))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19631c61883)) (.fork (leaf 0x1be17c2781f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e27c4b817) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc2a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x5602c)) (.fork (leaf 0x15e2ac5382f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 52 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x172ede2a0)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043c861) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61bc35863) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x104139) (leaf 0x1da39462865)) (.fork (leaf 0x16a2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2c45688d) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x18c7112ae)) (leaf 0x1822e45b839)) (.fork (leaf 0xf21642b849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x116a2b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca354648c5)) (.fork (leaf 0xca18c22825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17627c4d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e43b839) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc56891) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16ced229c)) (leaf 0x1762d459833)) (.fork (leaf 0xe615c29843) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2681d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da39471865)) (.fork (leaf 0x1a625449883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e2ac4582b) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b855) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3746688d)) (.fork (leaf 0x1da1b43284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc2b837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x152874)) (leaf 0x17a2e45a835)) (.fork (leaf 0xb215c29817) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13224444809) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x123896))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16629451883) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2bf)) (leaf 0x1722d454839)) (.fork (leaf 0xf21642a819) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e639c728e3)) (.fork (leaf 0x10d18f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437851) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca1d432845) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c457891) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14e86c)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xe615429813) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61ac2d83b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e26c4781f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21742d81d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e639c718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439853) (leaf 0x128820))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15587a)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c237c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b42682d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842c821) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x117197) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba35462895)) (.fork (leaf 0xea1942a835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x6a054)) (.fork (leaf 0x15e29c4782f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x176ee62a2)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x18622c41803) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844f899) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xc217c2d857) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2b7)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642b819) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023846f8d1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be3446788f)) (.fork (leaf 0x10616f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722a452889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1151c5)) (.fork (leaf 0xea1a432825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e434839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16fed829e)) (leaf 0x1762dc59893)) (.fork (leaf 0xe616c29813) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b634c6585b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61b435863) (leaf 0xce595242))) (.fork (.fork (leaf 0x10613f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822fc5b8af)) (.fork (leaf 0xc21742a81d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x112a23)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b21642b855) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x153876)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1ae15c29817) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19226444809) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b435865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de39c678af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7)) (.fork (leaf 0x1622bc4782f) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2844f897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea1541a815)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b6c55f444393ee0c4221fcae50fb110ee1c282f888731d84548873c886b1f7c63a87d8884b04c4099830288472f242ee80a504e110865c08b710b5d107e20885b2883b17742d344158b4e104620c841705f10abe5e789d3055e275a206cbc3094a0214084440b881e103417c440187ba0f8c18143fba0d241e21b2c3651d910fde1b28ec687e70d9476243ef86ca3b0a1f6c3651d81047e08f8ddc87d7047c6ed43e9823e37621f3c11f1bad0f3e08f8dd4866f0cdc6e743cd866e37321e5c3371b950f2619b8dc8878b0cdc6e34339867236c21e1c3391b5d0eee19c8dac874b0ce46d543a3867236a21d0c3691a9d0e761b48d4c87370da46a5439786d235221cac34b1a590d6e1ad8d1c87230d6c68d435d86ba343a1b6c35d1a190d0667f836d068233c21c7c36d19d90e2e5de875087132f0433a417d977e05f2030cbbf00c10e1e5e280a7070712f409143778dde221a1bac75b0fb90dce003889510e622fa1b8c31d0d5626d4352436f824e2f121b5cedb1dba0d8e1b18bcc86cb3af40008ebe86b32f145e6805107b2011c093435597920c4c3b2884c86872f14091802702510cee5498a9505f900be5e583a9005e0ec2055c6c701562f2219ccda50642369a19bcdc30ece371219acdb3183236d20d4cddf1bc206360d48781178d047e6e883291ba5045e6bc81171af5002e0058d8b1af235ec0c6800b06ce0da46c5811f1a7e353c6b0800b1b1a35a46b9418d9aa6303c6aa411f9af635e469a8c051a6d002e1b7811f06d235441b38d4306ca34cc1ad8d23031a0cdc19c833b06860cd4005907720ea32ca005c00b19810cd619a8cce86870d5466c433b8686339a19cc33b19ed0cde19b8d06831b0d6468a411f86d20d9c1a5835b06ba35946b38d531aaa353c69f8d411a6a34dc6978d1d1a1e047c1a0833919de33c46758cdf031a337208fccff19f233ec08f836a86df35a46bb436d86da336c18c8cdc86db0ce466f436b8e122f121b4cd45064e351a1b3c34b06ca34c21a5c36706d20d2c1a083391a02340c67d8cef19e233ac66f818b19b90da61ae8d1086cf0d6c68f436586ca0d741ac8d1286cb0d6c690435d9a12000c685435b9a2e0c7468c4359866e0d2c682433786760cdc67a433b86860cec672434386aa0d0c66b435586aa0d6483a907319610d660058cbe86ab0cd4666434b866e0d04679433786760cdc671433b86860cec66a434386860d2c8399071195d0d2e0058cbc86870cd46654341866e0ce4670433786760cdc669433b86760d04838906f19590d060058cba86770cd46644339866e334419c833b20da41ac654433b801632da19cc33519890cde19b833920de41b46554339801632e219bccc7066b2efc661400b977632d2004c00918be002a199c00918ba002a197c00918b6002a196c00918b2002a195c00918a6002a003c0091872002a002c00517d6001a194c00517d2001a193c00517ce001a001c00517ca001a000c00117c6000a190c00117c2000a18ec00117be000a18cc00117ba000a188cbc1177a2f5a181cbbf17762f5217ecbbd17822f4a17ccbbb177e2f42179c00b17720022176c00b176a0022174cbab00150b7e5a6800a859329b400542c5922e001a15bc915000d0ad648980068563244400342af921e001a156c90d000d0a9e4858006854b242400342a3920e001a148c905000d0a3e4678002851b231c00142698eea001a12bc773000d09563b8800684a71dbc00342518eda001a127c76b000d092e3b4800684931cec001423f8e72000a110c7370005084639a8002841f1b8c003420d8dc2001a105c6df000d07fe36e800683db1b6c00341eb8db2001a0f2c6d7000d077e36a800683b71b4c00341d98da2001a0e4c6a30005070634f8002837f1a6c00141bd8d2a000a0dac6910005067e3448006832b19fc00341938cfa001a0c8c6510005063e3268002831b1914001418b8c86000a0c4c0070c8200120c3c0070c7e00120c2c0070c7600120c1c0030c6a00020acc0030c6600020abc0030c6200020aac0030c5e00020a9c0030c5a00020a8c0030c5600020a7c0090c4e002a0a6c0090c4a002a0a5c0090c46002a0a1c0090c42002a090c61b0011046e30c80088233185c00441138be20022082c5ef001104062f6800881f317ac00440f58bd20022079c57d001103be2bc800881d315dc00440e58aea0022071c57300110386266800881bf0ddc00240db86ea001206bc3730009034e1b88004819f0dbc00240bf86da001205ec369000902ee1b2800481730cbc00440b7865a002205ac329001102ce19380088163065400240af83260012056c1910009025e0c78004812b0634002408d83160012043c189000901f60c3800480f7061400240778306001203ac155000101ce0a8800080e3053c000406f817e0012036c0bb000901ae05c800480d302dc0024067816a0012032c0b3000901660588004809f02b4002404b80f60002024c0770009011e03a8004808701cc002402f80e20012016c06f000900ae0368004805301ac002402780ce0012012c0650009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x19fe0048bb2824b04945e2412382462f1233ec727178919ee18e86a48c3f1cac5e243bb8e422f121cdc0090c3d01160228bca86bb0eec1cd8d991b3636446c78d69178604e45e28d791afe35b41ae86659aa61bc46aa439b873635e43328bc31ad235b41ae8d53019635521ccc223060e0b720e6c1cd178d0e4e1c9839905f119d670987eb1c2919ce26b82f8825304a45e243758fc60dd2337c43504961f9c188466d93fe281c5ed466b808e0c0a315c62b19f90e6e1cd8d828b8b171481e46678b8a40ea332c39b1b09186e30d8d288c2f185c69c4661964e2bf232fcbcb007e01241d5465d86fa2f3232dcbc9014e0c54138465984ba306c1304657a0322cd480d465582da02c412f46539e620f9479946519cce2184734464f9f0227e47c1464d9cce219c734464b97960ea405f83aa8c931fe410f8311000a0c0a323cea306163a82322ce751cee399c7348e5b186a394a321ca0117b519064258bc88b0310442c08448875b0eb45e5463f94762f2c1bf83a88ad315a45e6463d979618ee1d88bef075918e61a98bce8c6f2dc45b98bcf06a613fa31ac461145518ce4fa89f117b518c65e1811117de0432317c3530b8213fa0cec567033a14da189c7850f160bf2185c30b06262f2445b8bc48c5b0b9c1694457848e091417c43d78d8a1c821cec7650fa90e565e3817105e207321b4c67106cf0f5c5e6434b8f361e7417e433989a6150427f43378632194a19ac7950f1e0bf2096c9b513620bf208fcbc506de300c096411788b6115c5ec41159452326c512400b866a18b408f833706b6370419c839d072a002c1a5836706d236846c78da31aa635a408a8d531b1e34940738bc2822b34b46a081171aaa354c6c88d8f1a6a34dc08a86f91789045e6a78d3d1a9a358c6b981171b0d0e561ca8d5d1ad235c21cecd69073a35cc6c4800b1b4518b60d48dea866b37fc6fe862d1bda0cd46f7462d86b636f41e683eb078706a46f4435b878618b41cd8d8906b60e746ba462d9b3e0e6c6c18d791af636746c88c131b1d0e6e1ad8d691ae10d761a08d5886b70d041ca8d5e86830e6c316862f06b60d7431583408c5f186c695462d8c2e34ea315c62b178a33ec3388cf88c5733e402f8cfa8c533abc0038eb08c4f3ba40028eea8c4b3bdc49d8ef88c473ec425f8fb28c43403c2ab90108b8b40e42e290368c3b4164199905a874341840049062873b0e546b183a10c2e0d9c69f4395873a187430d83948c3b185c69e461b9a4a2f0c0488d2684e309c45e4461997921d9445188528543399c1508e688c2f34d40548d3689372f243b288a30935184e19383028c230d841c9833c8c1f1d6c3ed450f9fea143c7fb46098ece02a4423827087fb0ff45e54607890a0bf21ffcbcf07ea32744ec43f593a22f3a125c7d504961f62145c3ff07ea0c0a143cbc904ee09c404f830305160a1c5ec4605979216dc04f83028c033e047c1845f14122f3a2fec21f039509e613c8bc88bf72bdc63e8afe8bef2f1437788a90e4102f622480bd089d17d65e381a70a92073a2f9ca7f15020bf2113c225044e0be22f8cbcb076200bc28384ff01b6025c18145458a7615145ec45ef84fe05a413045ed844e01fa2f5c0cd01a20be22f4c4df09ba0be22f3cbcd07b612fa089c005022604141bc45e5979e275c64489d883b72f1439281db0e41176e20083aa8b9b0b4c16e8c37110d17264e98bce8b7b170426985b28b6f09c413a807d0b370a041814599962e0d4c1d44595811e04222c9cff515a63fda2c7c443089616365028a0b0621162e5468af48b131fcc5ed425b84b62fec12f45578aae2f2a2c3c19908fd16163d481d11842072a2c1c58d0b120b42272c40509c9017e02f8bcc899317742644499938e1262019c033178515fe81f85e1208115f6434886317b515ee3ee8c630fb515e65458a8905f90f561ea8bcc8aa7296c2a945779c3238ba2bace67050a39a2095c12b178908461088bc88ae7276c5e74565979222bc35f88250981157e28a8bd88ab71d1c39e455391722eca2a7d023065a40922a3cc2f05a5127e0f2849e88bf3e0422f8f828a7b3fd47fb8ae115c60c4229ac12d1789049e20285ac81572f146008126815302a40558bc48a673d547b445319f7a0cac7df4521a0861482292c8551791148e26985a8898f131c8264521898e412a217c42f179d147e5668acb17b512fe25f8bcc89171de43b0848a8a172e345c38bda89e71c9c631872889df2e344568bb289d71e2457e44c189822f22272c5c10b55138e2e382290b59133e2e385ac896f2e6c25b442f885a30fc21744cd8fca1f72265c7e50fd22f6a264c2290b65131e823832f209113163b28abc898720a441382fc89832e4425bc765109512be412882305f908863c48afc84230884108885489571dfc58042538416094c18844a98faa31e43eb449f858a0c4224dcbc910422e444254499938a0bf21ecc3d91799125619785f289270c3416d448f87020dec17c409381261ac45e7443b871a10ea245c32110321d1439e44898ffa2004221448785ca08c416b44858ec21f52241c3210e8a1e1439e448184460b6a23fc2db18660b5223ec45d08b20c0a23cc779087111de5e1808f05ca043223aca8f15220bf2239c60b048a06e416844719492294c5ed444393e6110a230ca3914662f6a223cb8911f2) (ReplayFast.packedGroup 6 0x9043c2c17909a11e065e3855502de072c60f81cc8403080410283028eef2f2c1a9855507511dd605285538106154a0aecbc705e2058c0e64047978e192c1d581cd008e05741814773806e06dc34447718dce19ea3b7ca83150a0bf2253c93914490a3e5e58a3b094e2f3a146c28d051e2af21abc35717951db67c68f8f08be3dd47ab8f608ed72f0c0888bfd02151da67eb8fea8ea73f5c7f343f39f9a3ea41f946eb9f0a3e5a371c36b1eed1b867ae8f768dbf3d747b846dd9e6e3d3236dcf0b1e4118a67858f268c4b18a431246d99cda3a0236bce6d1d0d1b563158e568da7390472b46d19c8239721e7c3cf1c5d06a60d48e0a8c8f37cc7054627835238121f6cdf31c090f2e1cb86e31f0d0e5e1b586e11ee50dae1b586df1ebd0dae1b586dd1e9d0dae1b586471e710dae1b586271e450dae1b5839707960fb4769436b86d63c321cbc6d1072e1b6c74c46d18cf21b6474146798c921b5c73746498c561b5472c462b8c561b4c721462b879e1b4471843cf878a0f3c70d43c583520f1470341a9874606a46fa4031801e003418c8057091e00c2310c4bf14c501fe18e80cd010a08ec03f461d8fe2085c32445e3968a19e21c7cb9f0ea50c965d48b2086470c941914181864a0602031c32500c505fe2f1817e86830d046bf838f0c42365a1d1c341074618746c045c58c5617122a7c54f0dd51d5e31586ea8ea33fcc801474d9fe2400a3a5cff320011d0e7f890008e7b3f4c7f1473b9fa63f8239ccfa10c2d1cde7bf8f928e6b3df47c9472f9efe3e42396cf7d1f211cae7aa8f6a8e533cb47a147279e5e3d0a392cf2f1e891c8e1f78f1686cb3a341b247219d1e0d9238dce651cf11c367318e788e13399473d47059c723932380ce3b1c9d002e0058e268dff002c71243418dfe0d046ad46ff9aae35ba1d0d05107410fae82783a0879b414482a43c3a09e41521adc35b1c1d0e461ad8e0c80170d6c0058e1086bb0e446fb435b8dfe0f0c1f583cd06ba0d6c6df46ff872237ea37cc3911bf10e8682983a0898f411426345c5a06a1712375d0330b89199e81886668dcb40bc333454fa01a153a315d00b0a9d188e804862a8c37401c30d46179f5e185a1fbcfad07ed14c67d585310c463eda298c5311f851b8e7b786e19eb61b7e7a586dd9e6a191e78f862786d63c221f7ced907dd0fa676b83e887cf3b541f346259da20f2a1b5c3ed0c4a189c767836b1dbd189e3138eec8c4b189477d43659d3e0d921e4ce9d07910e9674d83a48c533a5c1cb43ed8db60fb43148e950c8e3a92314c6291d651b6e73f86d99cd61b5e72a86d59c7e1b4e71686d19c2e0f3e70183c5835237c21d1cd95071d06a631081a9079e0f146db8d93074506a60d48de28c4335f430ecd571ad50db6675836c87f733a41b643a187f60e8430e905e87430e8483343fb87f6188430e905c8c430e84832454f8a9e408431090168a9f153c815462b8c56407c31090148c57153c814461b8c36407431090128c37153c81346178c2e188c7dd46178a623f1a1fbc3f70c463ee21fbc5311f890fce1f986231f690fce2988fc087df0fbc1f9836b1dcd0fce3138ef487df189478143e987d20fbc1b58ee487df189c77943e98c4a3c021f3c3e707d20dac77143e98c4e3bc21f3c6251dfd0f2e1e583e706d63b821f3c6271ddd0f2e3128efc86cb0d941e586471d590f2e3148eba87930fdc1e486471d550f263148eb8874b0fcc1d286471d510e963148eb6872f0fbc1cb86471d4d0e5e3148eb487230e441f4835d1b760f2a1c8c1a91bcd0e3e1c783e707920e946dc438f835237921b6c3970c2e186c1c8836d071e18aa367c04517851b36542874910320cc2365cfa71f4a1b2c7d284a71f4d1b2e51d8bce8b1327d44f88589088516de2db8bc8882b177420a415b864206bc0bc815a8d930b8c0b7825e8c873e047c186010c851aa60d3862c8d4b0c7435486a48c1f1f8c30746c7863a020c03f463996de2dcc5b886390a0d1846000861081430c7406180a100fd18de5b786368bfb2f1c01f85fc8ab70c842ad45ed863a029403f4553863a17b2277c31d010a101c03f40098012154a20ec00909dd0d56183835486370c2c18d441b88361072240c2e5090110e6190843888f30c8423c46b18fe2085c6c88d8f0e6219240a08bc28d5b1bcc40983708d47289c6378a2e83a30b4c61182d6839f2f1c0e78c1503a11a862d78c510b5516c62d88c330b5502ae055812a89172a4424540c1864e030234fc85317911a764278bc88d3721445e44699909a2f22214c429179d1a5e00088d2865b0cb45a7432f865e2e9a30ac00512310cce1998614821b04345e14695864e1b92349c9d9179d1a464ea8bce82fb1d9c0be417b8ece2efc0bd433d80020cf2347c9d7179d1a36001868e89a30c840ad4427884e2f3a215c42b179d10b62168bce886310c45e7432b86561342345c31d00fd041e0838bc2822304445e1410982122f0a085c10b1785043e0878bc287530ea45e54689863200c21d3c3a717950de6002837883ab07545e34687839e2f1a03cc00300f1072e0e58bc68d0b07445e341d383a62f1a198c3210e7909ce1398bc884eb09d45e44007800e0cc213bc27717910f4e1e98bcc87630ec45e543af875e2f2a1d5c3ab17951a0e3d88bc68d030ccc5d743db87b62f321e8c3d11799))) (q (ReplayFast.packedGroup 6 0x28ac2f34949902a2dc45b1494790422e445b14945800611a41814943808207322edcbcb06fe176a4a0c15f127f09fc12d449b8152029c24d493d82ce0962492c003062118ee06780d70c751bde5e583530be1043e37b8925021d09de5e48277180209ca49ac2f104b124ce5e584a50f9d24c60b384fe821f2f0c01e84a5021d24be17b8258925b00f4181492b89322d8a494c30b0d3d249e53b8b8f16c52496377883b17851a160b886848de3248c1a180bd0605032e06586f11789248e5e28131013a04a2490c10900ce042a43ac8a110e9087e7098e15042e087c181491f897a029c224491d839a0234343409584b2025412e4913826a04dc5ec48d181be0c0a439c8a90f91148e2e0852290032f1c0b786578072189e0d281cc884f0d0448988ad1af10e8e5e7808f084e173c626842886530ca4188436d8cae21ca1aec8cf17861994700835d1c120db46b48e1d1c3e384c70a83ed0d620e8a1e7c8cf1c022f0c1b68d690c4e15dc46183ce8e73195c40045c58cae1712365c6cb0e710fce46886cb07e5186e32b861a8a631b2c29846f9919e1be2312c8330c490f9e41983e68cf3233c46686791d0d0fa641983e88e4720cc3914391919e0e4248dc8cf06b906a646688cf03510d6e467835a86d7233441988cf06d63dc236ac8cf119a1b52324c8cf119a19221cbc8cd1066233c1cb4919919a233c3134917919a233c33c8e80922b233c46683ce878b233c46683c49227233c46683a28683233c46683408c57233c466862b1cb91c1600587048e03002c38046e3919e20cc46686e28eaf195c3ab454f8cae153a311c6570c451cf6468873c8e77234439d43f78d960fda30bc6cb1f46185a488c8d11f9d243e4688fd0921b0c1c240490b8dd2271c512402d839a00b40e94909835a06c417c4907837206ec17c49058aea39d243ccb0316122f6a43bc87910ee0c42146cbc5097a04a41b780a300ae0be20c7c81d103e228c3b2828d05fa1eec0c7839c92072f1c17381a7039924064548793110d04360878bed02191e065e3804105e21e0247ec037021123ee5e580370f6d23de733829f1cd1118e231846b17b123d65e583e3007a0eba478cb3315f9109e5e7808f0b9e109a0e8c2e503a123be5e48b910eca1a7a130c1710e9e0982476c1b3060a0b62475c307018e0b5a474c8cd119e0f1433a857691cb0eac471c3df07c22f62470c08f0122172246ecbc302162fec08748db81120a0413048d982de23622cacbc3008212942ca48698b9e21a246cc0410aaa075a46bcf1d179a3cfc7a086531e4a3c1478748d58b8608c412d48c98d3231fc32046ff81aa0b9430681d08017233c37f88d51c02234c464800a91ab0e4400548d3841237b2468cfc9151a3f2a467cdb302e236d2466c36d17851b2e3658bca9197415c1d048c986ba0d6a463c6e90d7e19ea462c0c7034a2272461c6751bdd23065e380350a8605bc0e648bf8eb21fc43ee48bd834a1d02217c04d00661a221a8c42f06a20c0a45dcb91150e2d8a45bc2fd066a0cda45ac4bf14aa114a19bc6ed0cd20cda459c8f30d2d22b66c881391b1d22464488ac4914f1ba437682fc89070bf42bc87630905227602b8740912b29f45b14741806a1a2215ac67d03260eea156c2b5055a1a4204cc2fd066a1d543a0408181320202448c2a7157916d62da85b2910b02bc1814883810a028229cc53917b120a6182882890fb1f8c18848758fca1f62439cfef0ea220047ff8fe51fd121b646b869690d3023c42148679cce21ac73443fb9eea3e221a0cd6906810db61fd804506d9219679d88639e1e3c923ffce130ffe3852015c10d00560422217cbcf0116117421742099c26082470a48619f0211bc7c1474186761d0212bc75b158a095c3ee48559fb23fa2429c86f0621214604482950cb106561ce87650329213e70987f91c29213671e8e4490972f243ac87dd04aa1492424cbc90eb21a7c12a87dc908f077c188484382de0962420c5c30b6520ee0998bc483b30764292458d9cce21bc734423b9f0216347c141d983ca076434741ff82de141209fc57303fe1722003c13f000d08e611c823b05f108be116822f05f120d670987f11c2920ce76583571d991cfe39f833090631d94599839d032b06543ee475d9792216c3ae4093812604220a0cd911b1e05040a28302905f0cc417e474185fa1d04198482d9eca1a2e7bc8f8c81030204345482983660b4240bc0e517b1201e5838b1117b52016599839c90031d5c31184c70dca0f0c29083ea8ffb2174188477d8ef21df417e47f39c8a396a3efc2d118420b5a134cbc90eb2216c34f424f84d2093c34f47d78efe1e643168bc685c30b8417d82d68fa72f243b286c5173619023e8c34705f11ebe3d78bc88f9f2f2c2a4804107511f361398c1d04e91d763ae869e8f9322343e3c77b110d1f065e38687182e07521a8cbcf06a2116421847bd8292051c5ec47bb8f221e3417e41a383460be2285c4350fd21f9428547b982c6065c26847b7875630f41d747b597920a0404f82728f67077c105867c8ab71e0c2ad47b1911a1e2444347af8d7221742928c770d351eb65678ad106211eae35986a484f32f2413b8c0704f11e7e3c48b0d160119ce26a86728b2b2f0c17885948f3b0d1419e479797860bc404181088f172f2c01c87768f0f0d1c17c816509b6) (q (ReplayFast.packedGroup 6 0x2f0c099803a85173cc41458f3294f30e947388e848b4b16942cf82d294e7059427f406b885201ac21843a585ee0e92312c2f70c490f2617b83c88e430bdc390436585ee0d92538cb9113c917265e78b710b910ca619483028ea31e4c45487d882732f14063813902511ce62528bce86db3f942988fed06da1d447ec87391faa164c7fe498584620b944e948298c1620a24aac4110b55002659e80088ed72f14053898480772f0c01d876a916b12fc45a806512fd240e4de895480cb114c032844891af3cac46b46858e8a1a12465cbc70082240a3a4ca810e911db611b841901461b1a39bcf611ef61cdc1fe87430eae131c46585210dca188c7fe8fed12b226fc7c6876d14df193c7b6484d9cea1914328884c94db2f1402e811e92530b542a389288b9f173c12c4a6b8aae2a5c54684fe94d30a3c24b84a5144e26cc5e748ed8eb61fb43ee482991da302c414484b9792212c63688489007384c4018e1494cf15d47384a63915e2f12530c5bf0665297e55e8ca1157d2976457876510ad13567fa8ff715c6135252ccb6d124d295e06388eb05ae2f241858a518eca1f72449c88b11262f6a3f2c28f0f9d11c63f287e908e1293e002831094972054439406780ce18c2524cbc9060e09d403e8270948f03fc08183a8948b031c5e2433986721504521c0970a0d290633489da8edf0c1c138474782a6055c3bc87470ebe1dba4cac09b132928fe141827d17b128f604d8534943724e450d437190360dc235bc6b70d4928de5e683db17ea0d9a51ac81910360bf2518c30b1146121a516cbc305ca288e5e181310c612886256895a8ec71d8c1984a1f901e22ea50dc6ed13b12866599851b15f928561408089134509e613c827f0c09243e0d2803085ef3a4c17b8e9086b7243c1ad8a131c110d6e1ad8e209427384c70a8c291c0110267a48f47081226dc5e744d59fea13547fb476f8ede20ba398c7310e660c42124c1c104920bf22b4c569158928465e182e51241030653e84c316c501b6033806d009e0302506caff18f62bd2248cbcb09220d4c0174a0788ae25bc26849ff9bde191c5e38e1d1c3e082470083ec8a8f151c16a468f979e28ec34749fd9722203c5b788948ebb2f245c8880f0eba1ff434f49fb866a1f524fcc9991f123e2c3278f6d0dbd279e17285eb05a519c612f8069015a100202fc67100be2f124f2c76516662af24f1c08f04b1277620489b3179d276e457839c93b326f452a8a2493af399c14d8e6893ab24dc49c84ae93a70b4c60682d88e37170c2d747098e361c247338e691cbe394c61a8e5091cb25bc2e085b08e7b0b9411882dc8ccb08f44754617978a35e433283408a8b2f2c2a288e487cf185c39e43a5874a0f9a1c8c3911c41243e1ad8e228e7b243c39e4531921e3f7a1f7c5311f0a3e6a1f4c3e910660fbc78c49d187d23c52488c3e91e2514c6298891087ef3e7c1fb42f785ee2f0a4d8c5f31361273e0aa8151127226024e6c9b31291262e0ac898a91b30bc446c489d818a22723ebc7930fad249640986ab0ee11dce1c687728907060c241463b8c762f2a26ac51912490d2626a84030692184245ec0d111791e0e40887450f060cc23dbc7b71795191e37c86468e77203439d49c986160c1c464c8c91791271649c893705f9270e0748bd8938305bc5e349bf9f3a0fda4ddcb330495016e02d86889373156419949b185fa0cd43af880b0e931d2419849ab91220c424c5c155135623fc4c549a78c1a16b2340cb7d0d01269647c883106211d5618588308e7f1d5439f49a384620b9412e49a1901e25524cfc48305f925be26c84db05f11cee355896e8907055c0a9880b0905032e0658bc28d9717cc2fd43fd8d961cea1fcc3f907fa2f624cec3c5122a15dc1048e008a6b2f140948bf50a69013e027805904b918c65e180890c61266e7c4899992223e64298499786fe2f2a3e6c7cd179101b6035806f04b9019e033806d04b92656010801917920c1c2db487d8fce21f24c9c8a5110d264601080190b36027c060498f903e207417e498d8042007c0a08bc287fb3cc41fe8f32931717cc46f869687f33ccc79883f917951bae37583f2931326dc2028bce8b5f16a462785ae8d3b1bd4379857883ab2f1c0ea8bf103a51a6e34d8c730d39261e4b882fd126e28924c2cbc5060e04a24c1c1a1034a0be2086c10d17852606599833515e925fe06b830280d30964034825e92fb2f24728865112f7396c7384427978635a421349798076081610281d692ef0cec49b86968b3709fc2cd44779786031c23b49758fc61d643ee497396562cdc31944b7896e2f224b8c9bb137e0bf24b7c9bf0d8619ea4b6c1bb001a0e3401b89628a7f00dc1d445398a7e14e24b5c0ff0206192c21246459cee19147288e5a92d310142ee85bc92cf0b6460582d092cb2f341b38c4107a913ce2798bc48baf2f2418382830bae029c13a496385f217ac344496190ce1634188455f9fea3fdc287855e92bf2f1c173868692bb2f2c1d68c3b0755176e5e585410bb508762a08bca8433086410e8bd8924b145c1818ae11249256e2508bd88cbf192c32f830292b3243c7ee442d987610b24abc6f50de60bf2092c123181204924aacb9316c511362278c410899254e5e7843117fa10aa4a8cac718ea2b024a7c051015502460488bc2929b2f1c2a489429297) (ReplayFast.packedGroup 6 0xea41d680e113850fce2b188e287972aec21343a387461cda1b6c3a306d908fe11f8abb13390bde2048abb047e0bdc1f98833119a233c1e58f96879f2aec11f83ce916708fc55d88e88dbb102436e4679957608fc33c472b88121caa299c4090a6506a655d81a886d7102455d823f05ee0daa36acabb047e1b52324cabb047e19221cbc409047e2aec17b839691272aec48c4875957608fc48b482b957608fc48a43c595760f121a0cabb068115de11f85768c5708fc55d862a8e0b08fc382400b847e002c71c8e4e8dc7102411f8abb05ee1b8a263c3a3098d14861d18520903310247a84817847e38d23fec23f1c651a162048f528427238c1ee80b504261812284c16f0b86142205bc74502e21a1405b81cc8fa32ccc3b28a750c4d1f1633489fa8f87216c3fe478b807200c23bec16509a11c060b785c309fd05d60ba84d081eb140c40b84ff01ea140a36bcbcb092e1f3a367c5751ca1191633187f90ea118fe7398e3d0da5176e5e58557161a250c5e345cf94aa138c48e84111169165e14b8bd88aff2934449455d8dae0e9229fc7670fa9138e5e3804109c513d662183a689cb12fc52a844a89c72f1c0b284a38aaa073224ec1670b9d12465438b331601106e45288090f61101e20087b6873712ec1cd43bb979615541d343a3874640fc5ce9040874715fc5e442bf847e38d4380429f9cc2191214dc29f05360c0a15bc2310e3509260b28784847f38a41198e2a84572f247298e5f120907262ee81bc838308c438d41bd9526169a08bc5071836140a021c043060500ce2b1855d147d00261528a8304562adc0048033022e06f427183f4830f25647f64117830e0e8c08b4187847e2ccc448412789a606fa08bc03300122a0c11584d3038200240198ab7150608ac59988910eca134c5e58767054a045c09388b305fa2f342ee84e5030e15ca0e0cbcf037f177427241ab8d9e0ea20c3c5dd030e0c642698541066e182c36785af082a18fc27a81b909a1061e3b78bc4824f182c20d4033966622441528ab700660fd40de83a3047e2f3c57a81178f2a0cd409688b280672ccc44887650ece00245e58a8304560014019893b07460c740df81c1179a177420281870efe1e643e187c5178e17043b788e50aaa1e2c01c8127178a0eec251849d12ba180c52a84bf07c60f8408b8286830f002401983a3150624ec5998bcb15fa0c7411581ab0bba13944b78bc3094a061a0d5cbc70bba0c7411584e512de1e2c2528bc2822f0afc17d8689022e0ee422941a3894a14fa0c3c0370b3100ce5998a0d16662bd400485c1150608ac5e38bcb0346177420284e5134e136c0c388f3179a2b34019831d051e06ac4b741878b820d4c0c3818512a21eb4570816f09f906ae247878a83472ccc2ab8afb0efe15545e34033939e2b3412481c9144d00be0d581a280132f2c00485410aae15545e38b330efe2bf2012c6d90c49002600482b7054a2a0c1158ab7006625444798bcd005e00cc4a88bcd06c60adc5e58009054a2a0c1158ab7063a06f40e0882507ea2a6459988910ece009449d8381091e2bd44b781670f321342017cacd1532170c11580050ae62f0c147802f142a0a9e5e58303007a176a017c16d127d00962ee87b5000a00940b6827f11aa2f0a012cbcb06a62f341818401092200bc012828f07b212fc51540338b862f2c541822b030e00140c287ad054e2b842038353065e13f4269859702de05b45e38b3313ca1dfc4488af50ece24ec1d1831d179a25bc3da8303080200ca203c2a7056e0a9455b83f5037a1df415b8a83054a0a9c55b83f5037a17745e7822b09a60e8c436860b030e06143d685c315c214140b3884108222ccc18c84068efb2b341d18696806700cc4ae4407912208fc17e4009856e2adc40d8009146a23cc4bb432f86a62b6a03fc0a5080e01fa004cab7056e2f2c5e6881b02aa2b341bf88150c160c644078819054a2a0c1158aab0a8225a41fa857317860244415828f146628e4414832f0fa22b5c56a88cb02aa1df42ee831915aa01c4599876f138a2c045e28b07001219a443a8bda9197004c0dc8a0716662b3a3e8cbc711961aa43e78165019a1f42555ca8310360554566860b15562f3a56dc5c10a0d2b5e2698417068e184256ac2f90bd610442f64ad186a60ec215bc2b717852b3e3b38890959b26041d1cb33138a08fc44842b7979626cc5e784a507450a8e15182b712a12b2e23e8405086504362e1825e81172f0c04584a50219236e18381a705ce031c30582dc858b05bc46d41ff89a6170c0ff42a5854a0b144a848db85e2236a564c4a507452b1e55d8bc51af622b41e2497185fa25c434b465b8bba196a0adc16702b52b064e28af4957f109c55dcd530196355255cce471cb6299a55bc29105622542093c5dd024d2ace2ee840511c92abe09686a28edf029c3b74aad92223ca2555c23312d107fe2a181fe9533182c4b444e38bba10142e385ab18ae138a54bc0a508912a4e62a85ac950b204440982fc95072f243b28b33112129fe269871a852b100414a88e287eb2f3c1fa8c9b0d210cbe56d8951054a0cba53dc091011e1a423e9c9370f3d1e6e3cd83308c4f2b0c6478ac486ab0c1c5e486bd13ee0d540f685e480532f2445787d2804b00a401283ac87472f3c1a983a2806b2f1c01a8626865311a450283288077)))) (q (q (ReplayFast.packedGroup 6 0x24743438939126e158c0b88401043603843b183270ba60bf418f842107e502de00486f30a562f0c59985290a4e03045e488a30f2606540e08339178e1b5c3f2894317961f3c25684a1008224cc404851b0a5a158c0ec8937138a15a43b18171016e03d20ecc7931792228c402805f1666065437a86ef0712178c5328677064a250c5e388090eca1f7428d8b01145e0b7c0ec87931792228c402805f1666065437a86ef0712178c53286f3128620245bf87d11362127c46f857283b32c7c17682f316fa18840ec884b08c50fce35582ae86732f2440487651146120c3d889570d3a24dc436875d056d070611885290a362f0c5e58931001203045e488a316661e4c3b287dd0a5618f42968491179a2ccc2948527001203045e481c10eca2f2c5e1851b0a5a104c5e2833901961bcc34e876d00620fcc246879e87e7246456b82f8867300240608413178a158c59985290a4e2f240e0851b17862f2c49888a30f261d943ee852b0c7a14b446680c70f4a28b439e83f308020bfc57888e30b7216bc20f833889232f1c02082f1039e247410d8bcd0ac61004471829d0112232a246c55b138900c601b8030883f2db44a341c190420702209cbc911462ccc3c987650fba201429385290dde19a420988210381104e48087a50f420fcc57889370ec60bf42b2871a87e71e4c248871a84c3104c24b80d5091903065e680c117862f2c13080410a561f9436b851b0c7a002429683bd07ba0f041f9823d0bba28ac20f83c1076e0f8c020851b0a5614b417388bd0b9d107e46d8bc4824b029c09243f381961bbc055893f178909860608bc6823f017c08f40c1979a14a45e1852d04c2002406086ef12ee21ca130c925178903065e68bc301820bc411485dd0a3614ac31e8bcb00120f8c1ee83c104c20c2c45188a9070e17bc302426197862f2c06082f10a5a0fcc5e1852d0a52107c2938009045214a437782610a562f0c06086d70fca0024599851b0a4e1c043cf893912861f4c114852909861c6a130c2610e35107e4928bc487e705bc4a640c1845217745e1851b0a5618f45e5800901820c2c45188a9178a029c13a828104fe10045e640c18012030406586ef179a14a45e18bc50a362f2c49882290a5618f40748563077a0f8c1ee83c10b3602ac21289130b7205b412d40c18a5214b45e18925178a2f345e385290452149c1f985290a56146c2938bc3178e0024172863d17960f0459982290a5a030438d43f38e3609865e1851b0a5618f41e082290bba2f2c293852912ba2f0c28d852b0c7a0f045e583dd07c60b94294893104521774293852d16660984044890508021cf417d83f30b7213244a0841f082e25b2060c2290bba2d6c060811712a2170c32a89150d1300dc344497797962f0c28d852b0c7a0f0429482290bba149c38d80091786149c28d852916662d6c060895d9232254456b896c92a324644a2c4111081250e578869d144d1f465e48b9b0eca2f3459987d114be20740c788ff12ae289a49fc425148e24722f7c9050bdd24c617a84ad14c1249606382e507311e0e3b087829233170c49848cb8b720972360c6c1124922ee3298f048dbb2a1c5c7894883b321740ec4611848a18443728410801300242938529056d0ac636d86dc85230ac41488ac288f31af4231cb9b134a2792075cbcb092e0ea2004c23100122f0c5e380eb05ce146c295852d0a52259c31689d3024203545e287e501962f2c31e87cf0d4628ac4a6804101d212b45798bcd097e29540b8895f123a0edc05a840101c2118c21c85d30896271404f856481d72f0c5e382e70a3614ac29685290466259c31689d3024203545e287e5179618f43e789050d46010407484ad01d62f344af891d016a10042318918801308c4004852d178614a44b3830b0a4e146c2958b3305ca26141698bc501962f2c31e8905179a159c1db83e307ba09842e184ff02ce279c20b833c84c31dfc5438b0d16da225458088bb1792166c1308479138a1eac33788cb11cf239c554400997862d6c5aa852d0a52259c090830b150e149c28d852b16660b944c282d3178a032c5e5863d120a2f34074856707be1dfc00483270802250c49c893713aa28d45e4809505f624fa4a1c4ab14d22c342e185f0927f16e42df8bd8923327544c88bc8922f04945e24915979618f44828659050210045e6490581e203b41d448f3915619fa17bc2f7072e3db432786ea8013002433748e982ce13423b7c76f179121b6479886c91cb0abc18848cf90460cc63af83308cdf0dd418886630cdd0306543879f16da1f4c49c80c08eb71d6c5718626919b228c443479f94ea1e7a30acae10c2915a649c89b0893f06543b282c90c422e5c12b8569093e1902419ce011065232e55a87ad0cc61f52432cf1d179a2f2c783865310c91d263c7875f0e911f4629585270a3614a40ce879316662f243e887651736228c0ca86410d7a1eb2419c893106522d6430830310933e042348f82908f26b452c46199092186444888470c8120ce2bb88c3047d1fe67c08f8310c2251411d47f189a2099412f431f8fe21fe4188429b9cce0a6c734419f863605ec0bf831e8327064c0cf87d88bab10041db80648b6b17542da473795b22b7c5ed46118dca184422b46e5979600e434483c10759109e37582f708be3d5a204c6e50a410fce1f98bcc81c3) (q (ReplayFast.packedGroup 6 0x95c42e846284832ccc5bf8a7505da2bf44e285570ec2046c465862714760902486cbcb0dd228ac1478555023523365cd88ff15122792465c9df13c2297a416cbc917361b14457876511910fee342882d137d0fde1fd83f690f327fc3fe466d8cda1a52425cf3d103118365e1804105ce042a130c60d04c110560d28414901b2f1c17381a109c51f9637989c48a533c3c29447d38f2623323e8c6131ce10f1e1c383c1078e0eb23d0cbcb00822714351879f851e155408d478b8cc6187a3b9c9830ab510de2bb84371c291d76200863c8dcb24e449b89b08a0f141c60b85008daf03743c5421984320c0a35ac30d05b91ac65e4879311461d9430c41c383862f12309c6511ca510de6f78437178d17ce2f986248a7b3fd47fb853d0a32145c30946a58c3a1f022b8c0050e61065e4b3847f01a2115a092c125178903060cb80c080c7018c2b841e1834206940f089828cef00e41d6462f94ce2f2207ac20301e918162988fec84c312d41be82608be7186c36c416b979601042aa803b094a18bc19783bb124205ac06d83028a0705ac28c84fd8a06315427e42b19e0e2f2c5e68f1d0ca60ac20f0c411082502d60f080b48b1f031c4864569978e0b9c251455b8bd618b2294cf2503dd05266c881491b1d142618d85751ce1128e5e38041094510de2bb823f0d62384a20fcbc70aaa15a21dace89079104360b7810c81d72f2c02080ea809301244bf431f9c3a1ff208dc11b07510bb657c8ca315e9085e10b8584852310dc13942798be60cd457e42498c3a385211ac419152d086e2aa850884271aac33b41ef9e7620620e3c04112bd070e18a838683370224200411b876a0e9a080c6b50d4901961f68576809708d411b82f8806b0164037844c800f2f1c5998bcb05e604043cc8213178e04043cc804b17960bcc5e18041179a00d41788b3305da2bf42ab8931075a0ef4032856b03de307c0cb819b039610440b481c70802174c14a800711c501965e68bc7179601042ab83ad077a1e6417982f1166601940d28bc680cb09245e68bcb0082155c1d683bd07ba0edc1d484a5051e127c3cc82f31666070c03282290bba166c08d82f111461d9441888bf0fba085c20083270112027c18882630b1e0a4410d411b857a046a124c1cb02d2058c2008411064e071c2ee8bc911461d944188b9d063d086e2e8857280cb24e449b87991792228c3b28831131e1f7430c8217173a10040328419082e260a08dc27900f61812080c04b17962f0c01a8781178e2f2c1798b330f26084c3c98bc717960bcc0208bcd05e22ccc57e8557123a073c49883ad08020edc08d8557179a0344080411b82ba0ef420880650bba174c5e4811b11462942109c93b15e9012e01a82cd17862f34025803482032f2c1c086e480972f1c5e582f300820bc4599879311e22bd42ab893b02ba24741d683b7078210041de8231059e22f420880650102164420f4035979a012c1188bc717860bc45e5804102de1e042aa81cb039a00d43cc81a1082204041bd848f0bd61db436382d7014a02d2080cbcb0aaa170c0b7804104922ccc1d483ad04260a3c25283bd076e174c0808afd08a613f45538aa508da15ca109cbcb00820eb41ee83b7077a127c498823105e2046c1f98bc90bba084c0328121080201ec13c411b875a0edc1de8bcb042e086c20080e1023601921f9c76514ae298c3ee40ef9796238c1f9404b8bf204641188bc717860bc45998bcb00820bcc0b785c30aaa162c0e581cd139e03bc3cc81a105da2bf4208893b07520eb45e6828f09420ef41db83e30a522a9c55286d70eca24dc54e855b158a2e7402546d791c22f2451f82628a5313fc27e85910a511a1e05286c687e7256c1f94677901a231a333c0c712190de61ee837883b307647fb46578aee391a31fca6b15f118862b283028c3715dc3694611831e2bd2194cf811f06218419445218c36199c29043898bba0e22303c87915f90ca650583288bdf0cd4303453f8a7e09ca2f1cf251eea175679d88191ec1173e0ca831e816b048459980b483ab2f1c171819903a915965e6835f07ba0f62191c29b000a258218dce470ac902d607780b50ada0c6c19185708a5302bc294458b978e0b8c40045698cae2f1a2b2ce5112fa396c31f455b972227545b68b62830306042b8452d9d0a0e92295c5771c8e396a025c765009514a6229806511a1012e2e18a9d0b562b0c4b78363063a11244d8804b04b1149e02f89db1789147e1b08448838f2f2c0e381690baa0eb224fcbcb007e0f8c1d64491814e2922246c55715f910865e485dd050d0fce1f98bca883f104c17c406180be0182209c361067904062e9810108a50ce653a8c77172e0ce21f9c3b117e20eba1c4c96f10810ce658488790a3e2e2c56243258b8605bc2aa896f09fd0c7e12b89aa85e72a3453a82ef8aaa1c02176caf515f2162c53a85570e0109265468a87056d090654d857283b3145c28c8302838325bc38d40f585de1a1a004c0090ace2f3202ac055018a1dca060c241049102de5b88a1e801300243c985270a3614ac2968529166603045e488a3032a070419c8bc7016e2f341638610816f03d405b8bcc81eb00242958bc3166614a429380c11792228c3c981950eca1f740e08339178e1b5c3f2894317961f3c25680411266202428d863d0a5a0b9c5138bcd129a) (ReplayFast.packedGroup 6 0x29dc4a3458980a201e2284ce3d1c8a1b4428445719ef63e322b7ce3d0c920094367818e852b29543778a2a85270a5414988e28a33399c73482a10b2d09261248e128a27260c23f45038b12198c3ec44c7802e004c50344b78306208c3a3449f8022003c4b643e98e420fa21b2c36507d11216390872288c70d9439143cd898e0f321e1c4c70785116e342872a88671a147b343f38d0a3d921c8c391102d0d6e1ad881687933a2c1e443cb9c3e1ff21e3cb9d0bc22f221c4c22907110ef611c8ad4874b271445b4099946a02621d1c65b1791068e0d18bca871708f446d436d8dde292a109c9b50425030626d80c0818b202c3a44031818a00c2061c0c30ed90d763bc873e863705c41c5424184820c6a1aac1a50dad03a6074862485ff1444289842485e72f2440f86c3114612da16ccbc50266253a15fc237052f020c12c42879b22363c2b8814083b31cdc7fb4029979600a43c08bc2831f21d4312417f83b23fd208dc809110d02ae5ca88f280532f0c014800702361a740658bc70f262f2c2aa804116662bd4478893b075a2f34377893707ba0ef41e08bc512ae1d84313818f0156109454e850282372f345e38bcb05e62f2c5e18bc70aaa010408d84971476289c599800700522f2c5e18bc70082046c24b817f147628ac52a893b075a0f045e280c7060e0e1a0c7c79317922e6c4518831031e18620bfcbc9173605fa12bce710ab909063e88ab8843719e41d2417f8f262f2445188310c221ac2014cbcb178e00a40cc81e917860b9c02087c082fb0b8c11882d882d71d8436641358b86210a083c5770da103ae51d84a50bc903a636a85750db1038633487d4816b29544538a2a805300a45e18bcb178e1554075865c805302d454389cf1796001c5e38b3317860b9c0208029018e08c43b680e101d2211c5e6890f064903865e485d70bba0c1c05386650b1e155413a81190bf21e6413e80e115e900a65e58bc717860b9c54389cf000e2ccc5e28231179a00a409a81070b421554406880109b225bc2f5868681c324ec0704135978a29545e580410ec21e843748a2b051e155408d410797960bbc543862715a6086a014cbc9005203a646684ae816b2f2c05a8bc304c22f3205ac0e917962f0c05a85dd048102d65e38bcb178603a405a80c70eda01041798bc9000e1d945e6890f064a2e6c4f289df1666189c11882e302f902d65e18f071cfa37bc48d835b057e205c0748e3d1c921c241b28723179638045e38bc51af2185c1ae83ed1ad21ff421b8e450da20a7c2848e891d0a0f241d289111e1e235c79586850e4a1cac05a8bcb1f2a40b408c85f9179a041c2ee8240820f001c5e28a5517962f1c020823105e60b8c7f28b33200a2f245cd86c5115e1d944f286990c4e21944ef88191ece05ac5e58041080a12942ca85c7011e046c21981070196038c22d813482d73d5c0be8fd50aaa05bc46a83a302360a5c0bf40b588c6001c5e28a55178e010411882f305c62ccc5e48b9b0d8a22bc3b286990c4e05ac3ef87d7016a2bf41f9855702de1612120c231178e0b8c2aa880d02de170c400841104b216c40f0c08312dd05fe250855e82fb05bc2e18aa1153e29ec12c416b8196034406682b50f661eb419241358f7a19f2074cbcb178603a41308bcc81d32f34003864f1e0e39f46f7891b06b60afc40b83cb13fe1ff4725870906ca1c8c5e180e9178a22b45e38d691af608fc723829f1d120f2448882e7026a199418d8e85074a3c3c795872511ae1a14395816b1eae3d943978bc90ca22e6c72880c71f2a2f2c020902d1c0240144878555023628ec43288191ec23dec7c689bf07ce0db44cc8f890dc20ac431286d90daa384c70a8a2d0eda121c30e8355064905ae5e58041094a155408d8bcc826b2f0c0748bc5018e3e545e58bc7008204d41838555078e2f3209acf071cfa37bc48d835b102e0f2c4ff87fd1c962f144568bc71ad235ec11f8e47053e3a241e48911018e0afc38483650e460b9c0038bc90636233474283a51e1e235c79586850e4a1cac0b58f571eca05fc19a8bcd1eae17e408c8bc5018e2f2c5e3804105ce40b47f28007200a09047ea85550236128443288190746157c09a82ff0a6a11fc051817c82ff2f243b28b9b063a1b0c4e4847f179a05f64c181a11796123c26c81e082d71d945cd80c705ce2ccc0b58bcb00820b9c063840d094a05f45e6416b88fe27244f589e514be2a340b5417d83421e645e5811b091e155c0f08a8d143103a65e58bc7178601041738007166620b407480c7060e11fc3cc8bcd1196001c52a8bcb178e2ccc2aa811b147628ac388870f090a229a074c007105a2f2c5e184631c0237bc1e583ed1ad235e421b8007105a08f42ee89ff0ffa2f2c5e38bc3008240b408c85f9179a03a45e58bc7008212942aa811a81d303a449b879f0d4503a67838e7d1bde246c1ad82bf102e392c38483650e46391c14f8e89079224445e58bc700822f3432987271eae14cc0038a55105a3e547f28b33200a243419a82411faa1554406811b1e3a28ec2508f29145e3cfc49d8939138a1a1431e849f0af21d847b280e907ba189c2b6856f02fe095c7298ab91d0a0e94432881907463fd42af851905f605f414348cb951224dc57a4773926e262a231c23d0bba2f1c40681bd0832105c3b9425797361b14457880b14ba))) (q (ReplayFast.packedGroup 6 0x5c43a284a28c831a7c0ef86408b4f14942d386988cc7198c3f384348c331f0c221861906211a56357869492bb0c2c186883092b702bc02149558efe21e24a9c88d0d3a1f4a02dc0d1006e016a4a8c789105d251e4a78313128e24e4417494f951224dc57f4947862615e457e46ff84621bfa4a1c821132525065438b3315f924fe3bf8b3315f919ae490866b0f6d0bfe17f891286670bac199408b978604c404541c7978e06640e34935860e049216ac30b11460b52464cbc9078e1d94464477d848a1df2499cbc91736093a412c08f1049148e22b852282131a44048810892632ccc1ba462d930618b2497c5570a8220ba492c2e5045e0b6a460c2230e6122ce3c9880a90d31dfc40547a189a6182c15b46b385e221a22e9c5d30f411a9e35386b30cf520ce55f8832916322cc11f8bc6841f20843e941e5841e079434c468f8d1e0d5c1d44039978e00e448e458d8aea16345e4482b8b8608c436441ab97960dfc0d545bd8c1616f21c8c3911c260d6c48d8def1bda309c70a48178aae2c7a154cc2f055111a6234821a8d0b054c34242419056090202dc01100b51eee41588b08cbb26cc32e46dd834e205a1cdc39b17990a661bf82988bc3003c3dd42f585ea1782055cb3d01551a6e4d686dc898f003c263456d966615b2207c69b179100a620780288f1b1e3446049158832091c066808084ef271c13b467d979219f434f41238616048a360c9af0d811d263a4887891e7008c00f821e883b296c597841c83a7155c417402d8a0a00b40e947f191e62f3a2d3c233078e2d6c2d342a985520ae43f8490f96662bf2486cb0d101520ce4198064910b2f341ec8bf707b500b6016888491e70d1421442d1860e08e416848f1845228fc12f482f905e2be2477cb0d178e01045e5406b978e15240e3404980d601242184029810a00a2475cbcb0a822b42224c017002210442ee84488bcf2f3425f85e717ee0f623c2c223035a059c3c248db863e19d443c48d789ba137c2d1855a80cb38045e38ded0cea0192463c2e50b8e08c44f148258462171c04a480b94ea202a13bc825118d04a65e28137096604a203bcbc90b360c0c12d807704ed23064138438916f2f0c01e8133021522c6120852c8d2f3e2c4cc446d91fe1a5a10cc46d043122ae27d8fd4912312644fe4613978a04c430945f180d617c243acb6f137a249a432c30b04e1211e44d88ab0c651a163b08684869b0d3456543d183d2079c1e848438bba247a417cca515ed208e1a2848f082520665e184a51241205e3cc880b96662bf2400c9c5155d161e1738586885b2a345998a0c8663202c198405b9212016a215cbcf085a10aa315ce4504563984426451385ce144a138c7670eca09c2120cabf0df2382418f8e470c56090410d40f581ea2f1a2fbc0a9014e17da3d5c7ab062111a63248468831f394c0c741d983b23fd238cc0830fbd056e339815a87a72f341e98c4707b1087e10f8675178d048e054871902451ff63e0891d00851b3e23e89528abb2f1c17888c08a130b9411188ea84372afc37c8e09063e0fb42bb85091c7a192410d86cf0ab91fde4838924843b08741bf8bca8fdf020c08845cb8b9612523f6c73100d91f7e0b789348fb326dc4d9878a8fa3059c12d44fd85621b7a043c08700ee13f23deca4309fd087630584d30ace08720cdc16d033508760d985370439046e452811a8bbf1bbc20d439b87ba0e6a2c7c9b30b1d14ee299872c853314ec1f0863c85270f741f1829905250e6e1af83da844f177c1cd406d8b3601b4181415b85f2089c0ad47bb82c205cc263473b806a0c0a0dbc6f30e7506be0db81ae853b22344974299853a0a641814315978a017418a8736865704dc1954237846e1b1a3d9c6c5088623e45cd89ee86cf02ec05f836680db022403647a18bb22f623cfc05f12c91e2e11485dd0b551de62ec839a81432444050476d9c8a25ec29647498c8e19d418f47478bba255239fcbc5026228f2398c27f0e611cde5e284bd024906be0d782f88e6305b412d472b9ce20f22393ca8d15e9028679480a08e432afc39047239e7e116a213c0250ca215ba1b5c36b084d1b562b786d50ca20092388cbc70a861c42390c647063d1c465e382e30e21071e0e38bc68c7f18fc57a44c1950e1302127cbc90eca0654320824f0d3d13065e48b910eca13044778195049f077c127471182de074a387c6e505d91b662c688f7049119de5e583810ced057602081a102b91b5e22187f70c651b365298b99116219fa127cac51122093c18846b585c608bc4e945e39e1e178a358c96100060a6a1e6cbc51af210da1d0c3cd0741184e04e812a88d31574309821a843311a410c46178462031c30b40e1915203821fdc9d11e51028679f83fa8053090c0504009801200a21cec8a30f2219a41ce46858f7620ba2d8c5bf0b6119f663685248b1f2db42c746798eca06543ee8627062113262e384050991133e11884ce8cbb2db44a343eb8eca22421e1c3c307d508d62ee8234899f1014267465b9b221cc46c746278fda1fbc5ed4193978a064c3c5462580be1f6a30cc6af0d7a1a5230bc2e703321ad2308c34107d9179679f83f28a5314a47b045e18b7e12b44dc425d8b8e023c12e45b18b72244a232cd910f7a363a0bec19902f9086623784650431168637089f88b2f037c1af844a8b1f) (q (ReplayFast.packedGroup 6 0x392c3848485053e016c0328e4682572a1c4e74125938a2c0206dc64901b500be2a1802f0a6d045e1148730821f136c48c40db884e063a06bcbcb06a6068a025c015001a012c38c40bf960e198202ac0550dde2f1203bc0550dde2f1202ac077179a01545e1819112ae0c840618bcb091e016c4b040b18162096a03bc15502b2060c3e6805597862f2c05f807700aa2f3c25284050186023c251804b035e0be4087842b02be11f203bc0bf179e1bcc37a847500ee208412180cb0936228c3b28bcd022e035c06d8640822f168c26f84dd09de0be4483803081b702fc5e7860b099102fe03b8821048602fc06d821d1799036e37986f508ea228c3b2864101af228c3c98b330eca173a05fc0bf151e2a444ab40bf936602fc03b8821048617445b140bf89a608a42ee860b00ee090c06585b3082e1064377865d139a2f0c0ad876516662f3425e82d911461cc41288303017e017c3eb87d4817f2f341af84bd014e049409583d306020c5c1358137017e036c06b8117092a14e2128c613058a017c2548bc682b721040ad4077979a1bbc5e480cb03862f0c0c8831b1786032c5e481c303221bd437984750c16090c4e6807701962f240e18bc303220ba401180211796094203bcbc9045212f416c85dd09a6170c363828100ed0c6e5e784051792177411485bc803b008c00e42e986fe2f2a128c54108020d3c31e4191950e0b3c0c8893b16661e4c57e824301961bcc3e68937143a209c342876116c6212c1748aa30f460b7c1288817178e2c8c159838f179e273418d4281897a2f242ee82810f6a184c12d805700e21042121c2431785070e5e2805d0385033e1af80cf0895212e3ee87db00be25b2378cbc9178a029c18384910de1090e12186f30dea1f343778bc517222f2412189570002030c425424386421bbc5e28b8f17222f240658243179a112425e82f900ae24d2420cbc500aa2f2a363c2291081090e053824308321b1a444cbc9060e126c13a473f80420064172859b0112088c32c4173978a031c183873e82bf057c0b984df09a11b3e5e784050d9d1f3e40488890f9d26e65e48809114a1eba4b4c60b12d1212e30587f68db7212c78e86da89832ccc260451f897a147a1ebcbc514aa0f5a4d8c015068e0c924d6c35b157e1be247ecbc3011e129417288fc91770dfc0d9829c90d721ac1428bc890873e045008f8288ab3c745e686930e5222ec488401d803a0d7c22a478b869e0c0a38fc5c30f151c7638e871f0fa901660638bc9060e08f442180a70bba12f41af8a4900b20c0c4d5c13300a204ba4d3c22f0d8d26960cc8492933b1e5449c833688b311640678007179d26660d38546932b115c30586a893270d7c5e64991803a0d324c5ce010cea22824bfc62b076916ae2d68c570b550e6617183988d4f271c3534971903a1e6a419c8330da501665e4809f00b209d24aacbc3062a0f3a486c8ff12e10f3e6bd8bc5178622b41e7472590f2255448646938e4a3c74794451f85f2104428f4449897a029c1b084488c5f2afc1f6413186ae1a4a04ec131013a04ba246cb330f261232229c62f0a5902ee05d80cf08a52286704831e89c313847fa449189222f223e6c9c50af20b3a19ec38506791f1e45084cc8ae7228c3e3438d97960e340d14109979e15cc51d81088cd7042c325866a8a7f1f3429f41df83be082c27945cb971e26b45b1430985f60c245ec414d829a28fc2e54905821624843fe48eb90fe289245cce5f1ce9113e45088b917b50f5e5e288af07ad016602c806f089d226653a8b3315891f3e44c888688572f3c20285c7085510ee5e580cd0bd610ec1a287ce8fe312945e7828f136628aa3b7cbc90bba1dba110cb0d044113ae58684ea8f3f12ec5ec41db864e076c200879e8f73155c4a0479d92760dfc176477786c21e722d7c05f07a5138e477855709c62f2a2d4c5570a922bf227ac9951791138e27a84e28acf05e43dc41d58046007c5e3816904020752271c55711de0ea2251cbcf011e171c3f8441b96562c0c57e44079452327c51340ed81da136426d85eb178501ee03d81d686ef2f1c0b784a2859f1e4c163cb3315e903b65e580ed12760b1c5e6837f150e0b3c5998a0c859f2f2c167880d17850b3e5e580ed179a0dec2f58bc2858f0b1c167871a83a72f2c1a983b111d6074a165c5570a822bf2076cbc301da25dc5e542b3979612940208776853b15042b38536840b15e43b1403f807e0812076c0ed178500b6034802c827f2d9409f40ed81da0b3c163871a84bf170c49e40ed81da2f2c2aa8bc70f1215042ab894081db031c5e282cf05962f3415982c701a203345e585c304be170c06a80c7178a0b3c1658bcd05660b1c06880cd1796032c4db897f0f1210442d7832102ce03b451d80f114d228ac12c829d138a2054356871706ed097e2d485b3078e097c5e680cb01e225842ee84e31792106c49e425f84be26cc543894884bf097c0b3896084bf128c076825905f20d1c48240ed89a20db44bd825f04b201f4076840692ff2f34406896082eb28ec1d4416182c205d24bec36314e10d465e785c106a10e8e5e48179074525ee0b380170096170c034497795922f3a09fc13f0ae6280c1884455880a11f422a496d91520c2c4518387179125864b782f90822104e1a384128e8b2f1c5e585550ffa0d3c1ee83a68d3f) (ReplayFast.packedGroup 6 0x1fd44a485cd178a10740048b87107e0d5c23085c8885f157401383cb085e2f0a2aec1bb0aba2f0a217c011001a1fdc1b68bc48183134c2ee8944804f2f2c2a0837f17861cfc172822301da170c46084010c7a0d3c1a387ed054e10bc01e84a1095a009c33982f9120e23a403882dd04ca096a019cbcb07ba0302013cbc305ca088c04185610cb2009c01989648733069c1cc45bd9796238c1d643c191f60f0424f45a3861619ba217c1bb085d15de11e89688ae7182c26985368acf28ec24b86a28ac32f0c17287ee840b24e410289c4879708a453f4325864a0c7c1e58a130c5d073e5e38555039d15261ab83a68a730c443d688e68a5b1004196c03d0f6d02363f4808d06591466012821f0c3513be0838a7907a613ae2ba847c89530c7c469814c86cf186c4698366811b2ac455a87dc80d701ac046894c893701743ea430193ea189c36b40e18f220382144c3b508a9026e1808289013609d2242c62f0c350e0e02e838288fb394430d4379869e0de223ac505187a1402234c32f0f7a2342231cbc91ca615d472d872a88b7170c3ec414d829a0c7c1e58a130c21115e0328e090796262c6f78610886f2f1c6f686750e410e8e1a086570cea37ba0adc70502b505de1c783a30e1204dc0bb4433871e0e8c384822b02ed076e0ed8bcc835301940d443f39e820fca215cf410865109e7a0845a88272744349440393a23caa1f6c9110d250f564888f2a879339cc1e443d39ce614b21e7ce5f1ced0e461c88e48879b0e44725400b8722002a1adc35b1c910e8e1ad8e4a871f0d6c005437d91621b421b3c8b10da50d064588e46864b2afc323431b957e1be20a6c3410c8d050e0a1814c862f20244a942e9802a208a14ec37f05390b1624789608483090423442a183061a1214cc77b1136222c4434281936602da131c6e90d4d09461bd84128493125c3f8424394fa13aa11fc4db0ef9016e1c0805a847317744644235935e1ada104c0111361080e35f881f0ee1070e007897a835f0a645e541a3835a17820adc70902b50676173899882ef0ed41b2415b92fe0d9208ec4bd0de103be5e48e530aea1c32032c3410df101665e48e530aea22e2014c0590052246c1ad815b0052246c1ad81770052246c1ad800b033a01640778bc70bbe01640778bcd01da00a448d835b1af60d043a4811d1c96121414f82031c8e39440e18064833b38f47248709090a18ac55f874882ef2f2472982810aea121473a8e5f1c962afc3a4415b9af20d043a4811d1c961214315829f045638f47238d7906822f142ef8d69079a0fb43c08e00826f2f2472886511171046e3628b9b14b90156446880900aa15ca077cbcd04c20b944568bcd00b203b4014891b06b62afc3a4811d1c96121414f8e470f2635a42ca8a23047e2f3c6bd86ef0bbe046c3e78837111e20fc3c08e0107da15dc7098e1511e6092410f87fb08021ae40778a5b0e0e19b2077c11512761554060c34f0c790166014891b06b639f4231811d157e1d22014cbcd026e37b46f782e701de24ec1bf837b033a37bc0d181371bda37bc1be837f0f1203b449d815b06f6115c6f78ded00520dfc6f7893b1bda0b9c55f86f911b6262c128842d0ace123c0418134805300a455f86f88053262c104831f060a0dec22b837d01da24ec17380411ad2090c377817706f6115c1be893b00b2295408a8bcf0052030424741779af206a4060848f081a2f3c08a84bf14aa08d44c9842302ee05020adcbc91ca22afc37c88db06b609440ad8e3d090a392472f8e751cce39a432688711ad216541218bcf0dde045452d8a4d100e20ba0d1c1a304c6392c08e8485053e080c3158e471ca238f42ef89548347068c1ad8abf0df1067673e8463135a04740ad8239033a39f4231813702b608e408e8ded05ce37bc06389a513162afc37c419d9af20d0437c898b03320c1416d85eb085a159a077cdef157e1be41ad800b035e0a845e68ded01de152430584d303390a864c58e4b0e121214115862b053e38f472388091bde22343e986ef079d0a067298bc9001615d4386426386b62afc37c41a39c9604741158484823b002c725870881df06bc55f86f906b603bc5e48e5102b6121410186f906b637bc46d82511c7a392472f8e7510ce2f344eb88f708020a840768ded008235a41218287035235e402e86170c0617e408e8bcd00ba275c47b8401094214642b08964823b237408e81a31225080e7258e5f1099068e2b083d481df06bc5e68def157e1be41ad800b026e0a041828bcd01da37b40cc82e7047a0b742fc86030e4a068c2aa816f11b2170c041897903d2079c103820304c60a0c2cd836701dd0a067258709090a18ac1158e3d0bbe0c52135c6a3051e1e5a128c88d10121f4c6b486ef04872f146bd88ad035106be55f86f906b6002c6f682e71bde2f3409b8e7d08c6056c3848e4b1316088c0cc830505b603340d78223105106be39281a38f0e0c920c8c4030eed063e40888130f99057e40e881f0f99016602c83a3082104de1c08abf02be2afc37c835b00160e0409b800d1cfa016c1aa8e01178a35e470488db1c961c24242862b053e08ac71e8e47031e2024377888d0fa5063e6f783ed1ad210da0afc4630df20d6c005800d0e12392c43c805b1315056e7288bc900161c3438486511c7a392209bc6f906b6002c0068ded0e92))))) (q (q (q (ReplayFast.packedGroup 6 0x19425446159ffe188a204cffd081117167fe86228b1b3f643b44521a00a1482234d00508d1153e80285c4884f109c2a745338a66153a2a6c7230e59150e213872c88571c8c3974367884e1cba14fc657053d0c0636d842a83df1b6c7b141a983de3d8a083c1a9020d0a9e4c78300854b0a94153414f86ce20ca0a1c14f02850e8e5888680835306a41d1451986aa260c35a450d966e1b3227fc3530b821554313835508150ece540875f12e1012602483b289df1a3c34841a983520e62268c8df095d12266f6856e804f009c5e2442f818a2242207cf6d08be1a2a1fbc70b0cdd093e5e488a314ea1e4c127416b8f1e05aa127cb33049d0c3e187877884731c5411c43c597921af442e840e87633db422f83f68707117c2b842ef90d6214a09ecbc9115e130206ec8f7027901a60b785c300d203741774325891218ca116c167045a1342069c54d09fe1414069850d06050c7e71e8ded064a39145e3831f078a29e447b8e3d09de29e409ec58d0c9904ee7fa8ff70a1e05fc28a813b027903763c5816d0caa11d206ccbc5061a03641c1402781ba009a152cbcb0a820dfc1a783dd07610a8e1528ab7054507fe2b782b0805b134c5e3842f03fe034c2a1816f0b8608c40d382e300590a8e47c82a30c2904f609e8bd8890b0c2c24d447b9c0212121d3c47b074d13ae71e88611092146433f89d70ff10406096810087931cac27583c8890b2f1c6f6867509091d2653e874a8a633f6c29846d9961a12aa083c6d90e92041c461831e8e972c343bf8afc8e93157436cce511cb62f2453c86d909dd0e6618d83988e6b29dc37c4705879a08aa1d4c48f07511be65b8880f172217ca343c8a713b101765e5805d0f0116ee1a783ba86e324541624333901a0b12189c91506050c162dd833280bb2f2c02e8313060a2f3219bc6e906e10c1602d8305019a1a1c162430580b608f418283368d0f25bc3c24337890206b4208868705890c4e37c8bc905021e8437c8bc90e0a084c24189c506262a245998a0c86271be45e487050426120c4e28313133e20bc457876516660cdc392c6690f4e1f82390ca5513521eca388cb0d10d11c3625e80a713551be64bb8bca8c632374318892c8927031c24946ed8df20c92311d0050c4505d65e38bcb101a2f2c020855502e91b5e36b8bca894f1bb425341759796032c06685eb1456123c1a381748e13286c19d470597962f145e6805d018e0c3411080a300b61c14172847e8e0f17045654705835a0b12340ca39112e1a02380cb71150e28d42e541a383461092064c5c10ded03065e280c9018118e62a086388df3234c45046f186fa0e8236bc03d07c60e9a369cf75079617520d4c14d11a606a2368cfe50e9919ee7ec867a87df3e241f746c78ea63fea298c5311fdd1afe4ac874a8cf725647f745639ef63e3a2a7cf790e6912ce7bc8f8e871f0e3c384400b80161c22234d02d0ead1026816854e86fb40b4204434b812219ea1a0c90d05f90c062bc834a829727c418041438296050a113c563044d0a860ab82a08137026c5e4431f863e0df2131c81b04c506461bd8190847f068411f405b801a016a18fc325068106a60d4831e868b0d1427144318a661cba1d9c555076510b62348430871b2f2c1a9838c80bb10b4269805c885b0174195860b00b90e0e051838286572f2c45d8bcc81df002c077431589660caa110c383178901765e686bf17861e245998bcb062a088402e431597920c54182823d0dde22a44398811102627144a387cd085a0c644ce86690f4e1f843b384230f0a0b12110ca75166608821a8c05b058901765e580ed0906177c5e284c500ba12f41868133122e02a4051805b06a20b1435681a3138a10944a8834f0aae043a326c7ff10061932362c4bf096a045235fcbc30f022f2a35bcb3307d5117604f845d08990d4602d8bcf094a101416281a306a11a9e72d83410c92195a349c9b30cc228aa342c31d138919fe734886b1ccd19ce0118021051519b600c801b051519865b885f3170e118232ecf0704991936527821e8c9323cc14346479796010425283530566310c1dd45a78d72169a083c1070ab918a636d8f608953382425445c99ca617245e445ff91022bd2231c4630ca21caa174ca891509005e202801709b20ba2231c65708c5089e2ff82268a0f037c283442983de10aa042cbcf094a0214214424d9e1e09322e4c6570b91100e32b8106849b100c126462789b629ca218cbcf06a617042184429979e0d4c2e084288c2f03b473e45f393662d8a03dc16900f517865e48e530aea17ca2e7c5c30fd917362ba876c8b93396c2aec57514f10d761ae844287670d4c1d944d78c9e3db47ba447b92760a3c23d8a2687ab3c3c1ea449b80be126a14ec4d30539112e2258c4f08a10d2e17e834b0ec513165e2830d14d912e65978b950cfd115e7888628885f150c38043f39722131216bc2db184a0b5a1e5cbcb0ca62f32145c28b17950e66192898b1bdd0d0e33a86110c350b667008456849b0fcc78e8f2481832f1425c82d880ef016c17c402f978a029c1a140098c1608f40044027978a015c1c34009932e009c1e5881501da10bc0608013002e135c0dc878511d21d9c5998793109615dc2ee8077001222341b680550b9a2f141268888801320545e789b30f2603b45e38711150e0b8c1cc802f0ff6) (q (ReplayFast.packedGroup 6 0x15ea238cbcb179a034c73e805d1c02150c1cc822b076a3d5c78e865d0f420c6c21984131eda194c7ea8f571e0e218c7f28470890b394c5e486430ab9114617280d3179208f45e2876f060e031c23f8075046e2f3208ecbc90bba08f45e28491014e0c1c3b780c7097a047429a8237084a136c03a80710b2e160c23a4237978a2f242ee823d004e104408e421188321dd2069c05d0f4208445e78237018a148c0698bcd0f4208445e7823704261b940628bc705ce1e643ca86cb1002176c14784fb09c5112606383070892144a11bcbc501a62f1c5e5880d0aaa162c06182c51799053e6b4814e84232f3c228821300ba22bc0698bc71796155440682e70f422ccc5e682230bd60ddc2c587991306104416a8523010608dc32683bd015220e41084479847a17743168419037908e602e8b33115e031c1aa865708221f5c11c81bc88e317540ba445181a62f141e78bca888f10441a7835f017a160422885910a0d0f3e5e382e706ee030c104898281a701740698bcf178a1e841c242d19f2a10c42b882d082ef23340bb43858efe120c29140d38f421c44069413786ca04da099c133070904de7ca841308f1034e02e8bcf026e0f3c59980d30a1a2f341d1877f02950f3e599877f115e061424289db0cc61c0c30c414b80ba1d942668b9b060e26a406384bd0e6e029c110849b02721f9c3f1814b108a186447c844708e227ba0bbcb330efe084c520899e81a739f402e80d31bda246c4c581771c020f347288675026e1e845e7862f0a560f3c231865114f2104c32788ad1eae20b46bd8f071ad2093436a84311fca147223cc53b07fa1d0c23483a106fa17140c389bf0d16093478340d3979615545e68355008211e42fc8603018e1e8402e877f16661d9424185ff0b8605bc1048a2d0a0a14642b0813301a514767ca8f07179e193c7ab84270ae209444cd86e1056114261c2830288f304dc13dcb9b00ba1d94063877f0462121c38d830b13922a344988478826f1e8438886511cfa04dc53c8bcd179e147418380c7097a029c4d585dd0a1230cc5e587a100ba1dfc59984830a46009c2ff86670b861d1c03a807304f611d42cb859a8a3b2f3c5e686511cfa04dc53c8bcb04461e8472880c700ba1dfc33a8bcb1c022ccc3b2851d0a56030c28c8ded0c5d148e599821305aa2b0228cc51313060c2c29188d88a1314642848e508a332f2c11187a100ba19d4700851d0a56030c28c8ded0c5d14763b28b330efe19d470082d9114235ec48d82d50af637b43d48afc826f1e843888fd5179a04dc2248f1d1eda2f2c32987a100ba19d47ab8e7d1c023f94783802910c61ca42ea8175049a0ed41cc83cd053e199c06189831bda18ba09bcf1d1eda2f2c5e686530f4201747ab8e7d1c023f943888fd51e0e00a443187290baa05d412683b50a8604da0bacf751eae2f3c7ca85330ac60ff44df8251030e266c3a68f811f0621842348a0b02ea0e82168c3fd0c490a365e485dd047a137426f85eb0c162f141688665060e124428e896b0519162605e873a870b00f41f18588848b15041c682b3070a26520cbcbc90c16017417381a7048a1d540cb4525847e05943b381d70a471fac3ee411d978a031c08e8bc487270e4c5e244099eae09342598533081112ce7ab824d10c63d5c25986d28a3f184425742ff946a24aa123c2ff106a14aa122cbc90eca0c443e18245148a091c5e4426997921d641348649115e2912242c77f16660dd20e4c411039103ee5e28027018e0c1c332844908e60a3407d83bc8727184c242892285ab084c5208578848f22bc2d34245979221743b281a705ce1aa416a8233048e091429286410f5e0e4c05483c7178a227428f43498692148a266c89f0999192642d82e512510b465e280c7004e0b42321c2d91c022f1c6f686750c2214aa262cbc5018e131226bc57109ae158a311c893029d0bfe6bc814d0d4e2f120a7cd79178a186c324814e81a7034c17f46019f023e0c30088430c86282c5028b2d0cf1151e48385468203263c08082fc80170e4400545e3879a002a2a1c623079912a625483cc895f100c1e9447d895e13021e9c55d08fa0f4a27ec6730cda0a6a0ffcf6d13361a5c43088490dbe087c0ff445f9eda117c2a186530a9909464df82508157294c05544eb9e3a3db47838bc90aea394c53c85e31eda266c34b84eb09f917fe393868512dd06262f2818885d30ba42ff425187ce0942013c307004d150e78d85431e0e218a095c12b085d18ce49d892e8c4b1d0c4df86248c531d6c15183108c4b061c23485c506fa0e821d8cfd508be3db41d88632837f2a34543823d037d0c7e5998a750e95094618f8250884f115c31442519faa1352111c4d9082e09420e4c22303910f0e1b38a6f084d0e1e29886d10b1a18541e18fe50d8d08865e280a7044218941c346339eea18ca32bc245048e0b12319c99b09ab19ec36884690c660e820bac4d502e9195657e8af9127215e2326c331158108e611c89da8c670df430a8fe510a90dd63078c6306e9181e4548a850f6118164fa89f112e6181a1e1c54f0a420f0a2c9c4030791062634589bf031110261fe89bf08110c7e302874d08d20e841be85930b89041e71e8107063d10260c386bf081217143784189830e05d62e2837c81ab03540ba4185830a0624390462386361bb41cc44a985b2) (ReplayFast.packedGroup 6 0xd54406805d0f262f24451880500be1554063804105ce12f419980a3122a034c16682c3088e1ff409740d386aa0ccc48a80a3101a104406984bd00ba1e4c5e488a3100a017c59987650fba01041738809047206f448b83c7057a190435240e996661e4c45188090f62120c18b87a90de60492042c5c10dee035c4b7407b91ea18cc36b40498f4201ec0248bc9179601fc2528ab3037e00dc5e683810c8e2f1c2cc893e80932f2c0248085179a03440668332810b01245e38bcb0b2a01ea023cbc7130601041738b3314ea20143ce85a900be011c4b140498f421c440744017978e155402082e7101a17041a984a5080a005c0428983091e1f0448e804881d303a44bb8bca81d301740748bc7021205dc73e805d01d22f1c33a8e011bda246c45083cd0f420424317829f076a2f144568d7b166635a43dd8f0707aa178c1b283ed0eca2f2c03d8bcd0ca6031c327850d07461dfc7ea84a51f2a052c25e8fe51ca20e4c36a8457060210ac1fe82b103de0e0c4df81870e9a11a41d0827b08ee0df430185f902761712084c0e9178e1e8402e838500ba1e84074807b1cfa2f2c6bd8bc51f2a2f340758e511ad23f545e386751c0237b448d88a1079a184414f83b50bc60d9478383ed115a1eec1ea845f07fa1b5422b8301081e0ec40f782b081d72f14202823d1106009c55940e980f62f3432340d386aa195a03dce7d00ba034c074839900f638045e38ded0cea18bc2e4407b80ba2f3c03d814701a603a45e689a91ad20e645bf8e53179239f45e58e0105ce010407587a10e2201ea075cdef0c5e114c2e482471c2638544798835109e031c516861d0802110c33386af021203ac0e28548828f034c0748e7d00ba38040a38bc71bda19d448d88a10c5e17220a3ce7d01a6017470081431af20b640748e53028e37bc30884531ad2091a0a3c7a10e2201ea074c7a100f603a43888bc681d3051c074805d0f422f3c03d8bcb16fe15545e78a5500820b9c4d48b330e2229d43b98bcd01aa0624405841b16122a9c08489f713e227d44f9844f0972073430240e99796155403d8bcf028e193c7ab8e7d1af60194069805d05b210cc70084a904560ed420987a1178a031c1738bc9060e11fc3cc8f1d0cba10c45e681730ca622b47298f9516661c443ce8def1e0e00cc431821f0baa35a42b880e905621b844cd8fe504a1073647685030621062640687990f1e0cd42b480b5063a13ec14783a8828f1e8403d81470e222f1a0a4c0c7047d051e5e580d3179e01ec5bf8bcd028e1e84388807a828f2f2440681490bf2180c111855500820b9c2ee823d166629d40a38799034a141c15d89830dba1e7420883bd122a0294553809104ea11341fa807d043210040e584fb0c79051e40681490bf2180c11185eb0aaa0104173823d039a247416d84fb09f213a417d8747070222f433b85bd077e0ee4200809f08d6112a0a1c0c70a322f3203dc0d317922f2c03d8bc7101a0b9c2aa820906ee162c4c18083077902be212850880f71e8402e877f0cea2f3c0a389a901a62f2411e8e7d179638042ee84350312295423c8d690c0617e41cc84a70b922f3431782231bda0b9c020855500f6088c5e480c7060e144c59983ce80f735e44498b3306ea0f3c143898304fe01ec46c8273015e085421e814308c9062621a80d31cfa01746bd8189090910d60a387a1179e39f421a8ded1236034c02e898b086638041e6822b0cea18bc729852b08c6104c3278fd517923d5c5e58f951e0e093421883fd179a194c78e88630baa15c44df84d513361b841588505018e1e840a38471179e3d5c5e5805d1cfa034c5e4823d1faa193c70084351bda18bc48d898b08660f3411586751ca614ac23184131e0e09345e686531e3a218c2ea8b330efe1dbc18380a7097a1d9c4d5857b0fce14f47f282d08a0b35a47ea8d7901d236446c7898d028a05fc7f282d088e3034c5e48bc5060e39f421a8ded123601744c584331c020f341158675028e1e845e7862f1ca614ac23184130c9e3f547ab8bcb179a194c0b9873700a23c1c0bf824d1e3a218c2ea8fe505a111462ab8032886b2f2c02e82e7031210d406680d1179a088c0b282c4886b2f3c0a387a10312017452a8bcb1352129c1738bcd04462ccc1e7816505f22f2c020805d0efe00340d283810a26258c185805f11b21fac21a43cf863a1dfc2bc8655141a1ea44e287610af5062617380d31792177411e8bcb178a031c183849108fe06840d28bcd178a029c18380c70082088c0b98535077a100421280fd0b75051e0698e7d179611c40c482e500ba39f406984710cea38041e78bcb00ba11445e68223028e033428e41479796017473e87a1179e034c228847108f22f343298f1d0bf2180c33a8f6d1eae380428c8d7900ca0b6425484330456172439483b5028e35a444943cf9bda246c4c5862f0b9106266b48def1ca6017470083990c5e114c1e782468293177411e81bd082e14120a3cfd51f2a36446c781490e6605140a3855f065214ec1fe8fe50e863c1c2348aad03120e8223cc0d317960b945e485dd047a06f420b84191cfa01743328d79090a11e428ec1650bd514665e485dd047a0c1c0538491097a112413a89ab08321622283cbc9047a0aec21189828a0b17ac23c423f860e1c320b2c77f008215544c18165047e075c3b38b330fd6))) (q (ReplayFast.packedGroup 6 0x17c42cf840b00e6259a024c02f178e2f2c543804317921be45e78353094a20b45e280c7101e240c2e88b8f078a2f340458b330efe0b2c506837f09a618e41c686290be22574239840a808700bc5c78bcd01162ccc5e58a87178e1dfc165848b008624ec49c8937138a1c0417f831d179e17442528353010a23d400f86ce808700bc4de8bcb179a01745e38b33150e122c506837f00922dc405b85cb1036010c5c789bd0efe2ccc5438a551436276434386a3068223fc43689cb13de1aec1fb4043978a009c0214049811600bc5438bc700ba2ccc50684d317962f341bf8b8f0efe0b2c5e784a506a60cbc06481d303560a8c193817307ca21f4337862913b2318c024408b805e2f2c5b7816b179a02645e3809d011624ec49c89c5085e126418e8bc90bba11245e280d50d560cdc05480e9978e0ccc0d28bc700820b9c2aa8647066600cc48e84ef01a21d0402685a5060611bc22640d597962f3404c80e88117027404c8bc705ce2f34017816b150e03544e7812b0bf6050c24c8bc50d460a3c04540d5813a02645e38bcd005e2a1c5e5860b034e235c06a8099178e2f2c3058bcd033a0334068833281ab2f2440789fd0e6a2e4421786b713ba2f3c13487950322065a04ec099178e2f34017816b16de2a1c5e589bd10ea2684119881b1792271406589cf0bf626041a0877306ae0272065c60b07161aa45e280cb13b102665e6805d005e05ac5b78b33150e1dfc388874f161a1b643058125127224dc11889c7103610bc17f892717920f1c07d837504c625a45e783370a7202a43f3866310ca15ea049c02f1366295406a8a1b178e191c5b88bcb0aaa01041738567121619ac04989210e12310c1dd8357069e1a441818003088611b404c40e9802e2f3a051c8610a5a22d204ec73909c5022e27184fb1666176c3cc82ec80ff1fac099406b8a820dfc1a38047076e18f2024c6fb0d19011e20b83470679010e3058bc50cca0bac063823d05c20c1c23984bd014e17741138411051a1dac09482750b66040c07f80f90a8900ee30589850186241a017c043009200ec0178047178e191c5e640478bbe02745e4831900fe2aca021cbcb009203b401d802f094a017402185df0462049c5e44043978e0b9c02081a700d617d42bb8b330c8a1e4c4548bc9137222fc188860d10320014021403b979a00bc5e280eb00ba01240638bcb005e12945e4811501d22f1c173804106aa022c01d860d081a011c05184ff06a617044b785550859011e4518793094a22cc1a28046822b045430584050691045602b849e818b2f1c6f68342815726a414a409d8dde2ccc4398607126e0ba2037cbc502462f32017cbcf005e26d409d402f818a17740248793022a00bc5e288a9013a2ccc3938a8d0dde2f2c5e780ab179a03b449d8bc70b520104173823d09b200cc09d8157063a1ab410985ff130602a420f88bd009a241448e84e700be0c0c14786770a7e01bc51583b909c904ee5e580ab101a01740248115005e2f14454809d16661e4c3938937151a273c542893b178e0b9c06289c50bde0a8402f869f117a0b340e4411589a602760248bcb018a02ac5e382e7101a0ddc11e82cd082900be024805d17962f3c05580ed178e01041738b330f2602744d4802f0dde22a40a3829514aa1b04640828f022a129c32a87cd0af2248445b893b0aae1d843cd864b0fba05c410b8302805f03145e58049179e02ac5e68173013a26a418380ed178e2ccc3c9823d0bba12f4067802f114621fc2488303080204e6020855500660d3c1d3409d818a0c1c024805d17962f3c0558bcd01da2f1c0208b330f2608f42ee84bd014e26ac13881230dde22a4070857b0e3a126c3ea8115013a1c5449d893702761ab42b28a8505aa081432a83030b5205c410b4123860e2ccc3c9823d019e228c406823681572ccc0248793179e2f2c1d18bcd01da04e4546878309a603a4393848d139e02fc49d89370fca2714303812d09b617fc54286ad036a2f1411b803700ae1f2414c80ab0246211c25f84ef16ee18d209cc049111a01745998793029605dc0a58049179a031409c807082ef2f1437789011022204c32a87cd133a19a43d387508273012402e80c5047a22345e680ed01d20c1c5e789a9028e05cc3c9817710fe21ec05583a31666177425e80a709221cdc017827104ea04e4181805f0442001430787e70fd20c9418888770d2a08d44f489ed13d619544758ae7157905de5998793019f1774053873704e2126a038c30700ba1c44074888d166608f42ee80a704e201c4377890101c2063a038c30701da12f405389ab0bba08f4248876f02e608dc1818071019e165c2e1850082972f3402480090189051e377890114aa1b0440884a7130d04ee18384bd014e124413889ab025f126c31040c580922f240628bc70f4203a2084c4ad0aa217e418240e9914620243d886f30dea120c3e640c580ba01243d080c5178a2f2440486ef12022f3c3c98b330a460b5441e8330818b017402487a11796010406287a101462f3a062cbcd179203145e78b7f0f2620241278a75166622cc5cb8b8b059e12344e7841b0e1e1e743f2812d0d5a06d43e7863509de0b2419c40d383421492051c05d00921e4c5e488a310122f2c3b28b330fba03a45e680a3036e1434499867d0caa1a74573885910be0b7c23084068147) (q (ReplayFast.packedGroup 6 0x3342f482b9046200ac03589e7002e15042e1816711aa15cc11682a9016601f4090819e80d715041bf80d1019a17a415c860b0a6e01aa033c2e5178e069c1bb402b85562f0c00b8009179e1294091808f104a171c160806700560d32004cbcd057a0c2c5e18017001226cc3058bc910420314016829d0f121302092c2d712ce06e42f54123882e128a08ec2e50a8d045611287d0803f2f1c33a8e011bda007c73e86ef178a35ec6b488ad0481007e5e386751bda246c4c58e010c5e12ba00cc019003e008403640c596da2e44062411385ca13dc27d8347045e0a5c17c410b8616228c492410397862f2c5e68231002e19d45e382e31c2605bc2e1804b01021554338834706f618f207dc04b01f503fe2df85b901a903ee5e38209010103e65e48765115e1ae434c40eb8852218c0a7825681d32f6451083f1062903762e1834f12762f341af8401110a12ec25885d317b2144423381130929036e172849281ab12c43cf40cb97921d642be8698819306343bd82d2818b208444a40b1849a02c42f240b79af2188a058c4fd04ad02962e18e011bda184471e8bc7010a19d421385e101b636446c7898d0e66051419180250092394408b828b010a17544318f1c813f17541e5409d802e1c644c14099979a2f0c1308bca812f0a141778bc880df100c03740939462201202ac05502da11d2046c0171785022e5e58f070ca600a43944087845e24f417c4085829a380433a851e81030b945e3898306ed01ce5e68bc5097a0d64491830280e325dc5e5406791fa00ac1178067060500d60aa803480df38f439580dd0791019671e806506b60b643158e01178e37b433a86110b2501765e288ad158e35ec00b81068097170c0254055812e02c2024ce01018901163008329167a0652021c4310ae20ff44df8743030e11a42e2837d074100e67b684b2806b05443e24017802e2f341308bca805f01143414017805e00345e6801700aa0a045e38bcf0c8d005e5e58039178e0104173805d006a00340178017179e1a6c5e4806f150e0b3c49d848d0f2625044e78bcd166600cc1118043179600bc0068017179e1a6c5e6822313662dc4543805d006a1234167893b006600e44068bc900de22a45e3804105ce03b45998793063a1aac131898312c6073c482805f0c8a0a3c4dd88e480871f343c6876102e21a7c2bd8217130617f41894039801a00bc01a8017179e2f2434d8bcd06da2f1411b84db00e100d60068bc900122f3200bcbcd006a00340178a87002e0b3c49d848d139e2f2c2528bc9179a2ccc1b6848b048605cc3e6831d010900d63238bc6802f2f245e68009001b00bc5e5805d150e022c0068017127624e449b82b3179a28d45e78b71136602dc3808b63023a0f1c01a8bcb0116005c5e68937127200bc006893b05662f3c3808223146a26cc5438b7116c60f1c05b811d179208c42aa804105ce0174599877f0916271418e86ab04c60cdc4c184ef01520264502844d0b3e05942ad4035806a0cd418e86ab066e02a4074403597922f34111880d0bd6012449d82b3179e26cc5438b63078e1554019823100822ccc4a08035063a106404080a50bda271422680910ec210e4277857b02e2282c30e8584806b088c40685eb1792155417383331306144c01c8741009a1694185830300be00d404f853e802f2f2c006804105ce2ccc0178a87002e26cc05b8043101a01cc5e58043101a00bc00b89b3016e2f2411e8b71001a155402082e716662a1c2e580cb10362bd44c08799000224742f582db060e2f140498bcc80e72f3411182370bd6159c08589210e8a1e640d38af48093182c0ce4043805e005c4d980b7179208f45e5800d0aaa0104173805d16662a1c3bf8a0d0c16069c0ce8967019a03441858bcd01a60b1200bc08b179600342aa802f179e17041a986270086005c5e6404396662a1c50684a508760912006c08b00ba2ccc0178a8717962f1c3bf848b05962f34021800d127624e449b8231138a126451a831d00922dc405b83a30d5617cc5e4811d078e2e1c5c68263066e02a4043805d005e2f1c245800d138a2f2c599808b0efe2a1c1658043127601245e68939093202dc08e83370152098c49b88a7146a2dc42f98b8d170e0f1c5e486ab07460c7411882230c162ba4483857712ce0c2c33782af055a283c519808d00e61a4a043c0bf010e02641578a330cc2113c039409990fa19bc2bd830b0c11021e252840508ba0212039c4cb0a161f1c37e876706e609ca024cbcf0092035c26985fe801b010c5e6808b00ba2ccc5e5802f150e2f1c3bf82cb091604242558a0d160e2c441bf84d3006601245b889b3016e2f2408e823d0d46159c519800d10da229c512807302a20cdc17f87170e26142a039cbc906fe1dfc1d282fd008a062c3d387b7087e15ec1f083e307be0c2c3b38227084100365e485770bba08f408e822300e6003400980cd0832020405283bd089a0a94048808706ae1a445058a09089e19ba043c4d3179208f430584190b6a0dfc08481af0c7a021c1ef8309084501ce11e84d306fe182c111890712ce15cc185866f064e0a940b083c1058901265e784a506a6170420285f08087022c5998bcb005e2a1c5e3877f0596122c5c78043179220b440786f90eca240c5e28bcf0ba212941a98049127608c44e280d7063a1b0c4b789c90c6e) (ReplayFast.packedGroup 6 0xc02140fb80060b4207cc00302e903260018408817f000c09b409b8006094204ac00308d1020e001871e80fb000c2d5407580061e82039c0030e8d01c600181c080db000c38d406780061a8202ac0030b59013e1fc809b051501362ea88631e3900e65e18aff15ea1e642ed402b8bf20bd2014c15d178d0026247898312c5000e5e1800312ee2f2a001cbcb000600245e1800d150e2f3407c893b005200cc59982ca805300240898bc5046200345e180c3179a088c07c8937127224ec04084bd150e031c009831f0052170c5e1811700aa2f242ce8a3108f900a6212876b179225f423e830b00e5004e5e284c503460d42007c2e50462170c02a81e1012900365e182e50075000e0068bcd00062f245e18bcb001e02440418277002627544e2832106a204f2009c00917862f345e58223001e020c0408a8716662832007cbc3022608c42e187df178e003c08985c304622f0c172825902e200340018bc91272004c0018bc913aa2f345e58bc30226170c11882e504b2059c006831d06a204f2009c9c50676233a007c009150e2ccc506400d97962f0c172803a80072f3400481131786003417289b3179600ec39f85c3022e08c4200804d00062f0c0898047166624ec0048a871419000e5e18113008e1cfc2e1811717961004172803b0462013c04e8ded00060c84009800f022a01d40b3808704fa231c05f8d69001226cc00680991e0e3d5c73e81131c7a00ac70083911236262c31583b5020618bc257824d07aa100c0488bc3179600a41f685c3022e1cfc145857502123e541188a3b0942159c07e8937138a3c746c780b504ee218c7b680391ca613ac3b783c3166626fc6bc874907ce0dac7ea838700da180c2af400380122f0c5e581130462170c172803b0e7e045c200804f013a37b42f580c9006e23ec00185571281000e00489b3001a02645e58f1d1786159c49b84a1094a28ec08980470e7e170c08b840105ca00ac01d828b0aea04247ca81031cfa00cc31e83030282000c0338113001a00245e1873f0b86045c181800306ae05047ab828b1cfa38f40158e010722246c4c5862b076a26cc04c8f07155a17945e5802907da0b9401d85751f2a08c4081864f0c5e02d42188d69095e2a5443185d509ae26fc1f3807104b204440b884f1084a233c7fa8d791ca60bdc1cb86e307de22ac036406796661d247ea823f1af235a403e8ff51fee143c27885150612019c47840c99786044c1728bcb00761cfc2e181170802013c09082f8809b01345e180830192268a026c0fb17de159c49d804f009a0b942e1800f09b60454116808704ca03c4240404d92c60be402687ed0066155c4a040fb80122f0c1728bcb007602fc49d80f9950e0b1a064cbc305ca03342d2847f04ce154a05fc11317860b945e5803b0e7e170c08b840104621edc01e8a8716661fb4165803280fb3d5c71e8e010722246c4c5862b076a3c1c78e8aad0bca2f0c5e5802907da3db429983fd0c5e12bc43180390baa26fc7ba856f03fe0ac403686df05ee1bac729823b115e25d2038ca9513662f0c04888e107fe2d541ae406d8d7e14c42c685c51ff2153c29083a080cf180c243404f979600245e183470f7218f2023cbcb05ca2f1c1bb880d005a012c2aa81a5091e01f201dcbc30f321dfc1bb402b97962f0c01d8bcc801b011c543800917962f0c00687810f120264377894310422e444d985f316ca00aa023cbc9179a2f2c5e1800d0077088c02d812100ee24244b78179045900ae44587890dde107405f857f0c69003600688210f2600ac09e402d81f62f1a015ca8700122f3408985c31786045c00682310dde083c45482e50f262f2c5e182cf091a1d945998941127600cc3ee806d0f4a27042fe400d80122f34454811317861e4c1728bcb0dde26cc2e18bc90452045c39f8401150e1074167848d139e250449d8937006618f4261806d06ae0d4c1a38003007a1edc51d8249149a04840408931053204fc40340098c1600240068bc3036603b439e802b17950036305800904622f0c0e880d1019a17a41954009801208c4305803b17860b9402382d3037606e404c800d005a03242438bcd179610442e184d3058a2ccc0274047807600242e18bc301320034172823109a603440668bcd008e02240788bcb00aa0a92023c5c3010e088c5e540098f2600245e488a31042130201dcbc30076019c5e5403b80762f0c038403b97962f0c09182e514ee08c40048bc9096e2e4430584d316661dfc1f583f306c6011c01d8125178a168c5e48bc5115e0b943b2811304622db44d98b9103ca049c07c88a710de07b446f825d0d21049e5e48bc5115e0b943b2823116da2e4432080f903ca1ae40f6886f0416097430f83f50cd21342091c0090b1e2f2208ec0f104b101ae1a3863c801300245e1401188022592004c60b1796002426e84df0bd60484483811d00561cf2004cbcb00d6048c5e780090c160054008841707110026090860b120e002408e41238c161322035c0ed179601ac06680d10c16105c1c4406b818e0b94118860b105201aa090c0cd0421044e00b8bc2818b2f2c24b82a481670d2c32c406b80d6049203ecbcb0b86005c089873f022e1d72004c0090e79013e1728231002e020c04a80150616269c2d9826f009e2f242008765088a11042d787d480d72f341bf860b01a2)))) (q (q (ReplayFast.packedGroup 6 0x1e01189af0c9e05640ab8f1d179a1d945998bc31faa00bc7008007178a35e445782d90952044c28682310dd229540c28e3d1fca040c1728099145603843158f9517963c1c0458a39146635a473e83b50ca600b401d8aad099a24c40ec865b020e218c214836707fa048c0c389bf09ae17540d48f5705621acc244400797962f345e1811300fa00bc7008e3d00160e4478e87651666040c063802d001a00846f6891b0c5e2284201829f07920fa422a80270046044c71e8e01020637b448d88a1080605640a881571786007c1e98e7d0106061400340279e0e2ab404c8023178604f47f286531faa193c4318429004e059c0958f570baa03ec0a4817e804f008c08982291786170c398813d080202644d78159063a055c24782c511f60a3c05a802680fb00bc7008023179a2f0c0898e3d0722194c7ea864f063a3c743b28b331ca20bcc73e810305ca08c404c80c7001a3e540108ded123618bc4508403053e0f4c30d812707920fec7838863085210ac1fe807d1eae023c24e848f0206044c71e861b01323e545e18bcd0ca63f5478e8f0710c610a421583fd00fa3d5c0478111094a0d4c47a870680fb3c7478388631f2a3f940118fd5013e03ec26b8ff51fee26fc5708517030e1ac43a68025012a0ac430a85a110a900be18e8bcd178602cc1798231005e036c5e581b1035a0b12017c0b3046201f4286808d0b861b0c01189af1736056418e8157179a1d945e18bc5115e1ba452a8185016a1a641eb82b509e60a3c51c8a331796025c0ef82530f961efc3c0805b04b604fc0a18311001e059c04480cb091e1004583802f0f6d02ce18e8bcd17862f2c02d896f0f0a0b1203ec08d0d86008c4d78b9b179a1d945e1813b1146207c179885704520a1405980c10de601f2059c6e705ca02ca04ec13302fd008600b85c304620b94104802d013a23643f587dd0616228c23f4009979a2f0c3888bcb1016155c0148bc702260024025848e80132ccc5e1880b11de155c3888765022600845e582231666276c02f880b17861c445e5855700522f1c089804b001100865e58029178e08c41728bc5018612f406388c505f20e4c1b0805102d200840e587dd0fb60854056830b1462017c12d86030b620dba028cbcb08020f641d68051067e0c0a039c023025a2f3400089c517862f2c020857905ca00e4400894f02d2058c14785570bd628444af80730cbd02f67ab8bc302de04aa05dc1090b860a4c0a0819b028502a607b811c81072f140a4807d800a056a039c93b04d6123a036c52f0e4d019e5e48e530b99018e728806080af2f2472981030c3615d412b4023978625dc5e5402182d2085a008c15b0009001e4518975032a0404188400580222f3405d8bcb07ba01cc0a68bcf000a17741af802100ae1e4c003802117962f1c0208bcd06be17741ee8073029a2f3c25f84b5097a2f140318021179a12ec2588bcb178e0f7403980670046038c0194067822600845e382f104520432031c3690bee15545e583dd0c760eac14780ab145626dc226400787b60f64599805f000e2f1c4d48138800f001c1af85dd014e247c031844a800f2f14454824b00ce02a42fb861f0326285c5078311000e08340f5813080cf112c05e806393121162030c2570206186a02bc0210f022f2a011cbcb00820a0c13e8a3f144215641d540218f122f341af801117960f7403981130452170c019854b0aa2008c546802100da12f451b80c307b2046402b82c5022a0584141827d01be03a2010c0bb00e600440108bc500c21e24545802280c3271418e8bcb179a00cc2a8854b0226170c3c4835f07ba08a45468aeb00da01842ee81130452170c033806d010615442a58bcd06be0f7414784a11456252c25f85e702320f6451f805f1152096c3ea84ed0ece1d94148837880c323ec1628115050609f406e80d507b60f6408c856d00c60182011cbcd0066155c48740218f122f340088073029a2f3c019845b0aae2a344874011829a2f3c1148011136e17742e1807c80232f340b28bcb00e603141cd8073017603145e6821d15da2f2c0028021004612fc00884bd00be2f143a888a902b9059609c8bc682bb076c43e40c5979a146c01940bb80e605345e78bcd0042008c0ae80c5179a2f2c1ee89b713521774362839b0176146c31e40c5818a2f340108023144e0a3c152415d80e62ccc5e6879308a22be2039cbcd1276265c59987930e4e24ec5e68bcb0452265c0ae8b330b861e4c1a782ed125e043c039415d87022f2a0a6c15d011e171c0a68bca82c32a3453a816708e905762528bca82b7044c17282290b9d053e5e28d7b115a086a008cbcd06fe0042055ca3b092e02aa06ec0230042037209ccbcb07ba04e20a6c0231321052e301856b061d044617280171049025604a811081a70b8c069407b80f62f2a004c0410011051e3188bc2816f02dc5e14087802e021a080c9570201009e0138bc48007000c267414580060ada0a1c0171345050600b88d4827f005c364413d802e1cfa09dc6ff178504de00b882a8257005c4634129802e38f418d835a80df38f403741278c56056c144411b9af60212070c11b0eca2ccc070898e8237229408d876516661e4c1ce87dd10620bf412a87aa824b14a402141079c02224c08341238e8602542e2811182220e8200bc01717850446001837c8087) (q (ReplayFast.packedGroup 6 0x2c0a98a8b054e283416d893b03f607f44b2401380122f3406c8002801b000c5e6814b16662f0c00b8001005a001c17280090006251c0f881f300762f343b280bb12ca24ec57a8a8b15120364457800a80132f0c5e68003001206b41a84009802e2f0c1728001007600b45e68003000e2ccc00d80ed128e155c004805b12de005c007823105ca0c3416e8603017600340e1810f11d20d3c0ee80ae80132f140048bc3002e000401680070036228c5e6800300b608c43b2801300e1006e5e68bc30006016c000801705ca00ec0168231000e1d9459980db178a22bc004807100272f0c172803b1666180c4a380bb0aae002c190800d891e01ac03b400b85fa1c941d24009926e2a2457a4001800602640038bcd16661c445e38199000200240c1815501b201ca004cbc3000203340018711178e06640208a75000e2ccc19a85a912be0e540f18587139e0a9a000c0030e222f1c0cc8bc30082001c5e68b33000224ec49c8937138a09e42ab895f072a078c1d9817d0c060022000c711178629d45998001178e2f0c17281630071000603b8001130100265e380410332257c0f381e9040e03d401581d5179a002c4b280ff05261004044814280072f34001837b002e2f0c004871117860b9401d8bcd00060e0449d80070eca2ccc32a8557001a22bc01a857915e9003600b800f178a031c25e80c307260b14087834f084a0c0c03f801e80132f1c02580808007005c1188bc305ca001c5e687651666170c111803b001200b400186550aae00cc31e800d06a600f47ab87b7004e059c27885eb1fea004c00b8bc316662f3417282310b8600ec04c8009005a000c013816f02e20a3c00d8f1d000e022c7838fd51fca3e54329876500461f8c3f587f902662f146bc88af006a20040328183155a0a9c2f28e7d008635a405240138af620ec00f400d80062f0c00b82e5007600240168fd50b86380471e8231179a1d9459987ed1ca200a4301800d01a200846f6891b00262f0c003801705ca00ec59986550aae18f41a98bcd1e3a022c78381090462194c47d84a1005e05fc428855e805f3c7400b85c317860b9411887ed1ca23f947ab8017053638f41c888b90e562ab42f280991f2a008c317806110c603242ea8f6d0c9e03ea014c0171c7a38041c8829b0b862f0c17282310fda394445c800300761d945998099001200b42668fd51fca2f341118f950ca63c740118145151a136c57e85eb0aae2c440108a311e0e022c31e80451bda0d4c270891b1eae262c3f9872b0c5e11ec556806101620492013c03d0eca096405480fd003e1fac099852700f1007e2bd87dd0fb60c2c08f401393161fca006c2e5002e003c18181c306e1000e00b8bc305ca00ec3b28b330132002401684cd1faa3f945e682230b8638f470083911f2a08c43298f1d00460f7405d83e30c06176414d87ed028a000c02a8e51151a136c7ab841911722bf416285eb16220c640108a311e0e022c0228ded0fba20c448d87a50a7a262c3f9872b155a179402185d510c6007c53c8e7d02be1f4a003cf1d179a1d94599802317860c740038f6d022638f4172823101323e540068fd50b863f945e58653005a00ec01b8023022600345e182e5000e3f545e5803b179a088c01686531fca170c04c8231020638f44da8f6d063a3c743b28b330c0602ec783808b004e37b448d835b005224ec2478381105e28340b381c304be003c5358d69025602441a7839f086e3d5c181862b005e0244111823105ca0c74484801300a6131c10181f503ba0b6c0738078805f3804317806f155a179407c85d510c612bc0a782031cf900a65e18bcb179a180c05d8223063a00a41a8890902ce131c0fc81f712c900a65998765179a044c00680071796088c0138ded0c063db478e802f1cfa185c166800d1786044c5e58bcd01760b9401d8223005a170c18e8765166600a43f5803113b6017c3448965001e25bc1628167098e050423a826d01ca05ec0c0856c80632f341118bc5097a00c40998393001e042c097402f9c7a246c1ad8bc305ca00ec1cc862b071e00b40458f070c0602ec11186531fca170c7ea8099063a2ccc1da8aad007e246c1ad83990c560ed45568fe5004626d45e1828f094a3d5c2f280f90baa00bc3748a2b0e3a35e4042804c807f1edc47d803d001e021c01f80a3179500fe0478089007e3d5c0bf87eb1ad202fc2bd805c807f3e54329854d07fa2f0c04780891eae179407c868b0baa26fc4318187010a048c04e8d78806f05140388a8d00b6034401b838115fa380404980211462155c1c8805f1bda24c43ee88311e0e022c06b8033123608ec3f58f57131614ec31583fd007e0f8c29e83230fda048c72881870fe61cac050403f9c7a0e443158f070b8602647ca823117860b9408187b7075a139c270814104b2048c07e818700f218bc4df859b0646100c0378063096500be08d8862805315ec3ee8bc50062042a013cbc30c0602ec172803b005a08c418e813502de01042aa89830112075c3f5802712761edc01980f104020082013c13702de2f0c02082e50aaa075c05c80ad046204d404486030b8601b431f847500d20d3c082895b01e600fc51081470af62912006c71117860c745e68bcb04460202005cbcd00b600a40e382f906c20f42003c00717361d945e182e511322a74405803b1795) (ReplayFast.packedGroup 4 0x123c61e835301a63d5c02485e504ae14a407c400d800e3f545e5800117922f0c2e18117080215d40018e01000a35e416c87051ca638f43f9872b01de0fa478383ed0ca602647ca8fe500ce0f542a683fd001a24ec78e886308521a2c04d89bf1336061c7ba81230baa05fc7ab803d06a612941d7400d9c7a000c0028d7905b2000403380071faa2f245e180470aea38043828e530fe61cac07783e91e0e0fb404c8fe5166628340df8f571e3a0934431809f01f1002e52a802313522f2c5e186ef01562894004893b065900260088bc2800b00045e48307046200243c98bcd16662f0c2ee80a7029216dc00286ef10fe033a004cf1d179a00040018e0101de2f245e18e7d002e0b941188099060e38f433281290bf2180c02c83b507d211542ee80a70bae12f40a484f50922013c2db88b5003a3d5c0048bcd000208c45e480a70bba0c1c5e181490b6e0d7c24884f5097a048417280c708fe1e64599871110160bb45e3855711de24ec028851280133f540bf8fe51e0e2ab42f280fb0baa218c1cc806680072f340008bc917862f2c02d812112de000a003c00117922f0c18f804680071e141a8400197962f0c1728231002e000c00480cd0002170c15f8171001a004c0168bcd00b60054085803b001e2ccc48a840111962ccc00389470eca))) (q (ReplayFast.packedGroup 3 0x2647f28b330046001c0238fd506ea0a1c0048bc300022f242e18117000a2f140018b33008e0dd41438103179608a41728019080215d47008d7905b21c147298e3d0fe61cac07783e91e0e0fb432980991f2a3f94011864f1ad202dc449825707aa002c5e180eb1e39002e215800b1cfa009422b8e7d1796194c7838e3d00463c7415881ef09ae026c2d0899b017a37b437140099eda04843fc800d1cfa22a43778f1d00122ab401e800f1e0e00045e48575000638040028d7905b21c147298e3d0fe61cac55680071faa03bc1f483ed1796194c04c8fe5178612947ab85e501f2175443180571ad2224a007c7b700f6) (q (ReplayFast.packedGroup 1 0x2f0c001877f008d000e5e5800117922f0c2e18117045200145e282e5003210042ba80031c0235e416c87051ca638f43f9872b01de0fa478383ed0ca6) (ReplayFast.packedGroup 0 0xea044c5e680011792))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008005000000080001000000000080060008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008005000000080001000000000080060008000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008005000000080001000000000080060008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 102, 115, 156, 175, 204, 206, 219, 231, 235, 250] 0x400088008005000000080001000000000080060008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
    exact (j8.mp hpred)
