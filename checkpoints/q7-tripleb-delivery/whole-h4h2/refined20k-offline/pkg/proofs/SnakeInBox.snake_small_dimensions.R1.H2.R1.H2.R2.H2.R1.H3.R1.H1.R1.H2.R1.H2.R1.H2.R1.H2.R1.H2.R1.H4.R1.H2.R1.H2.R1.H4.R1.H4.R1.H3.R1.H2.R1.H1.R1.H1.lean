import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c436831) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62b45588b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1762cc5583b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844f89d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xc658523e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ba2744d895) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc53837) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xd55a3246)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc32855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1161f7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644a889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1d239c728e3)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de33c5786f)) (.fork (leaf 0x15629451883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xcdd94242)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3585b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x73066)) (.fork (leaf 0x1822c457831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17e2844f88f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x11d88a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc5a839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xdc5b1360)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45582d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1de39c678c7)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15226444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844e899) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc9d8c240)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c69857)) (.fork (leaf 0x1021e434839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x85)) (.fork (leaf 0x1822c4578ad) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea19431825) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xd8daa248)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba35462855)) (.fork (leaf 0xf21dc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x17627c4e89b) (leaf 0x138840))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2e45b837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xd1d9c244)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x104a07) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xdf5b736c)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2644b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822f45d89d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x18628c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc59893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1c22844f899) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc7d8830e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023fc778df)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb7d68236)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x20238440861)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x124818)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21dc39867) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5582f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239464869)) (.fork (leaf 0x1b22e44c889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023846f8d1)) (.fork (leaf 0x19a2744688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xee19c1b827)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023c4768d1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x122814)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b454831) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b899) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722c454889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xdd5b3364)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227448821) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x5702e)) (.fork (leaf 0x1822c4578a9) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239462865)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xdb5af24a)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11a804)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2e45b897) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x123816)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459833) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xc4581300)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f22e45a839) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2b45582b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xe05b9370)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2744a815) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646a899)) (.fork (leaf 0x14624c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4e821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758723e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0x10114b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ba2844e895) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb6d66234)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ee2dc53897) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141852))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xd5da4346)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 10 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d432855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622bc558a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1722844c889) (leaf 0x1378be))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2444688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778b1)) (.fork (leaf 0x16629c51883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xced96242)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc48831) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822e45b899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722a452889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xdcdb2362)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c234466891)) (.fork (leaf 0x1e61cc29833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822f45689d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1922a444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722d459895) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1822844e891) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xcad8e240)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x87)) (.fork (leaf 0x1e22c4578ad) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xbbd702de)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023f44087d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x142854))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xd9dac248)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762744d893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb2d5e2ba)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xd259d338)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f2fc)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f22e45a899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xdfdb836e)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 4 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23746689d)) (.fork (leaf 0x15224444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120810)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd7da8248)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba35469855)) (.fork (leaf 0xf21dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622bc5382f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb0d5a2b2)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023846c8d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xd0d9a244)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c456891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11e80c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xdedb624c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1422741081d)) (.fork (leaf 0x1722d452895) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844e821) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x121892)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x6a054)) (.fork (leaf 0x1622bc54831) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e2844f897) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xbdd742e6)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc5a899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xdbdb035e)) (leaf 0x1be33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15e29c4782f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63bc758cb)) (.fork (leaf 0x17627c4d81b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb4d62234)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xd45a1246)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043e879) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x19222424809)) (.fork (leaf 0x1762d459893) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11f80e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a875)) (.fork (leaf 0x1762b45588b) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xe0dba372)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c66851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235464859)) (.fork (leaf 0x18622c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1341680d)) (.fork (leaf 0x16a2cc51833) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xc6d8623e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc33837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb6565234)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd5da4246)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ea1d439855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1da3ac728e3)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13a2444688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x15a29416825)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023c4778d1)) (.fork (leaf 0x15629c51883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xce595242)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c457891) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1be2fc5089f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xbf57723a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622a452889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xdcdb224a)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2944682d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822f45a89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19226444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1422744c821) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xca58d240)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e42c839) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7)) (.fork (leaf 0x1622bc56891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xba56d236)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xd95ab248)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63b4758ab)) (.fork (leaf 0x13e2744d81b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb255d2b8)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722dc53897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xd1d9c336)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43a83d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xc357f23c)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239c63867)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722d454839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xdfdb824c)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234467891)) (.fork (leaf 0x1e61d439833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x13224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1822844f891) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc8589310)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb8569236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd219c32863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x124898)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235469855)) (.fork (leaf 0xf21dc39857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1f63cc758e3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023846e8d9)) (.fork (leaf 0x13a2344580d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4748d1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x122894)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c456891) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13c848))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xc157b2f4)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16626c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22c454889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12681c)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422644b889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x17a2d44e83d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c237c6789f)) (.fork (leaf 0x15623445883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844e821) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x121812)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578a9) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4b88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xbd5732e4)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ca31452865)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xdbdb024a)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4d88b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb4561234)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbe15c27847)) (.fork (leaf 0x1722dc4b837) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x123896)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429843) (leaf 0x15222414809)) (.fork (leaf 0x1762d4598a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xc4d82302)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c63867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2ec5583b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x146685286))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xe0dba24c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2644b893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23646a859)) (.fork (leaf 0x18624c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844f899) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758730c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b235c63857)) (.fork (leaf 0xee19c2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11b806)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1b23542c855)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1de3ac738e3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x116a2b)) (.fork (leaf 0x15a2744688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xde19c17827)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1662ac51883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xcf597242)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c457831) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17e27c4d88f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625c49883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xdd5b324a)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16e27c4b817) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17a2d45689d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x11e23445883) (leaf 0x130830))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844e891) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xcb58f240)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x5602c)) (.fork (leaf 0x1622bc56831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xbc5712e0)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12589a)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2bc5582f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x20230440841)) (.fork (leaf 0x1722dc53837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xd2d9e33a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b859)) (.fork (leaf 0x1021fc3785f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xc3d802fe)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de39c53867)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722d44c839) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xe05b924c)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61dc39833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19224444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844e899) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120890)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021e43a839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x5)) (.fork (leaf 0x1622bc568a9) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xb956b236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc33863)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xd85a9248)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21dc33857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2c45782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2744d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb155b2b4)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x140850))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xd159b244)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c23646b859)) (.fork (leaf 0x102a03) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11620c05803)) (.fork (leaf 0x1622b448831) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11e88c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a839) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xdf5b724c)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be35c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xcd593242)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6d05a)) (.fork (leaf 0x1822c457891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1be2844f897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11d80a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xdc5b124a)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc2b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2fc5782f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1422744d895) (leaf 0x139842))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb5563234)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d639471863)) (.fork (leaf 0x19e27c4888f) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2dc598a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2d452825) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd4da2246)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0x12622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e891) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11f88e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144858))) (.fork (.fork (leaf 0x108a0f) (leaf 0x12781e)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xac455c82b287072574595895a87033a3c1cd8e9086ff1f1458a87c286fb21d4536437b9dd207e4775437789920daa1bac6930d22075a1b0c82506c10dc651a8a4a86df15bc575857086d71c9c298856e86cb17dc4b143619046075a09ac13514b10d7e08f814903b50d5e3fe87ff14d90d462a68aeb0a950d3e52b861915f2185a195c7ef162a1fb2193c75913da237a192c38b157a0e320b7c16f03ad0c5652b870f0bfe295c25a89750c310c4e52c80cb07d604aa187c0cb07090bf634089f113ad0bee17082dd03b104be0978a5885ef1bac17ac8010ff6076a177c86510d2076a142c819103a075a0beca5d106e05f441d4271850a0a040ea426f84de09c40ec42eb9e163c6a124c2491a950b9e1248d4885cb09246a342c784923512162c2491a8507be0f78c5e857f07bc62e42af83de316a155c1ef18b10a9e0f78c56842b0854628429b842a313a148c21518990a2e10a8c4a851308546244219843230ca143c219186109fe10c8c2e84db08646164269843230aa133c00b1845097e11e8bd284bb08f45e84259847a2f3a12bc23d1799095605c8bb0844308845d0425384422e7a112c2251725090e1128b90842f2e0c121821716e909461218b70849f29543ba404594a60112125c29103a9013e02781d4849334fc0008d40848f205440b8a6c825704ac52c422b919e23440eb421f94ae187c56c861c843b2ea42828baa80e301c452d4219984e07846144215988a311c068ca5b01a22982109cc35154630da108cc6118c603d607a810114ae17e452c41ef98a607bc62a40bb982a304c54e8bea812f025c5ff400b8016303c5ff820b0016086c11e8c0f01762f0c5e98be3001608f405c8c0f017630445fb8bf917d62f7c5e882471781082e54c8bd681772ffc5dc8a8d1775002e12480bb047a2f5410d8bc704562edc1108ba70426084410a8219043a082c0058f191e2e2cda005c00b1689082e1058b52843b08745ae421984322daa10ac21516f508461088b8a8427087c5cc40bb847a086c05c8221044a2f9c5f48bd717a62f0c5e28bbb17662e845c9824b042e084c5b98b7516de2d8c05d8b6084972e0c2b28b7e849308f410d80b917f62ff45f5824517c62f4c5e2824797622ea45448baa848b2fac5498bd68487090c5af81dd16c1090e1098b62847b2f240f38bca843702e41158bb4817308f4121821b042e084c5c28b8716fe2dcc5ba8b6f16c602e45b04243844a2e5211ec221174508ae1158225043e2e5a115c221174908965c68003171d08865cd81df1739087e108821b1711084610a821116f1085610c821516d1086610e821916b5087610e821f1e2e3c5459a421f80162d0a10ec20b16a1086e108821716ed084610a821116cd085610c821516b1086610c821b1e2a3c4c599421b80162d0210cc20b169d085e108821316c9084610a821116ad085610a82171e263c44598421780162cfa10ac20b1699084e1088b55042608547878f0d165908560058b3a8427082c5a442118422084c7888f0f165d084e0058b3c84232d2c105ca53168d002e5278b388013002456b800a840f002456a800a83f30024569800a83ef0024568800a83e70024564800a800f002455b800a800b001453e800683df001453d800683cf001453c80068007001453b80068003000453a800283c30004539800283bf0004538800283bb0004537800283b729545288a6883b3294c5278a6683af294452a8a6483ab293c5298a6283a7291400541d19482002a0e7ca2b00150676513800a8337289400541979446002a0c9c9ad001506364d1800a830b1e2c00341838f12001a0c0c787000d05fe3c2800682fb1e0c003417b8f02001a0bcc77f000d05de3be800682e31dec003416f8e82000a0b6c73b000505ae39b800a82bb1ccc00541598bda001a0abc5eb000d05562f48006829b179c00341498bca001a0a2c5df000d050e2ee80068253176c00341278b4e000a092c5a50005048e2cf8002824314a4003411f8a4a001a08ec523000d046629080068223147c00341098a3a001a071c51b000d038628c800681bf13ac00140dd89ce000a06dc4e50005036626f800681af137400340d589b2001a069c4d7000d033e26a8006819b127c00140c38936000a05dc499000502e624b80028167001c24a8004815b001c24980048157001c24880048153001c2478004814f001c2468004814b001c24580048147000c24480008143000c2438000813f000c24280008137000c24180008133000c23f8000812b002423e800a8127114c004408588a20022041c221000901fe10f800480fb086c002407b842e001203cc215000901de109800480eb0844002407383be0002032c1dd0001018e0ed800080c3075c000405f83aa000202ec1d10011016e0e7800880b30384002405781be001202ac0dd0009014e06d800480a3035c002404f81560002026c0a90001012e053800080930294000404380ee001201fc075000900e60398004806f017c000403580ba0002019c059000100b602b80008057014c0024029809e0012013c04d000900960258004804700a40004021804e000200fc025000100760028021000d006e002801d000d0066002801b000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3afc2678eb485cf0f4476442e585ca134472242e58772394a163c2c709a2390a163c3b91ca10abe15784d11c7d0abe1dc8e4c85570aac15784b91ad10abe26a8d768557134c6c2429185220aac25c8d66855713546ba429189a6360a145c28b052212e46b2429189aa35ca145c4d31b0109b6136828b0972358a145c4d51ae109b62698d7e8493092413684ed1a5d09b60038d3c84af0b9c12b84ed1a59095e0038d3a84a70b9412984ed1a55094e0038d3884a30b1c12884ed1a5109460038d368487090c1578081187a0a42121c21118d1087610e82ab051609b461d421d8422319a0e5c25703960874129824304a2135a245c3890846075c262848a815f078407d80c5015d115e6ff8e0108ae139a29fc1e1066a02d4057449d94ae194c24e453b83ba122a1b8c1e101f2031c057400980120dc229cc1df073914d660a8585182511ee1698abd05a9116e1f780090646116c23d452b85ae2a2c16845298a9e2b942aa45278e6200244cf88a3149514963238a58870b0e1453045238c922962156c2ad14b911d60008744840f081c23a4305860a297a290c1e70a55147e41e8a5c8a3b20e452e41e38002078a28dc83b14b9138600184e0865b078405742b5856a29720f9c1f306590ace1598a5c826304c452c4223800a088a28cc38714c10e3e1c78a60871b0e34530438b87162982096c12d14b1046e08d8a56822b045452b4117822e295a28bc1e10b51062e0c58a5a8313062452d418f831e296a277c61714ad127e30f8a5684ff186452b4259840e28fa112c1df09dd082e004847a810309fc0408c1d1826161460a4081893e09645ff820b04b22ffc24f8081044a2fc45ec825703960874129824309ae09445b68a8116dd082e5f58bef04160892040c08117ad100e6ff84031c01044e0898a568a2b29842238a6101960912288c70d0a061542287cc970cae326219dc33b03a91176004845d08f5142e43e888514d9135e26b8b8084b3096460344cd899a3b7a284c4cd1db9127e12c8c08843b08745d641cb893e2ef2037ca5b00de072c0c343f58c8a29621f0c3f507c229aa139cdaf04e636c227dcdff10d6380227ac66502b6076c278c00503b113b669281c51a4513ae67c8cdd19a913a66d788031b61139e43f8a6c89cb032c1c644e394b6111c034818689bf25bc24c44dd94ba09e418582b489370bd424d81da826704cc52c44db93d6279c53644d990ce218c53644a1888e061a18cca5f060e0c64182444f87e603a41df43898bf618040eb41c5838a296a17cc0cf01ae1f0a133c2f910d6297212ec60d0c1e075a12ac38914c109161fc844e847b0774250421b8c12180c0eb42198f2225b43e642158d522bc4352421393de07be2da86a0817325b445f8452812f0b7c16d8a6a8017084c26c81ef042a0884621821904ba095400580b9043608f46118c13184a091404b8bd7182a14fc5d5409797622f1404b8bd7182a15645dd409797a62f045e88be517ee025c605425584aa2f7c13380bb17e5097613380bb04ba2fdc606800b184913661088c6c8427320463f84d918de084c63844d9844230fc14d82bf050f08446354221850e136412c8c0d044209745fc44d9984209646038bff183e305454f8c1284b308845fa8bf3048a089610b8bda8443085c12a8be0842f096426c84db0442089426b821689b708745d744d9893e2efa26bcb7d09962dfa003cd31000e34ca26acd6b000a35b2269cd790f2a35ea268ce39114a38ea267ceb112ee3aca266cedb13fa3b62263cefb040e3bf212fcf0300123c1212ec25517ca097c24f821b1785095612e84c7043a0952263c49f178112e66af8a61041e35720c3c18714b512ae4f785bd0d4112960608139026500ee52c813d007604ba24fcbb900e22eea24ec4af0c41126e3a987cc83d7000411681eb03c512664af8b1912b1125e27e86aa892b16f435344939016076a248c8b9091f25bc4ae447794ba14044448476891b060c0bd88e0891714bc25384a0891315742a84487914e1dda242c52d0a5e075a241c791090325b44ae447f89fe077c4108507073911f64f886a288f33a3c1cf8e9081b32964323814301b2076a23bca5d08c62c7441e447391c62c34472447184ee1bb41ab4463906a29720a1ca590822050c32342778de21bd417a427584ee09d40ec445980d2076222bcdff1c020f044438a5c88ab275458e89dc84970a3412541918322296a229c95915fe2582228c2cd00f20b4a227c20d0709110645d88bd03ad10d62b980e3086715fc0ed442f8192061a211c79b0f3a075a1ccc3970732076220ec34d069607521e6c3c5079a29aa042c0050126021411140e38ae6038c2b74419906e297219bc421066e105a20ac8831112076a208c64314b1103e5308201072e10361c78aa70711102e10082ed059d101e2cd859d14d91016336866b14d9100e43c887303b50dd6393837488032a9409843ff8f2e1f121f6cc9d19650f96570857887b320fc52e411f823e04742a543d794b204d4553812e87a33b140fb8ec6878337fc1718e00877b374c6f343bb8bee265c3c883828773391c0f98e48875f265c4b143ad9dca0eb21bac70f0a6228ec2ff83750e0d0dee1bd8eee875b0dec77642b1856229721d4c57515be15da1cac39514ad0e9e45284c906dd0e7629684ee872b055c0a686168563)) (q (ReplayFast.packedGroup 6 0x296406587f50fee132c1fd812a8d831c4c38c83568d7f07b435c46bd932e13243f6417b8f8e05ec3e245c194b2010452c83f9019603f409545ad83ae086c2e085ac8d771c5c2d8861a82931a840a486a48c731c5c31c46b9840a078a1fac14507e9193617a864d03b5015e1c2838d0402015c0ec46b785ea076c3aa87cc8ce319c43e646b5887a105a359c64f03b51ac6119822d0d0d1abe7418e96829f325c0a78c98884f109c10346ad9bbe08766f98e08842f1a8c57786a48177085c05d821c8cd3325c3348c988d53254c4a689d68d3b3a3c4958e908d27325c0a08c988d1b37fc1798e008c7b200431e45ad845616b208eca5d023a140423e44b3992e199464c4415900212ca090c8cf0d1904466ff84151c01038608880e10a350476090811d0a351a4645c875912da18c2347c20907091a363a684748d170fec52c4689847608d40ea468782be05840ea46838fe22c3c3f9467d897e1fc21ddc975077519e664b865d193119de6a6875d1a9d112e2258a608ceb22e44b685bb064d19ce4ed8b2b13b119863308a608ce32b743e5466d914a13243f8466b8eb20862333c51703ad1986104840c8cbf0534353465b83920fdc10545ad83ae16b428b46599bee383232bc2f503b61d943fb464d8eaa1f22069c27f01a6127a133c26703b1192e75d83fb1d7918d631a8a608c930724535463d8c7a2c3c32344b389661912323c4c1132e1fca322c9750c871f1c58487c88c7b13044cb87f08c770bd40ed8755043118e62db86a08c6b0e4c1f1838c8c3b12c43e3861d01ae2b8c2a9463389ee0892318c8df029a239a06ac96d0eb21f1406a87cc8c5b12c42bf85528a3f0bbc0ed87530a3d18ae2be850d0ae9189e52e875913f61062312c4b512fa1f121eec3dd077d187e44784b50c3d18862bf835e8c3f140c38b854c8be71c3c2f9406f94b6111c065806e8c3b035c06a854e8c371a8408e86a68c3315f427e85508c2f0f3c52b85bd12fe2392249c4930de61bdc30b44938dde1bdc37c86f3092629b230bc80d03b518564c1896512c118464c1896712c117ce2f987068c0b065c536411594ae0454550811a891313e424485388bfb12a411e45f981de07522f8c74b0ec211d20b8c7ed0fe205c406c45ef866a0ccc0ea45ed818e0cb22f5c607132e255a2f4ca610196111c28a87f50fe2083c1fd83848bcf13fc2be85508bcb239c47287550b76076a2f1c8e502fe237a2f0c74f08e9177e38585ff0e0d10064f789d68323296c0c78a8f03210cee52c8401025d0ce619c833a8bbb07a40f145db8412078a0b4c16902ce07522ecc1ed03c5175e09c813d05f51756062832c8ba70d241a381d48ba304e409e81d8867f0cfc2e7c421082d17363dc87bf11bd10362068a6089bf17fc26f45cb93da22e44eb45c9868a161a120c23f048207522e3c8c11186075a2e2c8c10b871dac23a45b39c1a383c1e08df30b5f37546ef458794c2111c06483848acf39a473f42af9cb638bc15745659c0a38622aecddb1be9156e6ed8dee8ab336d46e54557800e367a2a2cd8b1b3d134e6c58da4858b0b14269454399de340a237c46f19b115066618cd889eb330c66f42a7854e32ca108c211191d13b663a8c8e89cf084464444d598ea3222267c4cf0ace381a267c4b90aca37c225cc4b90aba377225cc26d0ab63732136c25109da36da128c00709aa3682003c4b904a209b40038d54897312e46c64251899a09442ac8d1a899b131c2ab8d04898f131c2a28cf0898f11bc2a18cda88df11bc2a08cc488df0a9c2738cb4854f0a241538c9e851308441448c8a842309a41088c76873b19740a984f483bf209427b81df0d0a144c1ce41bb88de06ea10bc2170b0d087610b8c03043a133c60d4269842e09a42638c0487a30f44266456d87a215b22b4c5690ad916ae7458ea08b533a3474f45a79d163a7a2d2ce631ced168e7318e748b433894172459f9bf6384a2cecdfd1c21166e6fd8e108b33374c6f445979b5637022cacdad1b81164e6d68dc28b230aac6cb42499a1e09222c7cd11049116366738cfc8b1732ec667400b801632aa2c4c00b1951161e6018268842f161c10b8bdc8b0f2f645f8425f9de6097a15fcef104bd0a6e7798ef6850f3bc477b40818102324a121c0811921002e040800b192908861218c788103161c14382bf053602041108c408b0f090c63e457b848631ea12fcef504bd0dee773837a899b3b5c266456d9daa1332284ced30a1115ae768850887a33abc1e845699d5a0f4226bceab09ad134675484d685cf3a9417342e59c6e0b92163ce35058d0ee671983b909a239021dcc3b91c9d159e6f685659bb215766e4855b9b6613b66ce84d589723622155cd5b05550a466ac82908517355c14544d39aa609b225cc00709a613546a884b91ac1135626a8d6e89a7134c6be42499a42092212bcd1f04ad094e68e8252858b346412840078ab20b140038d1709da349a003c0071a691566680855799da151666b85439982150665884e799360a9e6438289842231ca134cc19043908462678211054e0a2461c8c1704d108461088c64899f3004263cbd917d9072e5b781ca85d72db40e5425f85d6097c2638f0084bf097c78442eb85d6133c2638efe899f097c78343d187a23b0c2678eb887a30f4476644d789ae3b042678eb689af0f4476542e785ce) (q (ReplayFast.packedGroup 6 0x127a149c29314bd14ee04d853a903b0c44535481186160c12312c74f0c4911d639f84748ff313fc2be85528f5f0d0c1a2868a8a770e2429d4605952a06c22c6c58d19c233522d2c9ef11bd168e4f7861a8233153c08c854c83a7074c30242e585ca1692145c2e50b45094e129828a8487090c65247718102329a2d2c7710b490aae3b88e7285230a4433b82ab1b311da61488d948e0b0a446c942c79c460b1a345c08d0e0917164d0868a82db05b42e2473793da1cda02bc05714c111d6050847481fb14c407e475b863a297a35fc23505021afa3a3c88f102100264ca800881df02c4077444b94b6112c3b4473d814e1d1a030c0fb0e79017e030805f053e0b5a090c797024119b618e866c8e3f14c438f85810ae5185e1e386168e83208c2e245f5866608242ec44e594c210f42724237846e1fe22eec7990eb508be11783430bb9130e26185f48bdb3a3c74884790f5d0e1e1a285ec83d71d0452e407f86660a3410481ea80ef298403b807f070d13b62bd84ec902f09e4373417b92ea05ea3e2c75912da1f1240ac343068a0752409c67f13ad2046281880a901b12c43e5480b8eb227ec42048078b621a82402c50310071c5c25547f986861ae23f7ce21058d0bf646882fc8fd7132420847e9917227b44ef4705811e0752253ca57094e1c1228bc5b50a2d1d6e261875a8fcf130c2fe46098986182236aca590daa1af229cc4f90a711b563b586d48fcb058c35a47e38b9e0cfc19e81d48fc3295c3df87050c0211023efc7590c490bae17585a28fbb0a2415383ed0d26320a3b9ce0907731dcc70e83b88fb3248474847d78aa22b642a946b38ca61aca3eac8311066237a396c72d09a109664fb825888eb11043a884748fa736bc55f8db08acb159415747d189921fc2233c46714bd1f0e07680f103a91f0610d89568f7f16f44b788de8f6f3374679472b94ae12d439547b594c20fac1c58abd0f491cc60468240894b129452c40098e6200221c6c38500f60e323d9c27d087e0cda3d8c3430bb51ebe1d08a6a8beb17d429d442f94b6111c21747ad99d21d1467547ab8ee239c23d3ca6107d60e123d2ca6107d60e323cfc3a314c117b607d85ec8f1b16fc46e478b85a62aec16847898dde000c0ec478780060bb40ec4785818e0e123c1c9f10d41148e0a285228f0329640988a8502651dfe4ba89628efb25b437246e983ae171c37440b7816e27bc35041178b7e045a077c0bd01de0cb23bdc4e91b7106063ac896d0f9a03540c081da82cb059452d415b911e225c52e82790609054e64b8c9902a6056c0ec44338afa10ca3bcc4c90ae5177613d82090bb91dde04181d88e0b295c2de896f04fd1c0e29985508b43223444a8a6c8a3b26243ff868287b329741ec851c85d71c0c2d042af8e0a1c0c15742e785d60b9a1dcc703077115ee325857a858b19dc16240078c9619dc0e580071b490a2e33b828a898f192c0e584c71a110a4633b82908b2319dc2c842438c96090a110c64b044108460e5864b0421020632580808973072c33b864b097237ba128c64b0cee072c12845578396192c33b855688df192c0e5846e84db072c325867704da372a273c1cb0c96139a266c64b039613323bac1cb0c96131c68142a78c96072c15342898c96072c14442698c96072c13440bb8c96072c05d458b8016162a2b4c2eb0ad10f4617583d08adb0bac2b644d785d6135a268c2eb09a1169638285a48b471c142d142c78e060b1a172c7031c4e0b923b9c7051cbd1dc63828e608edf225412c476d81920cb23a1c1d50496082416640fd8e1a1d0a07cc0f901fa07523b4ca610ecf032c0c74763953606c2304c52f0c1208f23afca5d03ae1cfc3a684188eb714bc30485fc806319fc52d81c1153606c2017ca5707aa044c017803106a11d2e2758cbf198d1d264b2896b14d91d1e05484bd08691d1637b86f303b51d0e39386070e0d083e1078a608e831474584851a8e7f207c41081d68e7b0fac063812a8563297413c82fb05611cee116823303a917ae51d85ea85730ae415d81868b0b30542c28c128e7314cc5eb46ad94ba375c1e086ac8313296c22380cb03111cde2e381d70ea223a239ac5c70b12075a399c0ff0e5f07040d8472d9d3a39ec741472b8e2e09fa392ce8f0dde3a42390c1cb0c960a241f682a70a1e321238eca5903821c56065813284e709cc6d18d871b1d1c061bd856b075a1c02388c3a514c11c3e18e827905991bf64b689608b1327b43a888de8017192c2c4870f19061c2437e800a8e1f090c00547098d2631ba382ce5511a6395a325cc350b7e30da175ca611d7a192c36341cb839612dc17547039c56225c71447019df2097a37ec2210101147e28f8a5c8df703cc37cc3e9077d1bc62878c70848b091453046ef925624a40ed46ed81fe04044ac43fb87f60fac4b0452b84020b7429546eb8b761ba63a788de8dcf083418e82d68dcb076c2f2875503061f32371c5050a060aca370c5bb0d46056447046df8afe12c431686dd95c6153a36dc5810b0629b21eccae507b11b66282850305611b5e0ed84bf08691b5652c89970992086c0b846d3814e02ac2dd85e502b21a9a368c3eb077d1b3e3e587cd096e25dc08946cd8d2225b406a86b68d971c5c25a83508d930c744cb866c8d8f265c52c434f94ae25f42de834e8d8b1c4c2aa46c38d7a) (ReplayFast.packedGroup 6 0x1b4453045b99bfe0bb4700456192da1e444b1452387da1bc4157416d81521b5a092c1e70ba103866ff8e010d1a1e1c08840dd8eb21062049ca610c8627b40b283b1076e0ecc2e283e907d60f6c1f38a590cfe023404784c901260fa41f58a590cfe022c264808713da059429983b1076e0ecc2e2881b14b603740e281b10e36140c34086850f9620d421185610eda1d940b685bf0866086c092409390a2078428186850846296c0d9844701921db42df85230b72218c04985dd0e7d024e045853309920edc0b283b3076a140c04384330f961c6c0d881c5086a226c38987190d0a16fc291842313da22e4049828f0fce1cd441e893512ca1d444ef81d30f19024e4f684330f961c6c0d881c5086a15e44528071060a062c169889701260a8c07082f30d99218e2df89ed11721d5c246878d0cbb05e43b845b9814e02cc0a181c50362218c38d869e8a4722e449c85890435055632e866503b5049634f81550a45037606e81250b71232e3a88740889b113421e89de8e7b10cc39e84bd15d215e206ec89f14b213242b780dd0dab108c36a489599d233ca321c89514bd126e32184b1093523260f381da918f252c4a889d6918b223c28183510962052444e88a10ea61dc40bb884087eb05541fa46d594b2132444f80e30da9225644a8a611186057c52d48c3811e02341d888509147140c44786df0d821fec44e4895811e02341d88a6110a20ec41db80b50eda296a41ac08f011a0ec4428475f911e1d7a3ebc7d70aa612dc08948098d021a143af47dd907a12a42ee835114b21c6c01841b3836606f40d845578aae15623b8c7f315c21fda39cc1b3037e06c22fec4c50bf919de40481da839715940e5864b878237522b5c56b0759133e281861f0aea044a01bc1e3006e0752157c8950e721f720e5c8350e7222543b882af0cee072c32584cf1c311c8644a87390e41156641a8558800f225439c8771000d131e39c8895098d166641a8598877b20d41de42118e72084225cc8350e7222543b884b88aaf1ce444a855688df1ce444a846e89cf1ce427344cd8e72225426647758e7222543ba42a78e72225415342898e720a2205dc73901750fb644a83ec8b1722542c5400b912a002c65d8cd086f7228c1bd43ad91460eb245fc8351b9d22de44a8cb8916b225465b48b3906a3742313ca5f05e629ac18b8304875f181c4b68a3b11721e441d74575911e12dc2a64563911e189a2b0c5610ac61fb21f2c3e50ae922c617a868288e3227c26287ec85ef11c417b8356865b02d4196462b913e1af2136c531113e18ac36b4251912a20d439c82510ab21f4c1364701914615b438046ef909a079c37748af810e297a3c6c5bf11c22c8c3c648ad909a1462455c4470f4d22a62da85a482e313240718170902727bc409402b92da22e44ac4027804e00ac1eb43298652082a453ca5b0196064205ec8b90df902c605e80b106591f4e3e98d9a9147298477084491dc513ae67184ea91431fec40082f509fa22761af87cb8aa22b6c2aa465f82b2197a17cc19914b5035e17c80d7162e1f2a075c60b01d629621afc6a106be1a9244cc0b50ba922566568165195d1d2e66a8ce10e9517e6222820a8a871eac74340f781ee17e202cc543058901460288059032122462ad856485ab0b5454782d6911733a40ca8cea8f6f066465f8ceb198e1eda444c8970609221e39c8bff0b0a0a22134c73904d1220e6648cdd109522063828da690ff2974447850308c51e5e3cb879903ad21f60ea887b80da0b3243cc96d11cd0a8615082d684d31614134487794be2a6c182478594c2174c1068784903b1bdc27e869e85e70c2440e406780ce0bca43ac25319e6341a179c2f308f5015602a81d8859f0b3456082ce90df21bc4ea48738d5a0ee2295c2fb0a560b4c03381d890e3297428188708a7f032429f42538ee2094a162c7710589095e3b882568b1f1dc42c742498ee20922128c77104a1155e3b8855684db1dc4136487194ba27c420c486f960a277a436c9e30db521ae2dd843290cf10bc0af8a5a90cb111c03482d090c71d140c84861932e086c4b148078a06201a103c41f040d217e1048a608f83265c3e04859905a178c0ac81da90af00cc01a81868723032c1c84037806600dc166404385ae010c1664853887611244ee48518496075412085da909f223c25a854c8e0f14c438687068b73028c04f8a59099216e2426c79f0e220762337cc970cde3262407cdaf101e36c2425ccf5197e15023c4c7110f11147e05480ad0a3d1e263cf87888a27144c2b748478e3621160e281b090871c6c35047a794c2032c3d3483f8b8a20ba41ec6810d0a075a41dca6107f220ba41cca59038203fc18947719a2a1c6c68940818ee2020441b8c8c810302046524837992e32646428aaf190520d66e382931b8917162e28a60906727bc35045378a6e17f2333c5c70ccd049e33f89f10a0616fc38686a081bf037c09381d69063009408d407980ea01e41594083810601f415941fb83f6078a417ca61087a0c3a416c8e116162392415c13f027629aa414c96115f6255a413ca61048a0fe4106881195961462403c9f10e2e1a04403464f94be09e418e864e8a4b29640e284c90a49193e52f8227102116e652c821b082113ee7048e0b09f637ac2ad4365932e0d921bec86d06f9127e52b864f0b72)))) (q (q (ReplayFast.packedGroup 6 0xb9e1d682e71d2e3a641c087619cca159a39ecd870d7d1c666fc8e0c8d7f134c274877e8d73335452d88eb0f6e212a2fec46514bd0a6674787891d21055664b81551931004614c86b8801b0044006878488eb026c051847482b7056c52f458f8f2614bc2fe42918b1e0a42124c249052116462c7859086f709242c8429b86f60a6a143c37b050d166645985988d5b22cc6f245f59166378a121c243116d020604088b684af343412b45cf994622d22d6c44914c114ee46a88d7103a1e2229cc83d0b59037606e8a5c83a720640e9451f9156298227dc0b30a3d131e04c853a85b30b842238279063a01a410682d88063059401841b9865e03a41e486d082f31c6c0dc40d782f22972067c0cf01ad0d1619986be864b0c9453040ef868a03ba030c06114b109ee13d85f4808b132c02240df89f61ab2066c0cd01bd0b1629f88990ed9093e12782c484b3224c12c43ed8eea0b121d3c187007e063a193ccd511050b36054873c84a7131c12942c787da13d2127ccbf0ee9087610e82c6824336ec45f411b85e229841938a5907f2173c52d85c5059a297c5618a57010e0fe44f885c5011e14cc180812102ca1a1c33982090bb6234c1b489d7023628d43a3819b1145048644780e7010e140c3168791038227c43b1871b118a18643ee800102421d84127867503b50b3652f808714b2070452b80e7088e023c29982cd02be1a1c125820911ee0b52166c791111e140c4f887630e360d4446284a90d021f74404812104f2083c166432794c2173c52d8a5f010e0c9c0af81610b8a17741d387910cda0c74561808f0a661a2c1808538874f296c193815f14c2297c047868b0496082447b82d4864f29842e78a5b14ae171419380eb0f2225b41c1432794be021c04585dd13e2086422385c5011a023c2998327114a2b0c18e83010f2219b435e87ff041e14e40ea853f0cea1d1c38c83a705ea28d43bb43278bba111c42881e10a7e25b445c8179064e09e416685bf06e61db2428c08f088e1a2c125820911ee0b5a3bbc7230a1514e63ff879113e2086400085db107a234c2f788c513ae19d43898a350e8e142c17a42cd911e140c4f882cd05ae01c456388410e9a075c41e85388e330bf445c86fd0eee1e5a127c0e711850936107824e84472964642869304a1086651889710e321dba0bbc433090a154a08dca5701ce1e44447850311a627c4043808d011e14cc2f7862d118a1dc433a871b12da1d6447b82190e8e0c9c3e781770b7e12dc0ed81130236079c12682230ba1173e53085c514be296c2e7834706921a2a2e7ca5708ca058c147888f0a061e444f888510b9e1b343ac88b90e8e1bf410c8885146228d446c45cf8876173c0bc48d9939e0bda428c08d10a223643b6853f0b7e25b445c8326874f23dc16b83a705a123de0bc8ac70e8d1ede1f680050f6e054a47ac8b90df922662df88e48d830c5c53540e581ca226217bc2f70d821a92479c115023616fc46f48f18e361c0a3c3cce9092633aa0cac1950f0d23ae66a8cf3109623ac3d6419999d233ac3d68199032a13c2477c2ab1d0d23b60458a5e8cef36bc6d8880f0ced23ae25983ec8ef71dec45f48dd9b461dfa178ca3b0b8a22e43c886fc85d337fc70082e905e229aa46dc279012e0b5a32ec1830cb90e9e03883a691b303c4076824b108a1f0a466cd0b04ad230e29f868a90fb022c52f4851811e092c428487b9d1e21347484863994222d2428c08d0d16211639d85da906b03b429f47e7849621f23c6c0e10ee50a5e14b887a8eff36e445f477793e21a144eb475789aa0fb23a8cddf1be5126e447849a8e030fb4664450987da1502169c27905f60b4a1d6c5090759014602886428daf09e443b40dd93da037236ac75910f11aa664b8c9902a6079c0aa44599be61dca169c2d705a607f422c464b9a0e094a321c2d700861dda237cbeb17fe161423744cf8e1a133a266c4cd0589170e10782cc89370bd424d457389621f1a2b1ce8f0dde3a4227dcde11be613ec3258e088a4b1d644b6852484ef09dc17b45598eb225b44fd88de8a27296436a84c9113e144a292c5bb11d1148e2a28558893f21a40f542f999d20be467540938a66024a246c79b107911f6257857f0a51024e52f809314ae021c30f447388a2075a231c7910efd11460ee848a87eb295c2fb896f093d0ede3ac84628127024c52f43ab99060eac52c43b38a06084a0f7c50313f607ba1d8c4b10f9d0eae273852283a71d442e1418b89ae1c020bcc5030ac5024e0bc80930c8622e44f68293011e062c14785cb0d52231c4ec8a3b146224d453088c3002a074c3438a5a83a7296c2e283b3076e29641f484c907ea140c04588b90a660ec41d5876d0fce1c6c389886308e606c421981c50a4a15cc0c981d287570ec41db88330b7e1e320e9c89b03a5062e1d883ab076a0edc1d986d114c105e6530808f02f2296c1da87b10d0d05e652d85c507660edc32180930dae296453083e909920fd4299808f011a022c04388b913f60ec40c587570fce178c24688e1126e05e20c5c50308661f2c38d870d0362071421a8579114a227c038844710a2114406480b10eda16fc23e810903b6062c001878682f305e43f947e787620edc2df878d8eda20d23c3c2f903b10fd64fd85030b76052423e871b0e1a21141fa46d787620eac1da83b70766) (ReplayFast.packedGroup 6 0x23cc0d68127111e14f40d089f1099e19fc38684ff12ee179c28045758aea213c089490389521f12479ca5f011a023c0d681ab024e23cc0ea8a5b0baa14dc52c48f380fe2982208c4c9082105162818702825304a40a2439d9932325c6748ceb05f21bdc1ce4125896212dc0ed812511e5240658587c6828b0514353487190e2296a347c68f14c110e63e9877e831b0be421c40fb8fda06343fa405794b2298406583eb068601a407d805691ff111c3a1440f94b2175c09a43998732213443c438f94c207642078201071e27b445c884d0da923f64cb8a6114b2082418748fb80da12823efc7910fbd23e604380910c3d0c96063832491ef23240438a5e9193187c38b850315d617ca455ca57096a0d3a21cc7ad14b6000c44581d887df070c1f78438826b29640998a870269202633488c900f9100e45c880884cf100c00182669097080416e82d08183015406081d890330344208445d903e11723b7c21504ee27e44bd876e901327bc46040f7846203da3f3c231028d0fc64be889487bf0f7c1f88a6a8f9b075419c832c882329644cb84108cfb200433e47998b7a25bc2f1472193fa27b435a828314b912ee0e2818e847b12ec11e449f893e295a362c4fd0d891c561dc83c11c111b3e21584fd05e9074e3cd81d28133233c11584c5013113ce22387e689132084244443794b20fac38a442b8f321f321d5c31f04150cae2158436844b13cc283822481d303a436842af84d20eaa135c721055e295a121c8a504d60caa110c243192e02041108c7118de2ab464c444994c2112450f412f825e295a19dc33b14b11abe3578a588ce3092c40443278ce21b3a153c2a7064d16c615388aa8a4b27ec29245378cfe23da051c0a30b61026604c85368b8f0fe442545318a62171a24fc22910310d2624f8a5c85370a6c52e41678692059c3b648c193ba2c7c4eb421993d60862008c3470021099e1338dfe8d831b0446d48b38032005c03e486d803a006c03e448f8bee123a3ebca5901ce1c722a8c5510e361f5a187c5c514c2111c187463394c2111c20745e185f60b52167c8c1059e17822afc83d0c6613dc2af87ca809f22e4459402380e6008c02745f98bf2025a419c5bd107a1c5c419475793d221b21d5c3ab0ead015609988b700a9091e12384e091ef28ec07e418b9d2e3b3c0c540d986de143406c438b94c20e3c554838a8b63295c1c489750b6123d6571888291d720042704307861a0c1c41542679c021a3413348d98eca0caa46ac43303b614342bb48c58cfe27bc4ee48c381fe11a43d786d0917f29640e3803a91631cc4046808f0d160ce42ec45b18b621caa434c997116120c617a87910ae618ea3cccadb0f9104be2e881d9106204ba0a5c13b0296087a29bc79904ba14da238c79d08e1198e3b786628a5314a4530433b867604cc01e8868916f04cc014812a825b2aac09648b58b7a27bc2f1480385661414401454f8b7a27bc472452983fe20ea156c5290aaa153c2828897055922ce4b684528eaf320c52c8a5718de143c3ab414d82ae053410f41fb88c2297a02bc313026600a402b41e583ca07ea455c3270c95228e70583b88f0329642e881d901821e0244cc5d1026522562de85a4859f083c3b582ce8c93186c32f81da836b1c6c0da854c854329640738648853b0a741504893863a0834021432784d215ec6468863064d0d0e53082090686147a442c4b512fa188a1c6ca5902660e342e842bf911e0afa406c3b30e7d198e36d854e87db2004406415399aa0fb20a7cd870cc501f664b8c9902a6295c2878a59029e01f2213c5070aed0f4e1e98426910727bc3514761879e1bea081c4d702061d8474c40f781ee0f3c1df45f3911e12d42a54041863a00f4020824b0c8511764f6845c8943296c06584a08b8f1c9c2f9445d8b8e275a21cc3230872117243fc9d713be0594225487180da210a434c0bf03b119264158132837f06fc32447df911e1f7a222c4450651212e223884a90a315dc5768570909708341c8437f911e12d41bf47a594c2032c3d2414781fe051a357c0fb03aa0104189414788d20efa03ec14703b101d603e807488b725bc45c88de873f0e841cf8a6a80eb01d428c41cd8886073422d410394c239ec1c086ae81f7040c07d48458e12218a3ecc7d91d1d10de21b8a6a9087296c21e80cb030d207621e83908ecf296c21e876690330f3c227400d94c210ec00640fb81f60752407ccf304ad202642281d48a8b1c142a247ff896215fc2a747dd9042207c12e87b793a227344ab4793963621fa3c4cdbd0b3112e63c888f4839712e40e54117822a045c421478588d2297a3bbc7590f9d198e6cd84e90a4514063c8849a89031e5c24044d985de198c26c4011846a004214dc88f10e1097e14d825e84a73354129411b8126046a24fc501093d0b3605382cc8eeb10cc3e546b98ed2369a27fc5030e1a0522260c2f50cae13043414407982a101c60942bf89fe21a44204287850e0afa348c68b14bd0a5e21f829689f313e420c45fd8d72225208dca5f010e296c2fe811b14c2297c0b1843d111e27ec06b87470506023c04685330fc61b7c34882ee8cf71b7c17741ef8cf61c340f741d39176074a397c0bb09a915166d383d19b7a17d2173ce6f1d063a7426883d1050e0b9c15f43ad81ce1cba090c77f0242203c2a287ad00b1)) (q (ReplayFast.packedGroup 6 0x2c740618a5f0bba164a061c1630e7e077452f8465091627444e989cd163a208440f848508461f0452c80e7075a1c6c04685030d4216fc53085d302ce1a2c47e87b70186223c0da45958a061e0a2c9c16303ba119452c83ad0e36023420e85030d4216fc057868b0685122e52b88071042207c39f81dd0916295a2c1cd9b1b461dea1dac5c5076a0e0a2afc28f0fc9110e2af81d68417110c1054575907e1b1a1dbca590382058c07f846a82df27ec1db40db81b605ba2b1c4b1019e152a181ce8f1d2224a43cf8c97193222cc181856314ae19942b9c69314b115be0fd87b28aa728e451982768a3f07ec1a084168a231d740f688a88a0322a43cb44ff94c2081441d44f1846211841df44a3914a21da11ec4a3047908fe11f827a89cb1a1c29f81d489c71b742a941458b021c4c0a2446b94b2296c53083eb00f50b5e143846b04bd06b617d81d9035a0b5a24ac0b30e8904b638b8494825704b40954451919e08ac468845089ab0df429044cf94b2320c28781bc88c71d2c466426d94b2039c13643ff92da1d3c1ff444b8b06226c2bb443987b60f9c53542af855e1502217c26d14b10fb625481768093012429b8a590a2a296a03dca5914c21394417807b007d0f5e2c985950fa6369a1c5c26909a90de606583ae86ef0bd42b986b686eb17f432541c387da20042588900837b323443141ad840229820d0c163075905ee0de81c314d503463d2838b04aa03442e280b4825f12d40bd400d94c20fe4006406589a60192090cd9b09d22372032c439024101265308049159a0bc2024ca6111a6297c047808d0ba628ec02485ad1189012653088d314be1ebc51d84df14ae06b40d581a503420dd4032837904021a2c024853714b2129409784e286eb14dc0d281ad14c229641ba88b70196296a1bac19114c2234c0198a5f0f5e023404785d3147606940d688a506ea0a4c409437594c228ec26f8a57094a296432185190196296a1b7c8bf0f0100ce29b803286370c6c16d82d4860719bc404416d84f2178201cc0a502d900ce52f8033041e296401c8a610f5e147c52d40398a7a06ac52f808b035a06945308a5914b6128406580710f220c0a019c1a5035a00e4530853714b629640d584a10066007c0378071019614f43c88303947602f401583030dfe15ba00fc815003e0c4a0b6c0a702d90dae11c88ae807300e429b8a58807300e452d851484db02fc09c8134807306ac0d28a5f011a022c51d88b904da137c01c8a5f04da296c45c8a3b0bfe1a2c47e846284db06ac45c8a3b035a069452b826d06d617144cb8a610cfe27bc429838d09c50dae3c88a6104da06b40d286bd0fda132c09583eb05e109b653080cb14b509760f486708073296c5308447085e00e4038836b00ad06be01e813d026d00fe52d80cb116e1d9c421803f0181064633f84f1113e297c45c8a3b14b6133c53080cb032206bc0d681ab034a09b4002836f04da13c444f802f117228ec2678a61035a06ac0d2853d104a208c12e837500e20ddc1eb8729089601c4002889f1172296c06584ff0b8a260c181871d0aee17443ab803f0ece230227fc8b90ac1112e52b896f11690f5e411882504ba28ec383436f89fe01c41bb8501089600fc02a83eb09be295c28885d10dfe0f5c265836e8a2317142b0450193aa1c844f043759476210c201426d89e228ec52d84cf14c20dd40d681ab034a09b421986ff0a02227c45c8a3b019601c442883030ac11406421840289ff296c0658843030e16b44ea44f18116297a267c53714b1060e0c1842a875f0ebc52c427f84fe295a1d7c3f902550dd61d783748823295c25a84ee86eb29842dd8a590356069451d870d0cfe27bc20186a70de61d9a196c7450d3d087e51d802a82a3050438e414b829620ac5358151043d0c9e3cb804e832319fc0c8430389961714320812a85a7239c57888e2856316f4311419194be28ec046808f0806174c530402f94be023c017808d0bde2982093c31d05a501ce02a8190804301cc01081d4822b222c27887ac816b1fac52c409989fa1f2a030c97d0b7a1caa01cc4cb09920182017ca3b14be00bc04c808d0f2a06b40d5853703be29644838909048200aa017c70d005d009652c813d004900be01c8a5d14be021c29e888f0bce06b40d088f90cfe140c4f88127005e15d44bb84ff0a0100e652f808701321e540d6853d034200e444788f90e1a19fc281851113e21b7c52b878306be049c30987530ff60c9a01cc0b50356297c04c82ff06020c0c04681ad034a14dc530803914b6229c25084470c66032c02b82f100a902d629b8a588073005c00d82e1056200e423d4025822a00941eb40998cfe297c2678a5d0356026430385ff14b2295c05a868b04f6298204cc5310132028452f84cf14ba06b40d58a6104f61a2c1968a570baa0dd452c432d816a0cb452c80d10e4e1042298c60f0b1d026604c8a5f011a023c3c88a3b099e29740d681ab0a62297c2678a5d035a06ac485868b0baa039452d453194b21c9c30385310bd613244858a5710321f32485c27b14c1242605a85d4920f06ac2ff825d14ae000405a868a920b27f421088c091e7108413e88f28bab0c542df85d491e710fc20b40b5816a0dc453044dd83ea1372457c31d02b5213e1e38093077d09fe25a827e8c270d44309802e8bab175452d44cf915e) (q (ReplayFast.packedGroup 6 0x26e04d80a084e709cc019433184d21172197c32f07d60cc2074c3c9048203a2265c4930d3d08461088862868f18c4372431594c20d1c27f41219b0e0482111c67d0cad05a6094866680f3057c19a80e4805b296c21e80cb02d2210c03d803f0ba600b403c40b7990a088c1278ce919d61b1c29186f70ced02be39286710dbd00be34187f5041e15d2002c02f000a29843d78a5e805f0c54530802f096a001429e83eb0cfe00bc51d85ff0bbe050431787d714b500be3868a5b000a0d0c4b68a5f0cfe27bc52b802f03561a2c0f080af0b7e02dc27b85310dd10c96530832506ba0dc223dc8bf0a550ade52e81ed0bb20adc15a43c7895e1552198c3c70fcd0c1e2df816685e3361c6cd84e90a8904866c78120843f132c2648312842b0edc64684d309ce186c35141f9801a298452d85150382058c1a385c110e207520d6cdeb0b6603ec6fb41a59bd6167c2cd8df70782375432040fb89be175427640a38fb2179c53640698d8e222c3c640339b361ae435b401b80d20b843c540058092001200bc465066100160d28791043e296c5308447019600cc33f8a3b14ae14dc52f821901ce070413c8005043e1e4452f827914b6070452b867f0e1a039c10c853714c2111c0658033035a005c00d81e700d20b84432852b08f6083c452831f01461c7c3f680fb0fea04cc4c987fd05ea0d5c26d81f9060e05220d6ca5b038214dc52b80e714c2111c06582f10c1900164f788b912da0bc425c8133116e12944c985d70a560014034886508f6083c45282150fe9001653081ad0ba2229400282011096146403883a310a221ac4724307860e1b62307c5ef0d1d18361cb8898843f087c52e860d0c1e1cfc06b432594c20cd419246f39b22368c3bd455789d2155a295c279064214aa1cbca6104020e5c28c46dd866623f2266c4cd0e791b1e675846d19d11ade27483d089a7211413443b99b0e1cf426984ec81bf037c1dc46ad94ba375c1e088908bff25bc2ff442d885a105a2ffc70b0bfe0ac2210c82d0bc619221b6c36d0d81019602c806486630cc4210403395c200ca325c2c7022d0dae1b58a5e8aa733542a9461b88ba1c2438041b597fe02ec2c28887036a162c352869314ae31bc22e864a825304a430d81da8d4b1c0412b46a399ba0342338ce8f1d221f6449385a0889f08e422742158e1a09dc10a86a709fa16ec17a421f8f22087a210c28308421f922fac88d0ffa1f1a12bccd519ba17d412b42738d7209ca068c87501a2045a320cd8f0cc9154e3808640822b298422381148257032c1fc812a862b295c2de8314842b1c3410a85530edd199626385e08c97335466e8a5b101e095c06885f5997e142213fca570b7a09fa212c5bd11090f7e21283de8b4b1e3c2fa455f990629642af84e70b49190e2af859888ab115405a89e08b33320c52c8bff17d61614273853489eb1664736427387a209cc27a464199ba045a319c2410371106644b830b0831188e17d86e28c43161423546138d4a1a8431087ca8bfb0fac1c845f58e9e1d022f5c88f01b914d65ff85350b49179e74789271d2113c61e784f081bf37ac06f44e58f12175427244cf84d2133c638455f9906157a2f0c3d109ea17563e98da28b9f12a42b944f994ba208427c414784720fcc0a3456f82c615ba2d2c7010de211721eaca5901fe1c74014883884ff295c4be827e84d309a443185cf106e0e2a095c12b14b1045e65f848b19aa1422041ca5707aa045a03cc08300f214622ccc3b904ce38220fecbff0b0a139a00cc31d003207f40b645938a121c242354127827a04e4093415d82ba29b22c5c4830e9515ee38b88aa822b045453045738ebe297205dc0bb10c6173c41b872e8abf06d464685cf099e31c439745278a4e2972256c4ad0881150622e870118e2143c2b98c6e8a4f1d644fd879301ad0d662c583588767002c241858d0e960eca092c12514ad08460da821089eb36fc2fa44ed9b7e1ab2272cdbf0b31137e6de86ac87af1da41eb44c78ed236a224ac70507ad095e67a8256891733d4325422184423332040c0811995120e0408ccc80170204005426b84d613d2235c26b0a8111761358cc884d309a427643b784d215ea05dc0bb09d90976055846a80f701ec52d40138026097201fc03f14b1015e03680568183030452c40c38026030a153c7c309c900960128a5684a70a9c12943b5876e296a0b7c16f14b90286050845c84871e541da409d838a01c404e857881471714121409f813e028a236c0a7092911ae35985b70c45118e2368a5e86b316341ac44138b7e16921d9c8cd04910d66231824883df265c24141a18f3a06820dac0bb0af5069651d88b909bd068626284c682870d0407441158196209a068c2f9116619bc08a40b5816a0694068873f0bba034439f81dd14c22964091848b14b2039c06880b51042108c0d58a5b00f611ac2e287dc8247104c43885d281a307bc05a40c38ba6176a05aca5f08ca122c05a80c313a60ecc38d81a114b502d60618a5f0916271c4e889d3139a2c74410881f052629640da852714c20d0423281e10e62296c2af81630d16022c048843b0a061ec40798a59132e132410d8a5b0eba08241d9871b0e261d8c0e280b50286034409183590d4623842d281cf12521d2444d8434836b29644e889cd1042207c3c887c08187296c39f848b13a6) (ReplayFast.packedGroup 6 0x138a02ec7fb05ea10cc04c404794b21a4c5f583b7190a06f45ff81fd0b0a150466e8593091604846cd8d871bbe37846eb813d016d0116141808f011a107452c80ff038211941f5843710720f5435a805d008a107c02381bb02f204340838143070e1cc20beca5d0a06223c05a89f1119205f452b843311e20eb210ec79114b207044b688b9017a2984376808f011a174c2f5409f94ae027c239401d94ba140c00e41eb997e0b1a06ecdeb07820872006ca5f04fa03740068a5b13e202d42818a61002e0a6c0f5874d13e2212408a8a590bba16cc41e845484fb037400680b503be04c63ac88b912da140409840dd801a296c05a875b111e140c06e880b04fa0b8c16a820d14c104c644789fb0eb225b406a8131057e0d1a142c3bb18e101263ac89fb111e140c4b680490262237c31885b505de1e5c42087c509520a121a5cbeb099e335467f871b0e2e18146388599110e033e66e8374801b003452f40498962033c271400d94b60034024853714ba118400880f30366081e11c828308c20c641a58206865714dc008846101e606cc11c828306320d2c1034213907a084c242420781e60fbc11c828308c207241e683dd14d60c340db8206864f118407981b307de0a0c046808f083a07242274049801a012452e41c9883610b2024c46106d62964024814794ae1cbc030404985060c7411c8877061a0d2c0a384610632012407f8739078a0cac0e484170836113a13fca5707120182008c57b14ad003652f831d08ca004452b84b50e2e297413e834f04fe29643978889011a1a2400642a588ca295c4ba84b50e2e027c13f85bd117227bc3008533011a023c3f1854f0dd222d41ca84f70ee90046008896d11721e4422940b1887e0c74232827d041a174c14e87e48023298452f8a5d064e10ec40b846514b20fe421d80e704fa023404785d3082e0a94008868b0162031c01e82fa895b076c27e8350864f297c3ab804914ba296c1938a59095a29823abc79100550c9e30181df064d12b600b8465050627bc45c896d020207041fc808d011e1d043b1820b0ba61c6c0ef86b5064e107c20d871d0eae295c256874f07111d5e141882b020e0c640b386888e830784454868b0eba0042030c06114ad1cbe25a86cb07fe13dc1c4472d8702399238ac55d0e291c661e087188b3b0f042ce403d807a296200eca5d016a0072395cdd7027b0dfc6384131911e22ec45e81d70f2e240a01ec13d007a04c2227c23906320f34227434d8b0a2ffc5f58cc70176190a1a5c34b069a1a2a394cbeb17fe07f42c9460d8a861832378cd910de61bc2393ca5d084a0af436b4721868a1a2a38fc1410e1b15fc25f88ea8e17296c06581c1087a0e9a322c4b50c89175623185d48b1b09cc2c64709863a1b5e18586d68c5b18b40ed4707824e04d22d7c0810015117e73d845e8b1b363c32c8da30fde1dfc3a8858c89bb03ec22f85af09b91c16128855c83ef07dc32c468d97d61a32128cbeb17fe09422c6c59d0ee60bac2c641fd97d607f2378c4df0dfd1426046808f0d6d097e28486f104bd1a365ff8585055d16e66f58ddf1be61dcc451868d0b72156c03e85568dff37ac0d684ed0ad51b9629988d48b1b39b42c646cd9cda14ac33b84db050e1cb422e46b780fe0a9a351ce7b0ad5040e73781028c431e44366437f8eb225f41bf425f97d618820c5ce9b031509462c28250820739ec2d58e831d3a134c12f810308b91a7e737852b05cd15163b98e6d0a5619dc1d285448d1f377c29e45d99cf217622c6c52b05570aac2c642e785ce29822abcd9b0aad05c60b88a588cef16ac73d42e79cf60b9a307c57d0f950e061c08a608bab38542b5453d87821752267c3b7099d0886110874a83ab298430781d48a473a0c12f8e9d0a79062e291818a88f7039c0e384a508f506e623481b88b67077c2ee822a88bf37ac1e085b286473a0c74e4223913e088a105c32308be082a333c6b909e917fe74785ff10f5195e6cd8d871102048422d462f8712126230dc165094111c61b0885508e1002650680088c1b3a6c73684d31d060a1c74b84d708b9116e6c781a5035a15aa0fac75d03ea16f44f7845a8bb323bc2b445b38b3616ca1fec4db0bb10ca60ef845085cf16ac17341c987fa0722174c0a110e907260e4832883ef0ba40fb84568bff0da445b41bd837a09a2256ca570f7e12b43f044158f2210522f5c5c5132e01ea2efc20f0d79137e27484de89eb13a43c443a59cf6298474d8e9d1d1e3a4434e8e83074a13d22d9c2eb0b65167e1e0859d0e320a2c2cf458d89b616322ecc53d04bd17562ce87190ad506f638481bc817702ec38482108ad316ac2b4454589b615122b3c2eb05e2169c32c84db0fde150c2b345b38cb2167a2d4cd9b09d2165a26ec4ed1be60bac26e859f8b4e1fbc26d85430b1b097c74d853c8adb19642b5c2eb0fde169c2a1856989b6159e74d8545850e14f6268845c8a63159c74c42ab855616a2295c2ab1d11148e3d585a889ff37e470744ed9bee167a26ecdf71c1d002e005858c89b73b3c2b444d39d9e15b222ececf0ad500b60168a60824b12d4092425d8b5a22b200ac0b304b9004e00a801280af2a3c02b442589ba29720fcc1f914b10de60458a5e852b1c5c212426b86f22962095c12b14b100762f58a5c8033007400c40c3852a030a050c33104d5))))) (q (q (q (ReplayFast.packedGroup 6 0x296c0bc8a59038233fc6c38beb076e32140de848300160dec4b68a5f1cca003434980e7075a022c39c81b717fe07f465f85850a821d2c32588cd1b1e125426384e514c229641e08deb11a6385452f8d87088e04246cd84e90f2216341fd8e8f1d2211e41d5811c82f3295c1a787170f3213dc299877482cf15642da873e823b0e841b6410994b2032c223870681e333fc6c38beb076e296464281bd0906002c1bd800d017e385452f8e650a06223c3ac87df14ae31c4349838b01161c045ff84eb0b0a1a942d884951b1e131c2728a5b19aa0eb4127871b0a660ee42b186190e4a117a05fc9ef14ba035c281888f0ab220842da87970037173c3e2400d803628ec006401b801a119c4dc89cf1392296c00d8a5f008a0074141843f11e60cfc19e868a808b02ac05385bb12da216413e401b801a006c022895300c1011600d8a5b001a273c4e689b9008a15bc084404594be03c4006808b017e006c4a881bb008904261e480f314ba0a6c3a9888f0a0614cc21983370aa216fc08e40f18036296c00e832b064e296205fca6100360074006846714be296c04580f3036602fc022808f011a14cc0788a5b0036003423380f30366007405f8a5f1282254421f89cf13721ccc299871b011e0234450841d0ee2083c3d340f1899225044a88953126a27244e789b902f2029405684fd0afa227438d81b1038a02740b883e5114a042447f830704f901160068a5f003a006c52d846714b21ccc0228a60817f081c52f401b801a272452f801b017e03c452b8a5b1192297400b8a6081e3077c1a740bf817e006c52d800d14be27344dc80f1002e2982078c53306920cda05fca5b001a119c52f808b0036273c4dc896d017e1e4444f81bb14b2039c0e083ad0a66023c046871b114210ac3aa8a610c261b0c2e984fd041e15d411140bf8036003452f81df139202fc07380eb14b2059c53040bf801a272405f8a5914b6006c0ef85dd01e207ba0b3c96d0e82265c24040f194be25b44dc860304361ba400085bf14c2059c34540bf94b610fc52f808f011a298406585d30489006e52f8a5b087e0a3c14b800d14be296c4e789cd08ce006c147843f02fa29644cb80bf11e60cfc19e868a817f297414d8533111e1d3419b822504861fe200dc00d1392006c07380eb03de296200dc01b0f22007452d800d08ce297c045828f087e27244e789cd01e2006c3c884e91b3600741e0896d1cca296c006846714be022c2c28bff051e37ac70a8ea31392273c4dc8cff1b0e2fac1db869303820eb405d85330e3632fc241805d069a0d643a5842b0b2e23343ae87550eb21d3c44084330c26375c3c484fd09ee0f442cd81db106219641758003096212fc38688970fde0ab40a086e308120bec2f480bf094602c405440f194b217740f784c90c0603c438d81b10a660714152857d044a038c04e81d7114a0b3a152c4c9132e1e444b6883105ea15243648771013a170a14bc2a50039090e10d87a30f760e0a0bec28f087e05f4047808d0fc503c600689cd01e213f42be85330f9503c64cb85dd0f2225b417a842b0fa21d3c29984428163086c0f740a99bae25b42c28bff1bd62fac642813303fa090c3258389024231c443981531cda053c295855b0aca0b9a00dc01d14b6006c07880ed14c2297c18e828f041a13cc14b8235016221da00dccff1b0e2fac1db8a5b001a119c52f808b17fe161400e8019087e0a3c00d807d0422120c005837b078239946f58e15146a3a8c4e489cf139a26e419d80a914b6297c147831d0382023c0468a61087e032c2e9820d07f220740d780508153320c2cc81fd09d6233424a8cd50aa6363c26384e50b360bac1e6871718e2093c1dc873d0cb21fbc0548a60879b25b400e83cd18e212d445a85bd0bee0ac421986b30caa194427e84970a961bd42d043cd9c2a39946f583c10b360bac52f8019087e0a3c00d807d0b0a2ffc67f8beb049e0ee439e86590fde2984054ccff003210fc147801b00fa0f047328deb1b0e1b9c17187471bae21cc736852b05ce15942ad83cd12da33a4675818d0dee02a43c88182879b32fc128433b887e0a3c00d801914b20704093833b07f229821c3ca57105a25f41ca4119823218740ed434f94ae0fc41a3c74f04fd0cde52e829b0a06223c3a9862c85d313f430741838bca076c3aa8182843b08746f942db896a1c5c09784ac858f01641ce824e84270c340db83d281fb192c287839d18e20ba2006ca5f001a084c33f80fc8427003452c8191000900360068a60816f1f2c2978212801b02dc0068010857f053c38a429d83be1e442ee862b0ed614e2006c29d051e296c05b800d087a119400e851f066e27f44cb85bb0156029c4b688b90ac2177430188590dd61ba441e84f711050a763c8804f016d09f647a8420843b2fac6ef8de11bae053c1bf805918e211aa006c0b7001a022c10e8791037508763c8828f016e003452d808b099210f4232804f01e6147c4fe801d066e05e427e857d0a66023c04687cb0e361d8c0e2809d0af2038c28388a50e8607840b385bf12da177437441bb913e1324434863d015a1b920bcc28f08ca10f428f841f027a03cc0d9834109920bd44cb87f30cda083c16a829d05b60c1421c87310b0d050e26181d6827b106c214851e816f11940068a5914b608740458733003a011453040998866) (ReplayFast.packedGroup 6 0x22c2c28bff066213ac2c8859719fe233444087890b360bac4438011014633544478cdd1bae0dd417881210cb205ea054c007001a22e452f8a5b0116008470a89ef14b2070403080cb0ec614cc38d81591cca37ac45c80bf078213a46cd8cff1b0e2fac1db8bff0b0a296405d848300160dec2cb8c8503fa150427588cd11021e242cd82eb05d201840e0879104f225b44f78693197e03c46c78121035a1fbc08082f5030620c424d842b096215fc25f870d112e1d3c2aa85e90282128c27b80a882f721cc3f786cc82b3295c01184b50b6e0e1a003c8b9017e297c13c8a5b00420c74003823906d60c1418c8147061a03cc0d98a6101e608e418e844707d21be440b83c505be0562003ca61000d05660bd85f8800f33fc5f583b714be296c0458bff0b0a003445c80bf00320b6403e82110766361c2c588cd092a0834223870f00e2205c1718cd51d460f046f580211c2a399473d8515190607f42a98d8f098e13942cd82eb0a6605647478e91053224a427e857d05d21484274818d0e2e31c465f800704a21dfc6f081ad01ba064a0accdeb0b36361c6c784c71cca116c2b5873d0cb2093c3208c710fbe375a080cdeb1cca1a7433a8e7b0b4e21cc30640618202039c03041579536297a010ca5f1536234c010815903be07ac0068a5f14b6022c0ac81df0a4e33fc6c38beb076e008446989ef0b7620b40ab8c990b0a2ffc108848300160dec73d8a610d3a38547328a59190a07f407887011b1e13ac4668495098e13943d78ea302f219d41fc8dd7024206ea0f5c9ef12da1774375853883771904347417999fe361c5f583b7001a27bc2dd882d02ae326452f808b0b0a2ffc108848300160dec64281fd0e0213ac466849514b203c46c784c709ca39ec530869d0d8e38547328ea30cea0d3c6eb83ad0fae190465f810f0a7a31c46ef8cd50999056601088d313de16ec41681571932297c52d808b12561a74732811914c2111c67f8d8717d60edc2c28bff0422120c005837b1cf6385452f800d14b2321406581fd0e0213ac46684950172366c27488810f1203c432b87af1d45046646989ef0b7620b40ac80a712da1774375883d04f903c6108870119fe045c2d880a518dd02e6530820d07f21462057c7af14bd029634981ea8043297c01087af14c1008e4f78a57069e1c5c3cc84f70a5a1dd2010c00d0042297c52d808b03be03c466a88d3069e16145ff8ea3017e25b470a8e6519fe361c5f583b702f2223c0118dd7017228d473d81191906133c2cc81fd04420ecc66e8375119a363c3208495098e139429981bb014a12cc1668723015e14f46ef873d050a093a0ddc9ef030615f4286889f075105e601081df11a625b44f781790f2e16d445485e30f4610cc29984e282f3297c04588d3004203c44b689ef0a6618743be857d0a1a227c1d4411d8f2206ea08cc9ef075a1c6c29982e903060b3431b863f12b903c600688d30042297c52d808b03be0d3c2c28bff1d4602fc4b68e1513de399467f8d8717d60edc52c8c85037a120c005837b03fa1504275869301ce0eb4466871b197e14cc24a864b009201346c78dd715b6008c26384e50c82046452d802111a603c208cc12100ba377c3e48a611cf61d5429e84331d1e1f2c1b484fd0e3a1c7c0c140f194b207044b689ef03be0d3c1d6826d0e3614cc026802301e2077c4f7804d0046225c05f8a5f000615fc3e581190eba014208cc96d0d9d03c6174818280a309e4311404d92da18643ff877d03b61e5c2da85e2804725b43d0850080433a8c00688d3017e385452f8e6519fe361c5f583b71bd60f0407881190022022c5ff8585023a298452d8ea301e2046451a879119fe361c5f583b70022297c0458bff0b0a003446980bf00320b6403e82110906002c1bd820d088e1c3c036807104f21b9c1718deb12da38544f78e6502f22b6c45785330042008c0268051030602b427e857d0d8a14843e586710e8a1c5c0be858b18e232fc641834b119a054c6c78e7b092a081a0bcccff1b0e2fac1db8a5f01162ffc2c288d3017e0b6403e82110906002c1bd82e3078238544f78e6519aa162c466849502f21df416d80ad09fa15f4638818d0a42221c3a285531b1e131c272859b05d605f4641824f07721afc32c87ef03261c0a08ecd9b09d207bc1dd80eb0c0631c413488870662120c275800b0b2223342cb88810f12166c17580a3111e375c17886590fde335466e8375024221cc36640a389d2366c6c38beb076e09a4241800b14be022c2c28bff066213ac2c8859719fe233444087890992003451a896d04323854732811d106202b43d68cd519ba21d429986190e361c4c0d881c501c6226c05186571cf5081e35f84c709ca116a028c1b3041a111c38782790dce0b7c18d831d000615fc25e809d00a206c40db83e10a31064e05f83c11b0e1a6c2ac8dd710e632fc34f8251112105f60e088a682f314cc36f411d89621b7c1ff8484823328d44b688d314be27bc52d811914b2234c05f827912da27bc07383ad0e721c6c0db853314c2111c3c8805d08561d743aa87590e9e10cc05b850509fa060c41884b10e1a225c0a082b30e3a0b7c1fb83e306e61b0208cca57069e018438b84b50b7a1e642a7868509ee253c27781930d5614cc0e7816b0b420462078cea301e21e4402740f191a602fc4f780f11bae)) (q (ReplayFast.packedGroup 6 0x2a6c52f400d800e37ac00d888f14ba0f046eb8cff17d60edc02384cf09060de45ff80390022190c27588cd001a296c52f808f011a320c6c3800b0b2212541de859b00320bc432c8e150fde0b942c281fd00862984031c23f054d010e1bc8bff1bd60e0470a8cff1d460eec63880a714be02340478a5d06f22ffc13c8deb1c2a33fc22382a704f6018c18082d500860b7403e85b1024221cc03240a79cf215a44778873024232fc07e40198022223c52e83790b0a2ffc52f82790782375c6f583811c2a33fc6c38beb063a029c1b588af0032098473c8ea307760b5463882e100fa16c46c786410cb21fbc172856911de21cc39e8cbf02a5011e52f808d011e14cc52d87910036223c52e837915b600e4304801112da16145ff82790782375c6f58e15000e33fc6c38beb076e018405d81c1075a120c38d8cbf05d20d643a588cd092a0ef42cd8047111e297413c831d115e098c13082650d120b5406285d7026d011e17886590fde0b94023833901ca1a2c458885e808f16145f58bff017632fc6638011075a1c6c003800d13de0e0467f8ea303de0eec3148c710e1a221c32680fd0b760484077883d00020a9c53040398036223c52e83790b0a2ffc1e08dd715b637ac0038e1514be33fc6c38beb076e29646428061017607f42418541001613ac1bd88cd092a0ef42cd8a5b03821d8c299871b05d200e452b8c6f008e03c432086590fde0b94071812110e601947518a6114b2023c046833907d608fc345832480cb29741bc8bff0782375c6f58e1519fe1a7c2b2855b029e32fc0a940478f2225b4334866f0c9900e652f8a59011a023c0e08deb111e29741e08dd719fe361c5f583b7112e0de42c28bff0176120c005837b190a07f42a084eb119a12541de859b04f20e0470a800d04261a4c39c80f10c8219643f782e5007239e4023888f14ba09e444b88af01621a22023c12110e623bc2b48ea307920ce407287310d1622241df831707be0ada01cc213011a023c52c8279088e0a9c13d806306020b5432d85d7012e0f8c38e401b94b6006c0088a5f000e1774047808d007220f400082a714c100e652f8a5b008e006c00880070bba1e44530808f011a0ce429980f3079214fc1538731049608fc2ed8a5d00720d9c28187c50a8e1542023ca5f14b6022c00d8011000e07bc4b685dd0a66023c0468047002203ac003857d0c321c6c0d881c507ca141c10d8001054e2982023c831008e20f400082a714c1011e52f801b14b607bc0458ea30022001c1dd8c710a66011c4b6801113de0eb438d82e9106216ec0a4865f09ee23a43a7821a808f320c3c8809d011a023c67f8d8717d616145ff84e901661b1c33c85b11b1e33542378065197e361c5f58bff19fe16142d88d8f06620edc134848309d6233426381ad00160dec24a84e5034a38543f782e50d8e37ac52f825101be1a7c0e58d9b014e298200dca5f14b2296c0748a5900c2296c2998a5f011607043b1871b05d21b7c67f8d8717d60edc64281bd0906002c1bd858517fe07f42a084eb119a12542748deb000e385475181470f2218ec34986c70b7632fc3258d8f098e13940d2801b14b2045200dcd9b024206b43f782e500360f0466a8729008e01646f9814f0ee61a7c2b281cb0e56156a074c007011e023419c814701ca03a453040ef9bd61a9c2ca846d10e605f42ec401b93de297406b850310421654340801a8153297406b881f0151038e52c8114816329640628a5d01ca103c1a98355056902a64b6831d13de297406b85030eb20a4c39f882102de07842da85390d1623a4101818505aa11dc0ed40a7868a0a9a04ec04f146a17744b6821914ba035c2818145103e20840b78539043606044ae89850a1500e652e880d01ad006e00d8a5c80430ba442380e2800f055c5308a5f0116001c01c802103be22e40f5811c804300e40088a5f14b6001c0ef8527004227bc04e80f312da22e42ee81410147023c138868b0002028c11b409d813a00e2051c51103ad027600381df009322e42d280b08073003452f8a5b0116001c0ef85270b0a2ffc0108e1513de399467f8d8717d60edc52c8c850382018405d81fd0ec6120c29985410e36002c02484eb043222e41a780a906f6375c46686931d46125407883bd0c8200e4003852714be008452d8a5900c207043b181df0a6622e41a780a90e36023406589ef07f204d40bc8107009a0dc434488ae807304846ef809d0f22227c17485e70fb21a74392804d00ba088c258857f097e00e444684e11326057204ec53d1cf5001e53080a3117225b452f8a5b004227bc0548007014e02ac2dd81eb10b21a1413e40078146297c0108a5b01520044079808b000e13242ee8447117202fc4b689ef0a66023c04680ef0afa0ba438d81b1038a02743bc8579114a141c0a0874281df00443c8896d05ea060c41886470d92000c107815b02da03bc398414183c21db42df86e8815322e44f78a590382018439984370e3605641f5810d020e0efc1b887308147298475180070f2213a46cd800d117202fc1e08deb14be022c2c28bff1c2a399467f8d8717d60edc054801103de0eec02780eb0c0631c41348331090613ac0058591119a165c44087890b36028c34e86751cf6375c2b340a39c2a39946f5800d117202fc1e0800709d2366c6c38beb076e09a4241800b14be) (q (ReplayFast.packedGroup 6 0x29741e08deb0032375c67f8beb076e00546388269090616145ff88870a8213ac46682f10cb213a46cd8d8700160dec2cb83bd0b36013470a8a5700ba29740408a5b000e057c530823f0d15020600c8791038629741e08deb1bae33fc5f583b7002a31c413484830b0a2ffc443854109d62334178865909d2366c6c3800b06f6165c1de859b009a25b470a87ef05ca295c7328cbf00860484439810106ee02b43d68cd501d201640a7855b019e006a02ecea300a20e0465f8043024221cc0238e7a80a329741e08deb0032375c67f8beb076e09a4241858517fe221c2a084eb119a0bc432c84e91b36361c005837b0b2e0ef42cd8e150fde0b947328cbf008604844398e6d0a5619dc26d828708ba134473d8322809b385400c80150096053c0678beb0b0a31c45ff8a5714b21a4c67f8c850b6204846f5887314ba0f046eb83b704d2120c443854109d62334178865909d2366c6c3800b06f6165c1de859b1bbe0374172869f1d4629640038a5b02be1a2c1a1404b94ae29643498c850b0a2ffc6388cff17d632fc0a9401b9cde14ac33b80c51cf50056045800714b605840af801b0776090438b84b512ea17dc3c880150096056c364853300b9012e3c88975096a1f1c40082da8037006467f8beb14b632fc5ff8585190a139c0258c6f01420344090801a8097006467f8beb197e2ffc2c28a59017632142738cc70d26192c090801b80321e444ba8a5d078237ac6eb8cff17d60edc0038a5b197e02045ff858514b202ec3a588cd05e219642748d9b1b0e16bc1bd8597077a166c6ef80dd05ca057c38b84b502ca16f425585a319aa039400d88971c2a21cc025868b0685012e751869f019e053c02c86c71116193436780030eba014200dc717000e059425584f713de16f40d08791025e1cbc31281c302d1006600d801914ae14cc30f401b800e296c0b1804b003227c40b2881b0ce6280450682190036140c44785dd03be01340038a5b0032012c40d81df0262298452f815f0e41013627d829b0a361d3429c82ef086612c425e854b0e261364123404b8032223c04a80070032006c52d8a5f00961774447804c812b14cc36f404d917202a2025ca5f063a05840af868904f221dc15182d504061a2a01bcdeb09b9006e00c800702ca296452d816313e2006c40d86730b5a298405383f9019608141c281df066604c200dc00714b62984558826d02be296407380a707f204ac223820d0e3a297c09380410b8e234c19980be8033055c00c81ab000d0066003801902c6296a00cca61000e296c0af80190036297201acbeb04d2221c29a4019800e059445c80350a66006201aca57069e1c5c27b84aa803300dc00c804b03be012200cca5f000e006411d82350d0e296a00cca5f063a297413c83c11bd6012c70a89ef006e22e47328cff1d46375c0038d8717d60edc04588af10ee2ffc0d380350346023c2c286df14b6057c3438cbf0406335404085af069a006416a837b09d6337414f82e305c223340f1849502320ef42cd82eb009a02b427e857d05d21eb4365887518e2363c3208a6108d6017c47f844700b21fbc03881750e7a14840c9869b190620b41fc81af109a1462026c96d1061012e52c8a5f009a001c11a80e703461a2c0258a6104ca0eba026c5331c2a375c67f8d8717d60edc52c8c85037a120c005837b0d26297c52e808b03fa1c0427588cd092a0ef42c28bff14b603c4320859d1b1e039c0038ab1085e028c01b8ea319aa22bc73282eb197e077c2c28bff13de22e46c38beb0dbe013438b8c71049e1cf46ef87190fde025405580ad04ce1eb43828544809b25b400381650da60132051ca5901ce297c52e800714b62ac40848a60812b399439286a2806f00dc52f405f9bd60f0432c403794c208e452e8007006e29740ef805f14b225b400388b90bba296c0af80a2806f02bc13c831d041a21dc047803714b5017e530823914ba001c02f8a5d03be22e44b68007012a177452d815f014502564f7800701d622e452e8061012a296a02fc0af04f20c741068877011e296c01bc15f0d0e111c02f8036814f2ac42e08686812b08e40dc846907e62ac438e81cd02be05842e086af027620541388205014e113c18c875d012a10c443c839f0bf903ae2348239115e051a074cbeb17fe161423540e5990a29642c2872881c7118c2348791009d033e6f586ac818b3a0c74e84d305ae117426b8e970a621a742b283c102222972003c007018a001429b8a58818b064400340b18fde011c17283811cca02c2059ccd519ba203c1ce8256816339b4295867709b639ec29140a7850208da032c59d0e320bac3f785430b560e941fe40478fde0b94477856908c60aaa021cbeb0b0a03f2003c8b9000d00e666a8beb04d22ffc4438331019d0066459886d02d900361098447106a039c39c808f011a1a2c2f7827b04120c0432d88db07c60e4c1c840078032003452f808b00720034003801914c20044293804301da006a021c00d0032001c52d8a610022149c29f801a80730a7408e401b94be0d14345401980322a6c52f401994be29640308a5b03821d8c38d800d0a4e001c29981df05d2006452c8a5b000e045200cc5a5013e084c39c82790f2202340478a61088e032c29f82a70bde18d40ea81ed04f61b7433083f705fe088c1ad839b012e149415a400d801a) (ReplayFast.packedGroup 6 0x111c06581c1074e297c01b8a6102ca296452f8a5b0382032c22383a702fa1a143c8897508a20fec376871d00aa00c41cb810f069d00de52b80e700621c6c0db803714b2295c07381c114c2032c2238791000e09e44b688b907f61c7402a85d7040201dc0f882d5010a0c5c18f82a0806f297444785030b9e0d42015c0a5022d008e01e87911b36086467f8beb076e296464281bd0906002c6f58e7b14c2001c4f7896d117201844ee840107f6214c149803b14be22e44f7896d0f22277410c8023017a18444c9804f007a1e4401180bd132622e4308802b1d46001c53089ef10a625b452c83fb09d2366c67f8beb076e32140de8483001639ec349847b03fa1c0427588cd049216a401b807f14b601e4345404f94ae12d438b85bd082204b4255816b04ee067427b85a1068e1f3a01dca5d1baa223c281809b14be23dc4108e1502de09fc638819b0d260e2c38084eb119a09242d483bd00a20cbc75180bd0c22264c203803b0db6013c28184570e2602da027c59b009d014652e888f0a0605bc3ac88b912da27bc45486750daa173c0c281768077296453080890642071c01d8067094a0e3c1b785ef00d6102a027ccff17d60edc52c8c85037a120c638838b0e0213ac4668deb17fe012c2d88d910de61ae40d68ddf08b202c201bccff17d60edc52c8c85037a120c0fe870109d623342c28bff117210044f789dd12da37ac7328037117225b44f78007096a1c5c2de83f10a9e17ec2e6874f032e1214331403798e2012c2d88d910de61ae407d81ad0f1213b470a803701623a3c748869d10e624a444785030eb2026c0b388a907d9008e45c896d14b22984003832f00462964003823114c20f3c461402394ae008c25a8717072a153a01eca5914c2001c10683f9009e059458286810d0a1e5c52d8115088e032c0e08515074e061c28c85c111a60184039806d069e00f41d18815073220b401587b90f7a1d3c34b8699019a1532027ca61009e2964530800700a2001c114870914bd014652e88f70f0a02bc24f404f8f22296400389ef12da02f445c806110a61f6c2008293009e00a4003404f94ba223c28188f714be1ddc0b78a570dce224c25b84a905da174404181668053297c00cca9b0c9d00564398046800f00540d58006802b001c00a816314b5005600381a90032001c0b280150a0627c4014804f103608643c889970ce6283450082f709921a0a027c01513e2140c447800702ca1e440278a570e2e17cc097841506bd013e00c84e91b3633fc6c38beb076e00a402883bb18e209a4241800b06f6165c65f874b119a22043c48cc7002a161452f808b17fe221c07e8d8f024206940d680191c2a32fc2c28ea30f2208646f5888f1cf6013c33588b9013a011c51a87fb07821dcc3c38cd5043901460038a5b00520054464816514be057c3458001011e092c0cf85dd02c20904079879113e2223c53087af0bb61d744b687c5096e0144310847f03ae22e4454405187920d9c0894029802a00a440d89f10a06223c0038165043219cc5068a0105ee19aa014c01513e2140c447800702ca00a452b84b50e2e18e410b811f05ea1e4432240299cf6296434980e7000e296c0b0815f156200544f8888f14be01743c88a5914c2032c22383130c6610dc1f580291172188436a813901aa079c377805080bb3a8c00c801514be13a46cd8cff1b0e2fac1db8a59190a06f4241800b06f6165c65f874b119a22043c48cc706fe31c41c58e150c96363c09081a5035a011c06f814f0116012a023c7ef05ca011a028c1d90402146200ac01514bd011e366872d008d005604580148087265c3c8829d0445005600a81df0086169404f4043802a010c70a80190f223a8c0ef858517fe375c52e8cff09d2366c6c38beb076e01242d288b914b2321405d869303fa120c2a0800b09d60dec466859705e20ef42ce8a5b01e204846ef871900a20e045308e7b009a011c02582be80a300646eb8cff17d60edc5ff8585008600540ef804914b202ec2418c8503fa150427588cd05e2297438c84e91b36361c005837b0b2e0ef42ce8e150fde0b940038165080628d445c896d13de16943c882191d4639943668715029e012c25a87170b7a0e24096854f0bea108414a81cf0809013652c806112da0e244ae82950b8a0542021c015009a00640038a5b00860052026c1df0b4a027a021c0f31562059402140098f220864079889f0372087c52c89970a3a1fc414e800909821fec13b843309fa143429085710e460df2021c7910432077c44f84030b4a27bc45c8a3512a625042c7867d03ae16d428b80430ff609dc47a812880871a0c10f8a60802b022c0268a5d078237ac00c8dd719fe2fac1db801518e209a4241858517fe221c2a084eb119a0bc432c84e91b36361c005837b0b2e0ef42cd8a571c2a01747518051070232fc021812110e6011c73d4051809a0174751801518e2295c028405d80ba225c00c8791009a297413c80070102296c0af81610482128c2ef88b08103017444b8a5d078237ac00c8dd719fe2fac1db801518e209a4241858517fe221c2a084eb119a0bc432c84e91b36361c005837b0b2e0ef42cd804d12da38543f782e5117217743c884c914ae09e40038a5b02be058465f82410086056c25181210d9214cc34581010ff61ea417a8001086622a421381d680bb)))) (q (q (ReplayFast.packedGroup 6 0x23dc52b402384521d82008c0110116297a008ca61001a000c52d80071172297c185827908d208c4251801f099214cc3d781e102be0044082876d14ae16fc38b81f512de06841fa884f116a16243ea8735086a20f4244401194b6001c52f801f02be1ebc079876d0a7e16fc2ac40038006022c52f4003800614dc006400394be00947518a5d078237ac6eb8cff17d60edc00184cf09062ffc2c2855f09d623340058291001a320c0fe806107ae0ef42cd8cd51cf6001c01184631c2a00646cd803300be011c43986f3190616145ff8beb00220eec63882c7197e1a32012ca5f14c2296c22388b9000629740068007004608c42348025128225444a9893501221b5c00f88a50f5e27bc08280c902be1af40b8876d0976083c0e285bf04aa0e9c0d8835d0e36237c29d88e480c3335466e8a5b0aa621d445984b30331008e0068023132e12e2011ca5d14c20034030800714ba023c0468e15078237ac6eb8beb076e000c267848317fe16142af84eb001633fc466829114b600942d483bd0b36298466a8cdd190607f40068e7b06ea018c0198cbf0046399402f868d18e20a2c3f782c70a8636442c18873020639b40678e8303163a3c74883030f3e0172030c02314ad0176494818d0aad0096530822f041a0fa42e4868a8007001c52e802508c6015c75183c11bd6375c67f8beb076e16145ff80bb0766162c466864f0b520ef42cd8d9b14be38545958cd514b6003473d8a6100ba27bc52e8007132e297c13c830b14b6070406585f712de06840fa87170b7a12443ca879b0dae023c41e880305ba0aec15c81890d0e04b403f81950a9e1e64001864880bb295c6388039051232fc019859300be011c43986f300b233a467582f90dee0a642b58e65009f01fc027405794be296c0e08a6107d6007c11887af10ce1b5c1618586809f01e4345402b8d2633fc01540418d0e23ea012c025001a265c25c4025804a297a01ec653095e0ac2012c00714c208c40128a6114ba008c006402594ae0f3c461402392de22e4003836503421e6c00f883d1066078406d8400801b00340028a58803f08bc34540159b36199a006ca5914c2001c52f801514b6111c06581c1004a061c036800d00fe03e4345853f0076295a006c0150a06008c59589ef00ae39940128a5b14b2298406584470382061c00f8ea3190a01bc0fe83a702fa33fc5f583b7037a088446683b3001a375400a80231c2a2cac4f784631bd639ec34980e70e720eb42a9871b0a660f5c1de80410096364426385e109da013c52c8a610196111c52f8463000e0fe41138445085e04d41378055007a042c086807504b5013e6cd8583009d015e52b87170b7a25bc2c486a1107a014630084a6809f1d4401b40418a0616f43cc847d0659009652d8a5f14c2001c0af887d004a399403f868a804b008c70a800d1baa33fc52c8beb076e32140de8221119a0ecc0b2801514b6201452b869318e20e2c66a8cbf198e337408b83d7077a37ac52f81c102be039c020803309da366c35c80070d62118c73d804b1b22160c6ef8df3006e0094751404194b229840658447041a09ac05c842f008100de378869d006d00f652f8a35146237ac73d8a61000e0c2418888970bda05140fb85d4806f364437981ad0de2011c7478e910ee61c44070402594b2297c5308007079e230a006c0150046385452f8b2b13de118c67f8beb076e296464281bd0906002c6f58e7b14c2001c327803706f2366c7518bff03fa16142a084eb119a09242d48a5b19aa070401d8a5718e2012c34980e70b621bcc6c88cbf0d7206b407d84e509da011c06f855719d233ac36382f90dee25b43c882f5111e0a643bb86f1096239940cc800d033e009201dca5b14c2111c28189ef0e2e16f44b781a10d421a04342883d08461cdc39a800108ea0e6c345820f066a103200ac0231c2a2cac4f7846319fe2fac1db8a59190a06f4241800b1bd639ec0038a5d1bae0f0432783791b362ffc0fe85850a8213ac46682490b520ef42cd80371d46296c01d80150e2e068466a82150066017c02388730de600f43408685139620f421185f10a6632fc394805919d61b1c3d6869508660f1a01eca61088e29640e080cb030e01b41d38cd50b7a001c52e81f50e2e27bc59580371d46297c18583790b0a2ffc13c8cff190a39ec5f588030d420b7415c84fd00fa21dc14c824f0e76175463780791cc9005652e83c11bd6375c003864f19fe2fac1db8a59190a06f4241800b06f22ffc0fe85850a8213ac46682490b520ef42cd8d9b1c2a295c638804b0d2616c43798d910d7206b400a403b94b2070452e83c11bd6375c23180070c9e33fc5f583b7190a06f4241800b14be0c2c1bc8bff03fa16142a084eb119a09242d483bd0b36366c13c8e1514c205940af86b1197e1b5c0d3808f0d1607a4009807f04123994175803b057605cc4018cd519d2295c638804b0d26155c12986f31b22378406f86b9035a0374366403b94b22984065844714be09e473d884b05a20b8403e864b0066017c2ff85d4806f297c52c8a61000e0fac07f822f126a254c01b82310f5e1a2c46186d7018e0f0c1e58617062e0c7c3da83a111ae052c0df8132803f01b452c81c114c203fc00f8056806f297c1f5822f065e11a43df808d0f5e03dc52b402394b229840118165160a1a043428a5b02fa) (ReplayFast.packedGroup 6 0xcc52e8d9b00961bcc6ef871900160a442d483bd0b3a00345308e150fde0b9464284631cf6399465f80151d4617543668715009e335200ac01b14ae0054530401b9192008c52c80030052006c34089ef0d76010a00dc1df0846006a01bc07f0d15008e5308007000600a452f803714b61c5c0068b2b034200f44f785bd038229741858a351462077c44f803b13961a0441e84230ed617c4223817d094209e401182c10fee1b64265403b94c2001c0018a5f14b600f40e08a5d061607d425082790582200a01bc96f13de16f40018a5f001a2cac38b81df14b629843cc854f006e01042fb89970076123c3248681084501065308003001a296c38b8a5f0b7a25bc59589ef0f32153c0208037802a00da01eca5d000e000c52f81f514b60594358803c8083077c3c885a5009a027a01eca5d000e0c2c13c86d7057a200a01dc717007900de0e0889f12a603fc10f853301a6053446a4035903619d4447867b0e8d00a600185270052001a006c00d14bd006e315876b0035008e2e28a6101960b2c408830e801b003400180231036172c01881d3107900c652b871700a1008e001800d1036298417e85cb0fd200c40038003001a206c4f88a610b9622e401a868505fa008a018c08b0d0a074c0eb84231402283445c8485098a00dc44f881b13e2296c45c844d02ca070406580e7002a00c40c386150e3601c42bb844b0b021b6c3a48258806f296428988610c561c8c3a4885b0895008e00382271172108c0118469079e1ebc37d4035844e298452d844d02ca29640e080cb07f2039c43f820b04da0e9c3eb803100aa016c137813f021a042c03a81ff010a0bcc12d402391961f02006c00d14bd006e0ef8142801b022c006401992de18ba00ac00704620f3c461400d8006077c52e8007001a0064011400d99fe2fac5ff858500220edc2c588cd0766296c00181df1bae2974530800714b232140e081fd0a82003452c8057000d00360068a5718e2012c0158d91197e0f5c26384e50cca00d403c80150036077411586d70e4e0b2430d8904806b297466a8c851d462984001858517fe375c67f8e7b000e2fac7328e150052160c6ef80650b3e013c2ae4023932e100c45c8681084611c4315885d10dd006e03f8a5b0382006a006ca5b14c2296406581c1088e000c0ef8a5d000e0ca40d0802300fe003448281650d02186c45383a7084601b441480f90b8a22dc1cb80c08047296c52c80cb088e100c4b781650d02186c24c854f074e0d8421182cb01ea21bc1fd88b704b9003652d8a590382297421282bd0582219c00a86d68007297c045800d0a6e000c071800c8037010435b401594b6070435888fb0e75004605d84ce80070044001800d00b20044001801b1c2a00346cd8a5b19aa33fc2c28bff1d4637ac73d8beb076e00d46ea8023006a37540018011003638546cd8cd514b633fc2c28bff1d46003473d8a61000e2fac1db803b017631c465f83b3110e00e40da825f07ae00cc35c8015006e142473240239906133c2af81fd04420ecc03080b307ae00cc35c801509da32fc011825f18e20b1c6c886f3035a377c0238df300d216e202cc02314ad00de6f584ed006e377c379805919d233ac363888b05f21bdc07082990ad900de6f584ed1be613fc01b80470ad601643b9869d1116038201ac0110006006c70a8d9b14c2296c66a8cff0b0a2ffc751800d1bd639ec0038beb076e0f0401a8c83099e157c0fe82210766018405983d70d7200542cd8cbf0046097c63882c71b221bcc0d680fb008e037c02786ff0a123992027ce8f1d220c0c1d1805c806b001c1e080030036366c66a8a5b19fe16145ff800d1bd629845f583b7007602ec6388cbf0766221c01c81b504be0f5c35c80150b36013c1e0800d0022265c6cd8cff1172000c4f68deb1cca00d432c84df0de61d6410c888f0f2225b425c86d500b228d432e878707621eb201ac0e70006140c0088e15001a265c45c89ed1d4639ec530856b1d1e3a442f3869d074624a421987590432223c3c8896d097228d401a871b0e0500d6018812505ee1f3a00dc0110006003401a800714b629842848007000600a400d800c806b295c011c9970bee20140d0848d0921006e4f68759111e13e428188b913da1d644b685dd115215ca008ca5f0116000c011801101ae003400188b900361a1440f821b132e272c2b0402391ee295a00dca61001a000c008802314be22e44f8806314c2297c3d780111baa008c6cd800d14c2000c5f583b711ee31c4134858b006a221c05985850a6e33fc01c82731bd60ecc2d486b909ea13b4410881f04360a4c0798007079e335452f823108d238544cb88b913e2140c5ff86d1077e320c049875d197e0abc1638d910b0606b43f782e500ce01fc0f28e650dc2017c49a895111520b4c39f84850cba08f4354818d0222155c2dc855b0aca006a033c003000e0f3c52f846901e608c41df80930eba298452d808f1172019c49a802480cf003400189971042207c10d88b90ac1018e33985cb118e074449a87af01e6001c1e78a5b14be08c4234899713e2140c53083bf01261d741ec841903360234047802508921adc000828d14420b4c25184870cba093435e405f80062084006881f0436265c45c8560804b1a1c046868b0d6e104c3b6402380062984012800714be11a43d78022804b)) (q (ReplayFast.packedGroup 5 0x295c00780150d21004652b81a10002000c530834114b610f40b1828f0a3e001c118850303f6003c427896f0b7a22e42c48832801f1d744b788b906c62252005ca5f14ba000c05a8a610002001c1a0800d01261d7414d4001801e296c00180010016181c0b1860b15fe23b45308a5f08ca005c26488b913de1e4425c89cf008a004445286c905ea14cc01040118002002c0018a61001e296c52f801713de22e42fb8a5715fe001c25c89cf008a25b40b1860b002608cc1168533011a1a2c2e982c5004a05fc3de87b90131003e00e80028017000445c81ee800b005c3cc86490a9d00060018001003a29840018a5b14b2297c0028465051e058c00c843d038221c442181f90e16001c185808f02461ad40e4800f083e1a2c07c83710ec601ec2f5805300b60f8c1fb86c10c4e29ac04b820f04020b0c3ca877103b209d401381f280030644293800314b6058c5308a590382210c065843d031e297c2328007002e22e41418001137214cc42b808f146a28c44e785d30022002c00d889f12de1c5c2de854f025a1e643248493097e00ba00dca5701ce0eb42f5871b05d20114111400b94be0c2c3ca82c9060900060018a5f050611945308a5b087a058c52c80cb03821c2c0ef8857011e174c35a80010016008c05a82a901ce046c1c640018f2229640038a610006296c0e0843d0196058c52f88b90506215c04785d30616000452b80e70bd61bf2008ca5b14b207040b18a6107f20c5429480f9007d000652d8a59038229844b7801107f61bb4000808f0035008e0e98010803700b452c401982fa296a009c6d714bd003e0078012802b003c06140118342110400c400d81e613c2005ca570a06074c01888328013108c1b24003800606441bc8a610012006c52b8a5b14be14240034009801a000c0048b2b03a61d644b6803511521212004ca5f003600a4001802314ae003453081df00160024003800b0036295c52d8a6100f200da004c049000e296c2648997113e254c4a882310fa2236406c81c50011002e001802303be0124006801b14ae38545f583b717fe1614008848318e20cc4275800b19fe233414880290b52375c1de8a5d0006008c01c80330b3a39941758e7b1b3600546418cd5110e32fc12f82c70de6377c38c87ef0a8616ac2648997146a28c444f846312a6254431587d10eca1e1c06c872300563a6c269828708ba135c74b8e831cda1c542ab867902aa147413b843309fa143426a402b8bce0d5a00ac0030046077c00a80488047006c52b8a59000e29840118a5b00f200da011ccff17d60edc5ff85850022120c00d8c71066213ac46680291bae221c52b8a590056) (q (ReplayFast.packedGroup 2 0x40018a6106820ed452f853714b6000c530800b117200041a082830fca27f4003800d14ae16f42fb896f0e2e127400f800503c2273c3428008801b0d0414187e5083e058c09e823101e600340d983db07ce189a005ca5f001600040018a6114b610f40b1828f0a3e001c1188a5d002204140018a610016) (ReplayFast.packedGroup 0 0x1010e297a000c003000200142308a5e800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808600400a00000600000a000000000000000008000000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808600400a00000600000a000000000000000008000000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808600400a00000600000a000000000000000008000000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 87, 157, 159, 181, 182, 205, 207, 218, 229, 230, 235, 243] 0x808600400a00000600000a000000000000000008000000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
