import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13866927e)) (leaf 0x13a26c4681d)) (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3bc758cf))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x150870)) (leaf 0x1762d459833)) (.fork (leaf 0xb614c2581b) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2022043f871) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14f69728c)) (leaf 0x16a2a4528a3)) (.fork (leaf 0xb215422815) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439855) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea39452865)) (.fork (leaf 0x12e25449883) (leaf 0x11b62f26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1438d6)) (leaf 0x1be2fc4f81f)) (.fork (leaf 0xc214427849) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1578fe)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2444688b) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1616bb296)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13225c4a889) (leaf 0x13c848)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 38 7 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨(up h 38 [37, 34, 6] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 45 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 50 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13de74282)) (leaf 0x1be2844f897)) (.fork (leaf 0xde14427847) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1b43284d) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17def42a6)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xc21742a81d) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x149862)) (leaf 0x1622a453889)) (.fork (leaf 0xee1642b817) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x148e8a512)) (leaf 0x1822844e899)) (.fork (leaf 0xb615429813) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1686c929a)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xc21642a819) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61cc3583b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf21a432849) (leaf 0x120890))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 40 4 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 58 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 43 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x13ae6e4da)) (leaf 0x3705e09d1342504601c)) (.fork (leaf 0xba1442680d) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b435865) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1776e72a2)) (leaf 0x1e62dc59833)) (.fork (leaf 0xc21742d855) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x153ea028e)) (leaf 0x3483905a0a814a28842024)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1822f45a8ad)) (.fork (leaf 0xca18c22825) (leaf 0xb5563234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1aa2644a893) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x146685286)) (leaf 0x14227c4e891)) (.fork (leaf 0xc214426811) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021c428831) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2bb)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d6394718a3)) (.fork (leaf 0x15a2744680d) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1646c1298)) (leaf 0x1da2b44682d)) (.fork (leaf 0xc21642b819) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x19a31461845)) (.fork (leaf 0xe21a433865) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 39 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 46 6 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 42 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 51 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14167b284)) (leaf 0x13e26c4b88f)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d4798e5))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x184f022aa)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x10315d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x15deb4294)) (leaf 0x1d22e454889)) (.fork (leaf 0xee15c23817) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3746a855)) (.fork (leaf 0xee19c2b837) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xee1bc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c69128a)) (leaf 0x340380600a113c26048020)) (.fork (leaf 0xe615c29813) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1c61ac32863) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3a472865)) (.fork (leaf 0x16224447889) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16bed029c)) (leaf 0x1101b1)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021f42e83d) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 41 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 49 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 44 5 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 53 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x139e6c280)) (leaf 0x1ba2844e895)) (.fork (leaf 0x19a1b42684b) (leaf 0x114a27))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b234464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x173ee02a0)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1c23746689d)) (.fork (leaf 0x2022043c871) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x14785e)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1101d1)) (.fork (leaf 0xea1cc2a835) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19431845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16626c49883) (leaf 0x1388c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x145683286)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0x1a21842884f) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2b3)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfe17c2d81f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ce394718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1626bd296)) (leaf 0x17a2b45582d)) (.fork (leaf 0xf21642b855) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x12ce52278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 39 3 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨(up h 38 [37, 54, 102] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 42 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 50 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13f677282)) (leaf 0x14227c4781f)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1da1b42682d) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1816fb2a8)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xfa1742a81d) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be36c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15aeae292)) (leaf 0x1722a452889)) (.fork (leaf 0x1ae15c29847) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e636c69893)) (.fork (leaf 0xee1cc33837) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x149e8c516)) (leaf 0x1c22844e891)) (.fork (leaf 0xe616c2b853) (leaf 0x112a23))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc31853) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1722d44c839)) (.fork (leaf 0xce19431823) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da39471865)) (.fork (leaf 0x11018f) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1696cb29a)) (leaf 0x1e22c456891)) (.fork (leaf 0x1b617c2e85b) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021f43d875) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17627c4d893) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 40 7 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 48 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 43 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 52 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x13be704de)) (leaf 0x2f05009d1342504601c)) (.fork (leaf 0x19a1b426845) (leaf 0x1ea3cc69873))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43582d) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a6ed2a4)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18624c41803) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1566a5290)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xbe1642b817) (leaf 0x5702e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219422825) (leaf 0x11b806))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x147e88288)) (leaf 0x1822844f899)) (.fork (leaf 0xae15429813) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61d439863) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822e45b839)) (.fork (leaf 0x1021842e851) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1656c3584)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xf21642b819) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1b235464859)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 39 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨(up h 38 [34, 54, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 57 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 47 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 43 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14267d284)) (leaf 0x17e27c4b81f)) (.fork (leaf 0xc21442784d) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de344678c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1568fc)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xc217c2d84f) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1101df)) (.fork (leaf 0x15626c45883) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x15eeb6294)) (leaf 0x1762b45588b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15222414809))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x104177) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1a433827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239c64869)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14d69328a)) (leaf 0x15629c51883)) (.fork (leaf 0xba1642a845) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3b472865)) (.fork (leaf 0x16228448889) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14f8ee)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b617c2d84b) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 41 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 49 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 44 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x140850)) (leaf 0x1ba2744d81d)) (.fork (leaf 0xba1342580d) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x172ede2a0)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b61ec2d853) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2022043f841) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15069928c)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1aa15422815) (leaf 0x2023f470881))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc32855) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16625449883) (leaf 0x11c63126e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x144e82286)) (leaf 0x3785f0a013e2584701e)) (.fork (leaf 0x1a214427849) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2b81f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744688b) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x161ebc296)) (leaf 0x1da2c4568ab)) (.fork (leaf 0xc21642b855) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce19c31827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨(up h 38 [37, 46, 6] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 45 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 42 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 50 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13e675282)) (leaf 0x17e2844f88f)) (.fork (leaf 0xde17c2784b) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3746684d)) (.fork (leaf 0xda1942682d) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x154878)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xba1542681d) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x159eac292)) (leaf 0x1d22a453889)) (.fork (leaf 0xbe15c29817) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2644b893) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14968b514)) (leaf 0x1422744c821)) (.fork (leaf 0xe615429813) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x168eca29a)) (leaf 0x1822c456891)) (.fork (leaf 0xf21642a819) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21e434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 40 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 48 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 43 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13b66f4dc)) (leaf 0x3705e0a013a2684a01c)) (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3d4798b3))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac3282d) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x152874)) (leaf 0x1e62ec59893)) (.fork (leaf 0xba16c2a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18622c41803) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x148860)) (leaf 0x16e2a4538a3)) (.fork (leaf 0xbe1642b847) (leaf 0x4f01e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d42a835) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1822f45689d)) (.fork (leaf 0xea1b434865) (leaf 0xb6565234))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2744a893) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x144858)) (leaf 0x1c22844f89d)) (.fork (leaf 0xae15429843) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2bf)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2781f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44680d) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x164ec2582)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xf21642b849) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca31461845)) (.fork (leaf 0xd219c32849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13e2744d88b) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 39 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 54, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 51 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x141e7c284)) (leaf 0x1be27c4b88f)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1ac3384f) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x185703604)) (leaf 0x16e2cc53897)) (.fork (leaf 0x10915d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623c45883) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x15e6b5294)) (leaf 0x1762b4558a3)) (.fork (leaf 0x1ae15c23817) (leaf 0x12222408809))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea35462855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14ce9228a)) (leaf 0x14e29451883)) (.fork (leaf 0xe616c29813) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e234467891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe619431823) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239462865)) (.fork (leaf 0x14224446889) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x16ced229c)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf617c2d853) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3d877) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61bc35863) (leaf 0xce595242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 41 5 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 49 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 44 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13a66d4d8)) (leaf 0x1ba2f45089d)) (.fork (leaf 0xa21342280d) (leaf 0x2023c4778d1))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43584d) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x176ee62a2)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3546689d)) (.fork (leaf 0x20220438861) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x152e9e28e)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432835) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xea19431845) (leaf 0xb4561234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x13a2644a893) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x145e84286)) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0x1a21c42884f) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2b7)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x14c868)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1b21642b855) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722844c889) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 39 4 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨(up h 38 [40, 34, 6] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 46 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 42 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1428d4)) (leaf 0x17e2844f81f)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x15587a)) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742681d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c4f85f)) (.fork (leaf 0x10e189) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x14a8e4)) (leaf 0x1722c454889)) (.fork (leaf 0x1ae15c29817) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1dc33857) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14be9028a)) (leaf 0x1822844e821)) (.fork (leaf 0x1a616c2b853) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec598ab)) (.fork (leaf 0xd619431843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3a472865)) (.fork (leaf 0x12223c46889) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14e86c)) (leaf 0x1e22c456831)) (.fork (leaf 0xf61742d84b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021f43a85d) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61b435863) (leaf 0x121812))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(bitC h 3 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 44 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1418d2)) (leaf 0x14227c4d897)) (.fork (leaf 0x19a1742680d) (leaf 0x1ee3cc69873))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21b43282d) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x153876)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfa1742d81d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x10ea1b) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1576a7290)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xee1642b847) (leaf 0x6704e))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39857) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa2f45689d)) (.fork (leaf 0xda19422825) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x148689510)) (leaf 0x1822844f891)) (.fork (leaf 0xb615429843) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61dc39863) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842c851) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d639c71863)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x165ec4586)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1b21642b819) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a432829) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1762744d893) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(pinD h 40 1 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨(up h 38 [46, 6, 102] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 47 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 43 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 51 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x142e7e284)) (leaf 0x1be2fc4f88f)) (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1141df)) (.fork (leaf 0x13a2444688b) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14b866)) (leaf 0x1d62b45588b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43b839) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de3b4758ab)) (.fork (leaf 0x110197) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14685c)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xba1642a815) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439835) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619c31843) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea394628a5)) (.fork (leaf 0x1a22c448889) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x16fed829e)) (leaf 0x1762d459893)) (.fork (leaf 0x1b617c2d81b) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043f87d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec35863) (leaf 0x122894))) (.fork (.fork (leaf 0x10614b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17a2744d895) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 41 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1386694d0)) (leaf 0x1ba2f44e89b)) (.fork (leaf 0xda1742684b) (leaf 0x1de3ac6786f))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1508f0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b616c2984b) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2022043f861) (leaf 0x103e003fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14fe9828c)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xba15422815) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439835) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac31823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ca31452865)) (.fork (leaf 0x13625449883) (leaf 0x11be3026e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x144681286)) (leaf 0x3785f09f1342584701e)) (.fork (leaf 0xe214427849) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be3446784f)) (.fork (leaf 0xde19c2782f) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x18bf102ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2d857) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744688b) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1616bb574)) (leaf 0x1622b45588d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e434839) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c31847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x105147) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1422644b889) (leaf 0x13c8c8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 38 7 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨(up h 38 [37, 46, 54] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 45 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 42 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 50 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13de744e6)) (leaf 0x14227c4b81f)) (.fork (leaf 0xde13c25847) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17e6f52a6)) (leaf 0x16a2944a835)) (.fork (leaf 0xfa1742a84d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1498e2)) (leaf 0x1722a453889)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10f195) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14968b288)) (leaf 0x1c22844e899)) (.fork (leaf 0xe615429843) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1cc31833) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619c32863) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e639c71863)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1686c9590)) (leaf 0x1622b454831)) (.fork (leaf 0xf21642a849) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10f1c5)) (.fork (leaf 0xf21a432829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62744d88b) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 40 4 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨(up h 39 [37, 35, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 58 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 43 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 52 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13b66f280)) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0x19a1742884d) (leaf 0x1ee3d4798d3))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a23346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1776e75cc)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742d81d) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x14622c41803) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1546a128e)) (leaf 0x10e1a5)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x87))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432835) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca19431825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de39c638a7)) (.fork (leaf 0x16a2744a893) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x146685508)) (leaf 0x1822844f89d)) (.fork (leaf 0xb615c2a853) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2bd)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x164ec2298)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1b21842c857) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 39 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 46 7 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(prev h 42 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 51 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14167b4f4)) (leaf 0x1be27c4d897)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc2782f) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1857032aa)) (leaf 0x17e2dc59837)) (.fork (leaf 0x10815d) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15623445883) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15deb4566)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea35462895)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1141bf)) (.fork (leaf 0xde1a433827) (leaf 0x11d88a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14c691520)) (leaf 0x1101a1)) (.fork (leaf 0xe616c29843) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c234467891)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe619431843) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x16c6d129c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1b61742d81b) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 41 4 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 49 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 44 5 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13a66d280)) (leaf 0x1422744681d)) (.fork (leaf 0x19a1342580d) (leaf 0x2023c4778ed))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d234464889)) (.fork (leaf 0xe21b435865) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x151872)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b616c2581b) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043c841) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1478de)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20238460881))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d432855) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432863) (leaf 0x11a804))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x145683504)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0xe214427811) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c6388f)) (.fork (leaf 0x108a0f) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2b5)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1626bd578)) (leaf 0x1da2b45582d)) (.fork (leaf 0xb215c2a819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 39 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨(up h 38 [37, 6, 102] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 42 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(prev h 50 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x142854)) (leaf 0x1be2fc5089f)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x181efc2a8)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ba1742a81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3103205409812022443084) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x15b6af292)) (leaf 0x1d22a452889)) (.fork (leaf 0xee15c29817) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea35469855)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x14585a)) (leaf 0x14227448821)) (.fork (leaf 0xb615c29813) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c66891)) (.fork (leaf 0xf61cc31833) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ca38c62865)) (.fork (leaf 0x11318f) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1696cb594)) (leaf 0x1622b448831)) (.fork (leaf 0x1b61742d853) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021f43d85d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 100] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 48 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x141852)) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0x19a1342280d) (leaf 0x1ee3cc718d3))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3446684d)) (.fork (leaf 0xda1ac2682d) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x17aeee2a4)) (leaf 0x1722d452895)) (.fork (leaf 0xfa1742d84d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x18628c41803) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x156ea6290)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0x1ae17c2c857) (leaf 0x5b036))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d432835) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xea1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x148689288)) (leaf 0x1c22844f899)) (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842e821) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x165ec4298)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b21e42c857) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19a32462845)) (.fork (leaf 0xe21a433829) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 40 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 47 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 43 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 51 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14267d4f8)) (leaf 0x1be27c4b81f)) (.fork (leaf 0xe21442784d) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1887092ac)) (leaf 0x16e29c4b837)) (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1121df)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x15eeb656a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x19222424809))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x106a0b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1d239c54869)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14d693524)) (leaf 0x1662ac51883)) (.fork (leaf 0xea1742c855) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233464851)) (.fork (leaf 0xf21d439855) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da39462865)) (.fork (leaf 0x1a228448889) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x16f6d729e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1101c7)) (.fork (leaf 0x1d61bc3582b) (leaf 0x122814))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422744d895) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 41 6 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 49 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 44 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1408d0)) (leaf 0x17a2844e895)) (.fork (leaf 0x19a1742684b) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1736df2a0)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b616c2981b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043e871) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x150e9a28c)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xea1cc32835) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1b432863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a625449883) (leaf 0x138840)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x144e82502)) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0xc214427811) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x18ff1862e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x161ebc576)) (leaf 0x17a2b4558a5)) (.fork (leaf 0xb215c2a849) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1422644a889) (leaf 0x12c651278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨(up h 38 [37, 46, 102] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 45 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 42 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(prev h 50 6 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13ee76282)) (leaf 0x1be2844f88f)) (.fork (leaf 0xbe13c2580f) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1548f8)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ba1742a84d) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15a6ad292)) (leaf 0x1622a452889)) (.fork (leaf 0xee15c29847) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x149e8c288)) (leaf 0x1822844e891)) (.fork (leaf 0xb615c29843) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61dc39833) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1722d454839)) (.fork (leaf 0xce19431843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10d18f) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x168eca592)) (leaf 0x1822c456831)) (.fork (leaf 0xf617c2e85b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1b634c4d85b)) (.fork (leaf 0x104a07) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 40 6 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 39 [37, 47, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 48 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 43 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13be70280)) (leaf 0x3705009d1342504601c)) (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc698b3))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b43584d) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1528f4)) (leaf 0x17a2d459835)) (.fork (leaf 0xfa1742d855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14624c41803) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1488e0)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0xee17c2c857) (leaf 0x5602c))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b635469853)) (.fork (leaf 0xea1942a835) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x17a2d45689d)) (.fork (leaf 0xda1a432845) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1448d8)) (leaf 0x14227c4e821)) (.fork (leaf 0xe615c2a853) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x63e)) (leaf 0x1822e45b899)) (.fork (leaf 0x10aa13) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13e2444788b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1656c3298)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1b21642b849) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32829) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 39 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(finish h)⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 51 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x141e7c4f6)) (leaf 0x1be2fc4f897)) (.fork (leaf 0xa213c26849) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be344678c7)) (.fork (leaf 0xde1ac3382f) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x15687c)) (leaf 0x16e2cc53837)) (.fork (leaf 0xc217c2d857) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x15623c45883) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x15e6b5568)) (leaf 0x1d62b4558a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1aa3144a855)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1dc34867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23a473869)) (.fork (leaf 0x16e27c4b817) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14ce92522)) (leaf 0x1c629451883)) (.fork (leaf 0xaa14c22815) (leaf 0x110a1f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac33863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1a224446889) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14f86e)) (leaf 0x16e2d459893)) (.fork (leaf 0x1b617c2d853) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61ec3786b) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 41 5 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 49 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 44 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13ae6e280)) (leaf 0x3705e0a013a2504601c)) (.fork (leaf 0x19a14426845) (leaf 0x2023c4688b1))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x176ee65ca)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ba3546685d)) (.fork (leaf 0x20220438841) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x15369f28e)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x85))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xea19431825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16a2644a893) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x145e84506)) (leaf 0x14227c4e899)) (.fork (leaf 0x1a214427811) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c436851) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2b9)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1be17c2b84f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x14c8e8)) (leaf 0x1da2f45682d)) (.fork (leaf 0xc21642b849) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 39 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 34, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 46 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 42 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x140e7a284)) (leaf 0x1be2844f81f)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1558fa)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be35c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x15d6b3294)) (leaf 0x1d22c454889)) (.fork (leaf 0xbe15c23817) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1a433863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4b893) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14be9051e)) (leaf 0x1c22844e821)) (.fork (leaf 0xe615c29843) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619431823) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224447889) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14e8ec)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x1b61742d84b) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021f43685d) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61b435863) (leaf 0x121892))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 41 3 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 49 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 44 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13d673282)) (leaf 0x14227c4b88f)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3346288d)) (.fork (leaf 0xe21b42682d) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1538f6)) (leaf 0x1722d44a835)) (.fork (leaf 0xc21742a84d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1c237c6789f)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x157ea8290)) (leaf 0x15229c52889)) (.fork (leaf 0x1ae1642b847) (leaf 0x6a054))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33857) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a815) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x148e8a288)) (leaf 0x1c22844f891)) (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61dc39833) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842c821) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e23c4580f) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14d86a)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21642a849) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434865) (leaf 0x120810))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b62744d893) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 40 3 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 47 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 43 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x142e7e4fa)) (leaf 0x1be27c4781f)) (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de37c688cf)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x15787e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023846f8dd)) (.fork (leaf 0x15a2444688b) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x160eba296)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43a859) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x18e31461883)) (.fork (leaf 0xee19c31827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de3b47586b)) (.fork (leaf 0x111197) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1468dc)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xea1642a845) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c234466851)) (.fork (leaf 0xfa1d439865) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31823) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ea39462865)) (.fork (leaf 0x340580a012223846010) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1706d929e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf616c2984b) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043f879) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ba2744d895) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 41 7 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 50 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3272266cef51e15130e79f82e11e8112d64298855092d12ce5948af48963326411a8cf3079d12be1b38154895b44041029102895741542669056895343348678bb917760702253d0292079129684a8201212d1266890849889430d9c0a7449d928e326a24dcc9d0c7a10b2231c46322551266231912888ff11fc64f449798ae313c6554495865a340c194449398ae26ac64044858fa61e2a23fc48d1a2a123a23acc990c7a0f3a239d0cd0bb2433a232d1150d32445a231d125040e449a228cb030fb22cb457644318dca109658184148847245448981bc88430f1c611441f921e24340de441996ae2f4a11ac235193110563ec841196522bb2207c8111a9e203a206c5a71a2a16a2201cb2115e5100664d890b18ba24f21ffc43119390f8e1b3833287b72c0c3f2881087b30f841ed81ba87af168c2d5808b0baa06fa1eac25b06650f4e1998d0706590f4626584c7037d0f3e1178c98879b08846028c5719010f2e61a8c4f18550f2652d8d6914bd0f1e5af8b6103790f165358a6503810efe58b8b2319550eee5678ad303810ede0ac815b037d0e7e52e8c9c873310dc21e81be8727451c8ab438f85863e821c5c2c31f3d0e1e1618f9c87070b0c7cd4225844a3ada1bfc2251d690df61128eb286f708947584379844a3aba125c24b1d510dde1258ea686d7092c752436584963a8a1aec24b1d4109461288e8a86b70944744435384a23a1a1a3c2511d090cee1288e82864b044473d4321853a3892184c29d1c450c1e14e8e2086030a7470f42ff8502380a147c28f1be50bf61478df085230a446f2429f8522378a13acdd5053e09d46e342fb853e370a178cc930ec50bae4fa8b9885d30314173c54d02950b8e23581ba85930ef421442c79f663ed4162c9f7077e3272161cf9503963e5a15fc94b129a253c4a881c1057b29f45408caa856b08ac64c4295829600b40a8428d97fa32640348c9c85172d945b381bc84ff37ec6fe80ab8f3e02ac64f42519cfe0724740424b9d3a3a7c0dacc99036a227464d42279d723aec0f78c98844b3aac0f98eac828339ac7348ce51c7d04fe09f8e54822304447328e550446044414d829d1cca050470a8e251c6e044414e82811cca05047338e4b1c9a38fc7198e23056a384a111ce2919c238aa0a0ce551c1633547064111857a044414e8e270536386414a8e09051e37e40a082270496094413f8225044645548a98d888447088c6cb4225844a369213fc28b1b5d094613f8dbc849709446e64227844e37720a0c28d1bd5044614e829b05020a3c1488e3b1c7a38a47158e251c2a385c7058e051be637940a08275049637146e38dc11b6a04446d941419baa373c0a042bd853a0a6c1408e4f1ca238fc1508e371c4a385c15ace031bf633346fe42a19c7e38a466e8e2a853f0a7c6d881c51b650a7e1258db4853b386c0e78e1c85370a0414a8e0685030a6c14e828104ea092c6eb8dd91ba237146e38dc11b6a043c6d9429d8522379a14dc28f1be90a5614a8291051a37a214ac28f1bed0a466ef81cd1bc10a3e6f681c71bdd0a3611382811bb5089e12882271b95094613f82511b7509fe145827f1b590a2e145828d22a645446c3428d84463652145c2251b450a0611382751b91089e12882271b71094613f82511b5509fe13f828122a2453c6c242818446364a13fc2251b4109d6113824b1b6d089e12882271b5109461288275229e45346c1427584463642128c2251b3d092e1138da7049609448a591491afd09461118d8c849708946cd4227844e092c8a6914b1b01092e1118d8e844f3674112cc911b31088e6468d8a8443002469d800a842f002469c800a840f002469b800a840b002469a800a84030024695800a83f70024687800a83ef001465d800683e7001465c8006839f001465b8006839b001465a8006839700046598002839300046588002838f00046578002838b000465680028383324c6478ca6837f32446468ca4837b323c6498ca2837732346488ca0834b002c6418008831b31fc005418b967e002a0c0ca01000d05fe4da800a82eb22c40034173914a001a0b5c8a3000d05763e3800682931f0c00341478ef6001a0a2c777000d04de3ba800682571dcc00341238ede001a08bc76d000d044e39b800282231cc4001410f8e5e000a07ec0030e320002072c0030e2a0002071c0030e260002070c0030e22000206fc6c3001103761eb800481b70f5400240d987a6001206bc3d1000903561e7800481a70f3400240d187960012067c3c9000903361e3800481970f1400240c987160002058c383000102be0e78004815b0734002409183960012045c1c90009021e0e38004810b0714002408383820012040c1bf000901fe0de800480fb0394002407b81c6001203cc0e1000901de06f800480eb0374002407181b60012037c0d9000901b606b800480ab0354002405381a60012028c08b00010126043800080870214000403f8102001201ec07f000900e603e8004806701ec002403180f20012017c077000900b60388004805301bc002402780620002012c02d0001008e0028029000d00860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c16874859c8e0743941c7438ba10e0e2a1c3d085070d1c0684187010b82423a380c4a521350e0e7d8838286fb3ebc1be437b9f5a0dea37fcfa906d50d967bb8364868f3dd41a343019ee60c0237ecf6f05f90de676f835d844e3b2a19dce6f053d089e2e6822706f20d747488e6d0675089e1138ebc8b9b395c2d8ce2d1c8109fe6e0827e872736fc13f432187260c842d8913c86430c848a24393872617342d8913a8b9b0c848a1459d8b3a43fc2d990f48b3b12b4884438f871e43f42d990f2871f12b4883438b87161704849438b894a427a1c3c3870b8242421c3c4a521390e0e1c18387058e3efa1c3c5c31f990e0e7e78fd886fb0df41c182c71f790e0e2e18fca86fb3f3c7eb437b86f60df41638fba86fb170c7e4437b9f9e3f521b5c36b06f60b1c7dc437b8b863f1a1b5cfcf1fa50d961c783650bd63e121b2c5c91f250d1e1c583470bd63e0a1a3c5c91f210c061c383010bd63e02180c5c91f1d0bf61c182fd0bd63dfa17ec5c91f190bee17d837d01e23a541b542fb844e3b0214fc29f06f60d941a38e92853f089c75f427f8602167413f82fd053e0bec2e64549838e02fc2a446f9839207a40d681888def0cf40ce82ac8de7072c4f889c48b17071c3c8878a8aaf071c2c5454f85b6065c2ab854e8dd3071c06180948da7071c2a445018bae1402289cc9b034e144a363c1c903ce06bc0c444f58fba13d2242c1c70909124e11084928d870dbc4d846c1867e0f5235fc4bd1a3612fa2cbc0ff038e030422c82650b2d1ae62608cd309751ade4098d4710311aa65758d5315e51a961958cf9065d083e06980db0b4d083664b820d19d2083a073c1cf01cd1a4e4a28c9a8cff250464d467d9286326a33cc93f193519ce0fd89bc8913122464f467183962712337c20718e519ae52c8c9c842f085c37943cd964e0f32334c1cb0721199e55f8c9e8cbf08045a143c98792327232cca61193919560e48188890f121c64f448b8916327a246c48d193d12462488c9e891f123c64f4037838a00da118c231193119460f981d0845b08b464c42138426325a327c20d192d08261048c968c9b083c64b42118422325a320c1c910f90b3e1678c9a85a30b4464d42cd859a326a169c2d3193510ae2158c9c8c7f085c63d443388663272305c42919390d4e1108c80860f071c3c5429184421bea027c04f192d03c61a980f11ce605047348e6b1cea215c72a8e591c860a44111ce29021238aa078c60b060e3954111860b01e20a447228e2d0602167413f82fd053e173417d8dbf197e3702111ce3f1c86088c14840f19c5203c4715463984b60d8c19a420b8416325a318caff0c5f1f94575462b87de0fd40dd462998ba187e4858c228c2f041408081ba8c2732640d38239046918461b880630295183e2b781ba885b3274214842d075a00f40df45cd8b9a374a183c3071cb91196232911a8c1b119488c460b860e397a13fc27f1bfd16762ce8e0e8c0f326c0628371059518161558cef055d180687b8bff21f117ee0cd80af055910fe802843f200d17e679f89531e8117be5818aea8bd73dec1b78f788bc73d347a78f3f1e823ccc6858f2a8bc3401453690068bbb327c22985150921176e08386e3066917661198c98885f30ec61a8caa864b0e9434b85a286132b445668caa85ff18f40ec860884f709f413d81ba854310bc64e429d917e23040de429b8ad6184c2d14281838a1cea128cc9b113225344a0424b829e334c0aa422589921314654413fa00a113c80341118bb2176c112824b051e3a6c128830905fe0444140829b053a39ec7348e7d1c520a8409f8e2b1cd61fec6fe413f9c06385c09f8e291cd2382c09d413f9c4a384c7118e391c9604fc73042ff85fe38cc19281411c8d0c2619281410612392c73181111cf9176e1138ec48bb33b5c764435b844e3b0a147c35b0bb20c1c731828f061239322ecce79060e397472a8e771cd6339c7344307851e392472382a1052309d4717428f84ea0bfc71a4275860e17642ed828f0522173413a45db84fe38022ecc59d1c2117366e7806b1ba117267c381fb1f11170e7e081f71f8517068458553211116ce8768be921dd16c689b821722710c8689f822122810c2617f8e390642167414d8e1485ff0c242d8827f05fd16c62ce8e1285970b2c64d45af993208f402e83ce8b3f107c611459d9c16031c706459b9cd239ac43588650381165e0508094845f32641158081045d164e5818a2a8b1b30fc47c8c2a8b171e543c54587836a031c49d82ca8b0b327c56041ab99361ac40d585839936141c2c0c0bd037d06ae64d81ab0a250b8e23382e285ab0b5464d457f98b615f65ab8c22819f12dc06784bc8af72ff414682e7193915c65a78b510379157e03284288abb21440e0425f84ba097c0dd4557999e0ab22aacc9703b2325c0cb82390421153e16d8197055d152612f809480d701ac64c453b8c2a15b42d145358ace1694296c5d50bae06fa295cc9f13ba2bec61e85279576327a28ec6850ad619da289c2db05a5141e16582d10106141616e81be8a070aa466482ac8a03066420644ff86ce07541e944fd96322c9c65544f790da21bc65544f58f2a2042276c081037d13ae88e86b5223d00ee01d8c9689cf1f7c5754465a22a445c2328c43193d136634b848889ab33c411844d196b62d640de44cf885a) (ReplayFast.packedGroup 6 0x115c355851c932b040c01b49918c4220a40e0498d95fe2baa4c5c8f90841096664b83430c9d095e12b8259195103a607480eb037524ce2f381bf177224ca4c4c8db216926163fc87f70379260664f83a3128d25960a58cd90299258e25e8d1709752566108803109d9251e64f84911996122a4a2c3a3037d25060d682ca927f01a424d4939818a12f249bc90b18ba30ba49ac195054d24ce0e681c0926327cc3384927912a0702491cc990462330c2ec4921869a0a9a48fc7e50bdd245e0ca85a292232c1457d8488921b00e4017864c920f067c3264901818a053247ec14f00aa052a476c8ed11e30a5406781be91df317461148ed82b202ec0a8455d909e1572475cb0315d923a61d085a091cf01e403882a491cb0114471c1e10415108662e8420890f327c2438d25091123860f981c091bf0e4c76e8c99192e3b24424828f1dca3be2398c8a90e611c0645487008e170e4c38546fd900a1bf21bdc80506f50df6402837c870720141c140f1872603c219dc39304fe0cea0a0c39304fe0502382c6010e091c0e30087028e6b201c39a438791520e1a1c5c8a920f60e2a46ec807214d236e40390a88fbb1f743f081bc91b32c4c31f43a793be0e9c64f4031841600c410841eb83ce07ac0dd48d7993e0e9428a8453091123561988ce30665234e2618f4c91a327c440e48cf8c6e06bc15a48cd845a33ec11a48cb992e01341a6876c9193327c22988c787a211fa462cc9f0a3211fa461ce6b10ae39a245ecc9b0d6206cc16648bb84fe0e4c76e8740887310e421d8ca891732c8457a48b795f62baa45ac0a305ba0aba42dc69710b522c621f8ff9115f3f6c7f148ad853a2f22453c6e318450f4e1e98c228e1b154c594860a85f72f7c5e9411187261c3417d8edb1156229c08842fb85f60442455c8491d8d201e8508b5d21450e4e746819f1d1d09fe13f8753072520164028807193d22a683f8b1520f9229e14780f08f971f2c64f48a583c618d430448a3833a082a02dc05b007600da3bbc2390eed1fce07687f29143212c3d081be913f31745ab8c2e913b0ec426386b8912b271c4f3867090e721cc5d048938a32143a3dec7bd193522465a68c2e911f3514409488b90a62154655488981561e7423f40598076016401b48858c6e182242ecc9b16ae31745fe889910ba2e82421cbdf1085220e5188a330ea62fa410544858f5e121243fc1ed10fb0d9c24a487b873a21de1da866890eb011401b487383022e62438cc9906cd21be05681be90db326c62e880290bf11140df485d82ea1a4a42dc0a91065188679f895d1e810a7e31082758d22085a0a0c27502820a7a42ccfe31ff1213664b81d5108d212e64f80a5099611fa424ceef04823bc226ed05509ba415a423cc97037e1da402387a28ff71fec64e4845818a052a421cbe9103e325a41bcf151e3920ce0ce82a690631a1c33b48299e7e25847a045279422149a40fc19d0b5120764e68670901b0fcc1f681ba901709bc13881ba9013098c13281ba900f3e8c1d38fa4900b3e8c4ef8fa48feb174c3fa47ff92961ffa401cc9b129a1ee2400c36702951ffe4a88caa8ffb4134831477980ce1de23fdc9f517fa19623fac5d119511fce1a184fe8fdb253c0e047e986d232a23dec94f0f5a19f20a3c74b145a1ef40a38d45102d1f463c983068f9f0ca467b832e8f9b1d2c42888168f970eec0e089d70b091f1e30a82fe8f631ec418347c399361ac40d986068f7b051c0a288128f071e0c64d42cf859e33c416847b991321a4a3dbc2730ea91eae5fb87a597b22f4a34cc6850d311e8e64b864f19d6084a3d0cc9f0746131c248479f8e8a0a023c8cc9b05b6069c3be478d8a8a03bc287478b86c20cd23c4c5690ace06ea369c46b01ea1b4a3b1c6170ec51e1e3cd884f10291e160e083c513d619623c1c7a9129e1e0624e8d570cf91d5607d87548eff1aac35a8c228efb326c1698cd705a9135664c84d5079d1a6634c8c248c1f15b4307477b993e1dc43b480a508fd1de602080f903ae00da3bbc19904211dd64d38c9a84f309e413b81ba8ee70e743344771847208f41e8476f835a19523b6cc970c4a06743b5c20919ea082a3b4c239047a06fa3b3c0a909111d9608387638a8a143a3b0c5750eaf1a1433b475586c20d0c0ea83348da7030c04e86d287f3325c025823d0c990fde1fb83f903751d4683190650956412481590348e9f3f7c7fa46ff9fbe3fea37ec6fd0dfd1d367a28f588e933d147af47479e323cba3a1cf191e691d061ae8f0a8e7f3b3477345cd9d9a3b822d8c1cb193a27c45308a1113890d761ae83791ded0d76113835d1dc5089e19d82271d9d0dfe604876a84eb09d41bf429f84ea396414f85cd1ce10cee13a833b0b62396a382c7050e111cee86490dc8e73432c86d4737a192436a39ad0ab21711cc683c838a8e5f4144834472da0a6419a395d05120cd1c76814903e8e37400480b4719a006405a38ad00320310e0e1c18fea86cb3d941b247139ece0d92388cf3d1ea11c3e79e8f5282230444781470d82223c021bfce59067509d61bf82751c610dfe7168e4486ef44bc190435ba25e44ca078c0f11dd50bee0788ee8822303c40888eec851f0bec76840f18e1a0d6c1bf837701e20a3c74c470d85f63b52385c2fb1da50c86898832088c7448c2314709a2221192383d10d0c19))) (q (ReplayFast.packedGroup 6 0x2dba546cc41151931160628964922f1a1c48b4c43989a311c6554c3d887e3f6a613c9cd126127e662089f89837038c5ed4c1783ee157260ac0b9037d30466278c2c91df099c12d88ef19352ac65588c9a972b27c45ca4137826e2052607c2290295303657f88108bb70d9c2ed4c0b89ba06fc82a84d720ad2cc65988352981313f457a44858f2a1212603cf3f16e63d02601cb2515e90a063ac829d050206f25f9c19d17e5300640b80578ea6082a01dc03b00ad2f6e5ed81bc97ff32741cf8d430cb12fde3838bea94032c945004bf38d3630f42d148bb96da088c45d4bf1a03a1c725f7d01d094d05061118140899b2db4266411196da04447898f2697db13ac2314beb89d612625f3d01d20492f965b68f1097c32db47874bdda03a409a5edc4d117af226c5cc4bd193ea2e8a02bc057006d1fb64a687ec979f064c32a4bb5808a2aaa5d8c19d0d0e168a5d2c7e512f92e560b58175173d2e4e22b8c22971f1a7c3568a488e931d241804b8996ae18a25c1cc3f13f12e065ef8b4d17952dfe06e80af037d2df62a5829096f7067455e49c79fde271c7f844eb89d64474633911e89d713ac64d493f927e32725bccb5718551a66342869b0d3235f46144b77902a34fc40c4b7385f20bd40df4b7183b632625b7c1930edd2db678282691e0d234e64d8f2b1e6e234a5b5c5ab19de169a5b4c16d02992d9e282860490631aac4184b6393124312157c54f055d2d863a686fc855f14140df80a7055d2d564f5839e96a712fc66b84c0969f1a1c1564b4386c6078c1a180ed0dc20cd259cc19d16712cfe2b58687103d2ce61a688b4966b1aac30346f9832a1be216ac50505a90cee19d8222956303145584b2f941a3ff240fc615103d2cb60ce8a5c963b02ac1534b118376030c25b48318ad61b7c234883091870e64177843886770cec0a088c31ca92c3e34b8615033a2b1c30785a8961722fc32048e3992e010447148e189ae2b644704b09837e0e8c1eb4b07899602ec35f4b018fce041a57ec3011e923d7257cc4b71a4a12e21eac33d07a92b865708c2295e3096c46a430195060c0237eca830df90d1e54183468e272a0c389436595060d92577c697033a168469685a295c3357461649bf8fb226fa56fc7d916062bd2470c8e1037d2b5e1d5866895ab2d5c568cbfd17a52aae0828063006d139e58184e715562baa567c4c100de12da3c5c33d0f152b362298aea959301a44004ac7833a0cf440480a1054d2b163eb898712f92b0e0cd85d70b5120de7a685e30bf220da560c06904952afe34386a708d2099c33b4abd8d2e0a9a341c683042d1e9e86690cf17761e9a55dd005200e04fc42f4ab983ee0702168cc9b06c60b4404182ca8cbf0c2432f4ab3855a0aa41a880ab10212ac61b182ca955f0b7c16c8ca8920b2bec3544903920624140de4aad993a190c034860a95571f8c1454aa1933e17ec0df4a9d9136190254acbe917952a463fb829c951b23e444f4a8b8d361a146154a89818a151425b4a87993631544a8867e95073dac1a88f6881e303c476e8ee48f4f43343d390ce940b2814540cbfd193929f63f0879e8c730cf408381e30c71298e1d185a094bf29b42228c9c94bb02a41a682a714af34041524a4f992e013c1a682128eeb0dbc19a849504b61dd2524c23f047632a24e9c9d113a627840734a458dca07b419a4a438a8a0a524c5cc6306a5224662e88f9187e224213dc1cb01fa09ec405898b19351e2e12d878a947f154c6938998947b02a4153475f8ebe1d743054a39867e03ec1954a35855a333c1574a29820e21fa512cc9f091e333c2484a238aa62c941e886be8e230cac66f83308e1f1c443878f3f1e823cdc7958d0b1e51288657d8af482bb204c0ae8810943b099c19a4a1b8022005c17183b30a8212da50acc251ac230b2509c1950d8d23c68028a83200d1cd6171854511e10dee1c5873486030c041bd40f181e23bfa507c8db216d0df61be8fe8941b0df47f34387a0ee0e1a3d9c10b0f6528163248c9886a30d4464b47858f0a32722b8c0fd0ae123be13488ee936b1b9419f80fb03da1e2a43dc3ed08ba21ea499c46913691d9e64f86970ecd1dde3bb8c96919f07a446747b78dc61eda47bc3a716ee067434d85a2919b159c1dc87728f4f17a4499478f919a3262183c8f70f1e1e9c183446b84e2042c23586e8853f148c14f473f8e161cfa500caff0fb22bba3cbc8f70f2d27f662d8c2c93f7310461449f991fe30924fbc0670c1527ce3a58a3093df41d41c349ed80ce00da19bc341066e32a24f4cb4d187a30b23d9c10d03751d865ab88a68eaf15cc2ba81ba8e7b1d5c3b0857303750a0639e82808f2f1e5c3d944af80c612ba4f2c0ff020606ea4e5c1511986054a398c7310e6927164e589c51951278e57f8aee93c3014c03682aa93bf417c4edc8dd20e21c024eac06909410b3e1678c9a93a701dc03e82aa93a301c403c82aa938b40144e290068ae315c44e986709397401c80284491393178464e49c7a00a348c80349c594da113464e49c38ff21fdc26849c1917e2d6c5e449bf965226f657f8af493772fa45e949b7992e084c660821085d72ff417549b588ae26c664f8630935f03640df499f854e01d415647e78fce17ba4cec23d042926665798d5115d1141616d85048f671ecc18345e39e9e178c7948f32932f) (q (ReplayFast.packedGroup 6 0x8b26d6c0a71b57132c2464aad993a190c0348d1d15590b5616a8c9a9b5315340a6476f99361ffc47987808af703142bd454f84b60cf42a741e784b6079c0ca876e939f154c2a28aec85a30b440df4931939e24c26d3c2c513ea12ea6a5c2db1a95369605584889b4700bc014814c955f11045574da19932076431b889d0b5e367a51ec34d1479367e64c8769037e06a44914d9d8ff21fdc379c3c7037a1bca678c15919e10f364d483cc9b3732640ec863d1ad536660da867e9b2f0d241564d39869a141469c81970a0535860ce853a9a3b34742154a779af62f2a15fcd6114ee0afa6cac351068620426c9c07b00aa12f21ecc1bb07b207ae0f589ec906f3c744698f39106d364600f801901760f4425e4d8f8f3a2bfc40a466b993a2c844fa866a9b1b01f403a848a9b172fa41084d89993a0ef42a08aad1b0f03044064c499892325a6c2c547020e2b226c1ca19102527ce53589f2829305243c04c4782b2311a658c0bf196132de65b8c96813b02744904d578c1e355a2c5c1490b15360664e842b1a420ffa41cc0c71072052a6bfcc9706a2228a6bbcc5d0d6a326c06280ce9ae7114c3544c039606300a6b6c4bd0aa619aa67bccf7192d35ae11e806109a9359e22f8c229ac72fa430a8ad4914b185445245718ae206f26b0c7ff14f20afa6afc0d10855354622783af085524860ce89209a6f0f1c6ac485f829e24fc1db444f889e217a49fcd37127d35362678d37819a182a67dc36f1aa1119e2338cfa958f02ec0a64439886e10f421c44478a0a111c55747e986e634da1abc3570fd110e66a68438888b329c563813f888a04fc6038b609abb23fc6208d2c9a73141469c81be9ab3316c61146f984ba1be26abc1bb04be1be26aac3711935354e0f686e50c111e5e3fb87969aa306d415a4d4f86de200a6a6c2f705e606fa6a5c1a705ad311603483711889351e0d482369a83294c5268d2a9a7b19e433f8d5f193534ee305843514da28ca69cc0a313a534de3518b7c9a6b032c069842a988b15346224d33818a286c30b4d318a82143a468cb5f11a134b66148d7d184923b60778371018a15144764b358c2e2cd25b9cf49181d2ae64ae8ab916e532d614e8cb49a572e8c6ab8b9e99bb283466e4d2786ce3142692c74b10a2204a691c99f037d1e063c08c9a99df327464d88f319dd346e3a588129a33242c687cc5d16f1342e00d8019003a211a684d01317b933fe64b861519f3325c19e8cf898f731ec0fd89c499f70fb46364cf9833a08423b0cc5d0ec133de1a688a299e72fc41bb4ba5930e2e92665c7f1199533c605d815299cb11a46724a89858a27d45444ce58a8a3392677cb29134e1e0c67644b38fe212ca676cc9d078a1e143ad83c899d7417c1c34af186c22bc2673c37d1ff912766a6849c958f3fc464e8fe5158e3fe47ed843f194d3396355893897a3316c5e84ce18282173266ecffd19b7404c5f24cd991e62b122edc1d50bb5335622b82250979334e827906299a315145f3c0c51395184630b8610958f1bfc6538be7118717847f8874e8873230c176843885031f840708280942700540068ac68e2715a41318a1287071c4c1c1436586ca0e0a5f8cbed06b52f765ee8bf098cf2f7481d4be597ba40e2078c0f117c9303e7b1834696873bec5f046b598ce1ad464d427b81ca09ea55fc273168520c61308830936b159455f46398dca18e22b8c0e50ae1189e12d89b484ef15d413b451b8c4e146a43dc56710f5233e4678c98919b115446642f180d60bc25bfc07d16fd2ed657d88b88cd30ea433443e987d22ed259acc9b0a8a031459a861104f115260508548966b151464d8371018a303c59a478b83aa1e2a667c1d703a606ea5dac1d71769322664490cc999b3d243a449b386fe26ca578c33d15e11fee59087fa99972c945104cc980da0a92419c6871065330e3ab8bb0998313343a14cbf95f62bca65dcc39185932e657f8c038fb2300a293ca170a4d32de1088cbd0c99237e46f8be097cf40445f349af935e13024cdcbe313362362639ce6b02da39a2532cb4d05f516ae2d58ceb0b49275e4eb8a65146124ae0b78c7292531fb4495892910e532d62688bc89967222c5bb427783a609da658c371029532be062837112c9312611d8c488b4f169c69885a0826f04dc4084cad858a2be255fc6e3157d136e3b487a289a7415482b84d309b632a2472c04704251a0e64b862511c9146e364851b0d052d3e0ce8b4e935f2b3c01f89ae96230b8c5884ca7a01e2f9a652c37105d1328e08488b6994331742cf4c9584d609b40dd4c8f809e0134515498d8fbe2632646d0352091095e82a90571816136c2698256991734041664607993609740d68606991331348674c87859e321606785049907096c37b4c81899a1d1a63fc4530b030f442c04c7ba00a401c4788a7f1955238682a905709ba2b6c4704445a00a11148034c79892e30ba1e9c8d504d20f4a63bcc97067a07544db4991980e07dc4c848e591ca325a2c0c4c1097a0eb42c04c759eba0c02639c17119511a36062861085bf096c34682df0ded31b61d9866898c72d1417d4683869e1a0a62cc7b306693156343819d0c4a1d5c2d14c538c4a2ec2628c1010182052a2edc33d04ce176a626c5e70bd206fa43ec10710f9312e5a28bfd05f531261a5864e988f02ec4e5427784ee) (ReplayFast.packedGroup 6 0x36c2d048bd993603143e18d01117910b6502822f08591cfe39f8b431dba1b5273bc10706ce0ca272bce57193139d66608afd1c72398e2618e629ce732640348367045d1d9e28c87669ce3150400e83ad1ba939be58d8af715e939b62178497185524061b8890095e307545784a5d8d2e2972733c23d047231fa557cc9f08a622822afc3bd0a9a157a225c44708961412223caaf088d157e64e862b0abe06ea173c06905cd39965908ae89cc73ca46404d13993e114c46487a100e206fa2d4c5a91a261692730cc9b1e56130c7998b729be337c45a18edd19c1388e7118c9c9c87390c64c42d198b60b425f2d01517c9319e80a8c6697bb40545ee4e5fa026319a72ec37d1ffd303e7a58c0e9c733d2c63a4e1181e23c82088c0f1022122ee45d87468e7f0cec39f4e0f86761c2a6f8c1410e7d32be0ea8e10952b1aac71c490f8c2a2a5213ec27d121d1fa632387e88f1b114c3c6497b84d225ea140c0e3050115260808548873700441cd4c2d96ba37c22bbc00f1c1d03960728d7689a7151465742578aee36da10ac6250429095634d86871859094e12b825304aa134a71dc0d710dd364e05d8d930299152623085489b6314b46268bd0996332641b781b51b61245e2ba8916813b01a46584015802a003464a809c9c6726843b74503815e140a652cca5193d37065af83b6994b131c4c0435f86be0dd471d478d8a321e32410c0691949181641081bc8147008400c833f0a0a028c12d860498b323cc4bf8e32932f1b844cb43d9993e14946e04045837601141ec490f802a004c3718c58873700541cd426d84da32541cdc39b18a91216487848490e30fc464e887117fa326464e83c5079201ac67685451a4d136664f80a109b121c61f88c9d078a0f2403583f710e2233a4fdc9f91afa27ea2c9c7530b2528e63728a388b3f317c2cf4e5b911e205a72ccbf517b22f524aecb011cb10b864ae82e119353966371878a9caf36bc15a4e539fe2327438a871b187a2832728c3a1037d393e2218aae9c9b32742a082c897e7075443e4667876612fa2c2cc9f0b0a199c1d38bf29c9707541f14a298dca28a2724cb5711dd391e64e83b307de182a6f9c0e501c237ca722cc97032e38b41564e439c5e1aac22b85809c8338bc64c4ab19306263c65547198d6a2ac238ac7150e32271c7fe4e3d90762c6c3b746d586761732097c12f04951b2636486d519512596034854712c938ee64f8225128d1e366f0878c8b8b327401080230b8938e62348a888fd31b543f44e3798b630ba71ac4251ca9264663989909c6726844be4dd588a637522e2c5411ba516f62de85c4956331745584e318d6a1aac6154e2f834e08e46634e2d810e02441084e1f930e387a498c931037938ae011801f192e065c3b48c769c5331dc11e8c9698c332747f88abb0e350b4e48a857e85970b2c169806d0ed12cc663089ab17f62cc2713c19d0061389655c8c9a98ff150463f4dd3993a0f746e9404b992e189464b87770ee20f4402587a29c470f1c0de89f10ce228445ff4e21873a279270fc79916ed2da602e8b688d532c0c3544e1d993208f46df4e1b874a1772334cc9f08a61e821cbc3970cd11ee664d895d0f71305e60b81be9c330e5c56b499d8096267270bc99f10dd385664f8e138d0a22826d5cc9f014a36aa708c1bf0ed2011c12c4e0f832a005c64a8687133d383664b833d0ed52e0e5a38b829c171a6c3438d2c95a72d646134acb8f5a2b4c5654cc79932176466382349c132d645e94e03969a380a703cb2915bd38165908cbe9c0730fc6124e0180ba092a6ffc1f70ed10b4635a8c5d19b2364416842158472066410a4dfd96e228145a44bd197fa2f426fdcb5717fa2f226fccc9f08a635aa645cc8b059537de07280e11beb2d5c6f9cbfd115937c61348df08b8b171415a4df18cea308a6f7c26911fe378a4bdc10912f60cca6f6c1bf1bd714b46e54de9992e2dc43d187711931287619e8a1c96231ac45884c0581aa03742d04493980a124a6f3cb2914412cce3c98b7689272ccc2494de5858a27d45a94de3869a216a5afcc97033208e465b481d858a2d7c40e4db783b222126dac6971b6d36b634382670ded321e6438c9a888b111464e428181ca0a026bbc0e11b6935ae6d68c9e99b3316c6bb4b499ad63262498cb4912612ae64d38cd8893b326c24e869290730dbc41c46f98ade1be23bcc3f30ef125864b08ab8933730ec4cd4de18a12142c6efcc971bbb1e2c64c4ddb96562fec24947a597ea1e92600c81506a2300263ccaf718f137663b48cb6990b321416b4dd78d6a1aac4fd4dd587a22d4a437c5a910de084263cc42f18f1208648187d10f2620845bb4aa1833a0cf44778aa0864b067431283248ed71dac64b441f883e10826e9c3991ba1250664d83611281374664e83ff198e10ca6e7c697073a35824d9c56b0f8d1b0e36189b305e1373628b85111491372e1d185aa9b9328641e28a1702b9371e16d82390ca1298e6268a63037d37160ce869714ae2dea6e1c1d9192d21be018886e9b83327c1d287669b7f01841e74dbd99320d9c2d74dbb8a8e01a447e48a58ac61b941f888a49b73327c28c809f091136de05382a89b6b0a7453e4db39856163434d8b0899ef0e742d24bcd97fa270c5e44209992e0d340ce8cf719ea082253bca77179936c667d8daf99ea)))) (q (q (ReplayFast.packedGroup 6 0x326c62e8a8d193e2a2c64b8d6303aa2ff41e68cef160624dc4e78af5186a0d9c58c84fd0ede031c521815109ee19cc1208dff0a322ccc72d8a1f0de537fe64b86691a2637040cc8ea11cb50b867a082e11e7d357601180211391336e00c801b139133562f08cda976b23fc7014a419d3e20e41284307930a0c1a3fdc7fb19391eb664d88f30f5a253c5a1467392fe26844a5867293f31fdc73242cb930a2ed208bc2cb19362a3408b460596ae27e2165c1171aba39fc3718631022f045c3f4806b123e12cc0838367148104ae42a88531cd9045e3f2811719361fa45c44117923e39e43f48b890fd223fc4c3811702560d844be81ef00d6325c30981130afe327448f8c9f05960c34235cc9713362d5c47f898716060f2c6ed877f0f4a222c63f8e6719a90b2e47f857f03de22fc64e8b57193e1e9413dc541160223fc4c383610c2639c44cd8b5708a637841e58ddb0efe224c6598adf18fe02ac302805908d6072c13d82ca822f327475587e9193623fc095886d123e150464f8453130e01ac68c8d85160212841b3897d0d36031c05d81ef192e346c3c08401029224740da81171bfd3aae64e8e1f960220820a4cc9b11e60522183c307037905264a781491c3d3aa62a28e889d431d4c32644db83ee136a66acd0b0f461d4c40947e9923e1cf664b85da84e72c042a0845704e61aac1b087e91bc2399c7218335079e016c19c83450c66335439e4e9f99363194401449d8ffe1272744c371108938964fa8bfd174605cc1754e1587e21b7c4d9412b92e604aa165cc9b0376333c0d682cb046915262a48d568b5703742d54de98fca22e2698c8391d152f966738be4972b3f8c5ca41178246045a68dcc9f023e04b409481251bd21232563cc9f08a61e842a285af045e2b1c0df4cd58186335254aca95173131260ed81d91bf52e5672e8e88958f344c563412b8256325a520cb890eca211464d47658aa615144cc43e787ce14543b2412f8d4e3682095c12b025e27ea317cbfd138104be2ed86310257327c0958453123d04ae64f812b025e146458a84f309d218bc4c387e50d8601ac40d883d15bd206e1b788fd108a092c41c876903ee336412881c10ec7219470f462f82562c5464f87e506de261c03581d5079e12c411a8a05036a04bc274851909e61b0c1b7806b16ae2bd441e88451072326c62e89290cfd04be0958b150c5d047e08f812e8d87048c68d450d94822bb208bc117103104ae64f869716061f944c3848f025604ce3d0876882571b0c5c4806b06de07541e78a05046a261c3f28b03091e1b0c095810f1936184c0d6850d0256261c3f28b03091e0dbc0ea806b1936184c7518c9d079e18b431d8235036a1d4c08786150f421e8c48381bf166a04cc5bb8b3301560f1c24383a716161bca286cb570afe1e843bf891f037e2bd46f08b350aa620f474288ed0a1a1d8c59981cb196904ce64f8133172a11fa361c9870fca206c11c86c29037206c03589771d512e56624835504492cd60358825139e05b4480481b83aa04ac3a986c98c2a0832247cc9f09961234055836f00d636ac029807116ee209424746c3993e1dc411e8b0306de01ac23f88890d0a38543d08b770ed220940b38053091f273c0a6434b8176059429f814c8257261c0958e251d4a2474696412b993e1f944c38119025605fe3b88ea1091d04ae74f8e9d130e04645818e25023b05fc64f87e506de01ac75481db09620f3c502868508fe122426484c5074e0e745188a2b02562f044948c9b0c2609dc1e8881b0f321e4c14e811d172a0f1208ecc9d0c661b0c412883d102623ac685834b023a1b2459a481b96061f941b783db1036342c08e882502b52cd66f08d308d871b0c59a818d15d93aa61b781d5079e2814753cb5717912ab664e83bd0a9a2ab274ec98702323a72752cb030fca0dbc03583db103620940b080ed04953a7e3708e9e9d47076423a4e2592ee389208ccb030fca0dbc03580ab07b6206c08c8125104a092a750cb03193e0e8c3bd888910213a7e0ea836f16022872712c1d5193e0dbc4c3806b1c4a34566fd8b57193a2f24502822f079e38743b88a251112345445083da9d3b327c1d286850911389658187e5160207541b7806b1d3a366601186131c4a366274ec6151602365664f89871b2a01ac26584c7195e366441288129b2b289444483a310223654425884c9b330dbc4e78801107223f4062876919361e3c62e8d989d37031c4004dff838237fc11a45138d6a144c2c149e38aa615144f144b3960612ca5f2ccdb11622f926accb5d1ab12c265618b089d33325c30a8b5e8cd72ff4335455f993a18d42af4e97917e2f2a599c98716653a5658089d49d2706f414e8a9c95830d9c5604e918dc639da709cc97193e18545af8e12901f21943cc880e8ecf1d9c64f48b9960622e2747c615176130563218e7293172fec4c542d59936305416a4e8d992e18540184e8b8cfa32c433f49c9957627225eecd091d0e2f72744ccdb17ca3a1e4e38ff89a3f0a8468f842a9c4f325c19e8e269d0b031414a4e819d022c04741c82119313a0673c86a89cff2c046ef4e7d8f16325a73dc1e3067a0cd273ccc97160237763728ddc9c030eb46c04d5387e218f46a94d0184e6265a5a1c67d19f634f20adc15b1c0127f630a819d16d616845ae869b13f907e63b481f90746) (q (ReplayFast.packedGroup 6 0x1eb2268cc9f02020efc34289470316325c5758911013e1d5c02083430ee21e8a22fc4d102010c1e64d818b02020efc2b28c9f0d0a2d7464b845f0b5618446dc87570ef2319464e87fb13ea18bc5688e251be60f145088671060d18463088c968b57075464b418b820216ac59287f111d6040464b83bf0f6e062a2d5c18b188a045a1dfc8ff0afd062e0c582298202300a0c5c18b192e045c64d8b891c2a247a0c5cc9f0e32326c4798699192e045c5c48b57113e1f943d28c3b186a15340c5845f045216ac3b287688453325c08b8c9b03aa04043f2854d11e6227c61a8c3b16ae1e940348c6501de2c0c74d8af50cb2252c1df418b82022ba40c583bf0452031c5808ac893c7040464d8c6511e6325c0df8769039a011c48389e3112a056c6a781c08cb334f43c081b506de331a2d5cc9f074616aa268cc9d13ea2c845fe86590cd62afc64e89f917fa2c84460829d09a216c47044abf979a29dc50b850c955f1da46a381be95131c145444a8d8ffa1cdc4f7870516c62a2667990d714831c0c4fd4a1f941e1ce24feca0f218d1c3e088870e8e0b442c38249fba2162fda0c5cae903162baa101cd9b0a4d07e610181f88453069411449e389a23a4a4d8cb3f13f926063f1879e88d70044235495d9c36327a49bc56b1ab1112e727844a924f008c7384891982a326225ac4b51939217e6458c9a84e72f94139476f993631945204611874618422d5c5ab13011d960778c9f02b202944e5806f11891c6648f8c97176a176a335c66b1939127664d88f30939027631e8aeb15e604242a9809d0c56154c590885e859b017411a42299c66326a08bcc9d0202045c33541018452040447f82cd193e15ac4fd42cd8e32326c16681011d02327470342cd96061c6464d80c502020d8416687e504522d74580856d159a273c742868d10160b445704719859a08a45ae8628859b08a42b5810084531c644d882cd020234041148b828e330b340808b01192e1b943c542cd8452326c44842298fca08a43b78b011cf908a6080876f1d023274218810111fe1dbc1668c9f045227ec55f8c96859b1dbc11489370f1a17ba114c76f018a0d8447f8b01130e08a464f86311b1e375c4f1825b03ce352c493868d0e6908a60808937022e1dbc47f8b010eca3a241b08e851a023a0464b861512ba08a448f81ed193a2ff4062836108a62d5c5c48c230efe1c6408282cd060a38b41e8495d8c2a07b43048de1123d24de08086e5123d249e3b288ec8edf1dbc48f480f81820b9a3b7c101124e326c3b787ab993e07b474c8c970686342c28c8453101e1eaa3b7c101192e18544938c9f193623fc62e89370ede04be2808b570c6e114c0f683670a8a2c1c0978dbd1b6524de08089271267327c22986e507cd1dbe0808c970c2a354c64e811717fa1f9464d8c9d16ae051c5e18bd918b21dba0a3cb571606327447f8bd5028e25dc42e4147828e2f5421689770291249e5468c9a91db02ec0b38150917b3f6c64e8fef0bc233723d5cc9f0a321eac557480f992e07646858e128fa3355445e47ab8d363462339cdcf0a9110b62168c9c825f115c583812e8b8b41042e246118b2216246ec45c58ea217148264605a0821cbc395904d095640ac5ca45c59cbe3a1c63344939cd621ac734446b818a1514308442d878a2d540e042739fde32746738cd48203325c0ea8273085a0d84249891f08a604042a088ff1c8216045ab877e84e70404216827304f72d5c2934273885a0404249801b123e2d5c1b0823d00c208d40d688c1117e23fc3f2877f0f4a09ec371827284f72e242e2846b061a09ea2e2cd331041149e5a48a051791124e47f842d193e124c4ae89fa896b0eb42e24493885a040470f8c9f0fe222da080cc9703aa19cc4c38c9d17fa2d5c08b88ff15aa12d408084930fae1eac5f1812b166637d44f8839f142e360a082c9371939040621688ff16ae32745fe8117130e19cc2938ad5018a247c2a2845306e204043bf8c9d0fa236440678a17143206fc0f98dc9078a042440789ca8203325c6b1823d1b46290c5b4864d021204040828193166606ec0e58df4896b32746fb8bfd13822b54339898716ae1f944768493096a30d430287931c4512d664e88ed0fca37dc5fe89c115aa2d5c33987ab17c623fc6178e23096a2cca476c42d06c2149c3558c9d17fa2b543398987022e03143e880c50fca247c50b8a191b921514672881303e62da41e846058f562f8c6594527885a327464f860512662ff456a88ff16ae310471886310f3a045c5448527073d19ce64e8ad517d2287c64b842d022e23fc5af8673124e1464229884b11da1a6c3348cae91db23fc5ab8c9d08a62fa45af8e31096623b250fcc9f0ce718c43398c96926f369c6b64927993e32745fe8b571bf62b4445f877f018a1f445088a171b3a2baa3e8c3c9073e154c6564673885a1edc302442d885a2d5c3d2899b1936269c6ed8e3d15bd10b63f28c970ce6247c6c280c706ce1504580806911fa3a540ea8b03193631745468c9f16ae23fc54587d112ee37ec2168bc88fa323fc3e88c9b18ba2a3464f8b57151609445c98987174a1e0468d829d126e253c48e8137124d10b6502842d09de2b1a3b7c937186a30ec47f83cd18f23022379ca051b162f4a339c7e5123e2d5c3d2899b11fe32746fd897710da2b546fb862f1602) (ReplayFast.packedGroup 6 0x40d46019041124e18142e287b1a0920abc1bd87b10406213c4b88b7693f30b6464f890b18ba0adc6b38117998e08fc3b48dcd022e0e8c51249f7888a326c2f789f58566278e3718b88938717bc4c5c6e5056523ce64f84530d2e35ac33481be8bdf15f422287d70bdd1aa64b787b8888b40b47ed8f551932325c4248f15056611a43728af10afa327c46f8f1d1d9238fc76e86d519823ca46408445206a383c3f983651c2220dc3358e5317de3fc473a827321be1b8c0ea833d217a42b4255872d19a60dec64f8453033a1a5c58187d91806136e27890411ad619a482487690f621e8c6c5884f0ea628ac40b83a71b4911a62be86a88567392464c8c970afa24dc4798c9d1316136c4e189110a82326419e8b8903aa11a45a789e305760acc15b82b9198e08f464249e38fae2c345c4833d106602ac4858b5718ba30bc6198c39169e1a1c4d3819d0f7227145f487d70f4a2f4c53b8bfb12e232ca26dcc99192e270c49b898b193e325c2be890b134e0cf462e8b7b0156067451a8697133e32643eb81d511d2103e58187b9138a2fa453b8971081e2ddc3a984db0ab927164cf8e450062305c600498b9932325c2be8937193a262c4888e151712270e4748c9a9317326464e8c9f131625d62a083f1067a25d24c5cc99193e114434b81d90c2a067464e8b01130b0cf467f8e0d1cf6267c10f81f91c021da24bac69703b218540ce8c9d133e1554746876b042206fc0fc83ad1ba125960558832926f325c19e8c9903aa1c42488c7d9116d1c6644588170e321ada32fc7d711820a74211865e91e7300c2be48e996021e2a222cff11c72216422248bb993e1a5c05384cb08a6122a176c9c9138a0bb46cb45a983aa0cf40ce8625133a16a2249cf151caa37c478e8f291e66326c71f8e0f1c2220dc5b98c0f092622ea2d3cf151caa37c478e8f331c7e169c57e8e3903ee301c63988ba8cd73c5433548af867a392a335ccc10cd5169e6f88f1d1c7e3ccc57e8e3905c2169a1ccc1bf073223a2130c26904c215fa1cccc9d073206fc0688dd08afb15f464c8c9d113f326c70f457d8afa2e242be87e999321fa244ac6650d7121c647380bb1b5116a619e819d0d0e099c3ab8c55133e16a4728457d9932325c19e8c5d160213fc72582690af91bce37983ce8ff71a6c50a45a9833617ec2d447f986ce03fc40746518bd21942192c6250d0e0e945098cc28453327c1d28515064a08a430747f39c221c3a3efc7e5116d1ef61a882108f6f1d1461384228f63327c255869719d62d8c39d870519e627ec38190d70f4e13c46fc47ad916e328c3f283d48c233f8c3fe8ff913de329c242cc8d0c21107e242841e8f2f1f8c2f746df8fc61b7a3b7cc97033a385a3b2c56b192e3a3c59f80d70c2a0674343826703c60cf470b471986a22c7236fc7df078d1b066198c108c231cb44ef87310c211a963f28b2b1cde2ac234ccd0917ba19c621f88ae8cd72dcc7318c0e8cc71ad43558c228cbf1e543d8465185b61942308d0b10c21124e24989908cb30b746da459f8516167a323cb470c5118464fe85b1943e2a222d3c59b1175136634b8c970c2a06746e781e3067a284c713820b004a183c58788090b4617ec4cf89448453327c23084d8813b03b404e82290aeb325c1b081d50d8113e686f8c6309a508a664d822918ba2d5c57044e386ce36ea26fcaaf1bd5134e856816089a338d46704161a08212ac0b0449d8ad2190c3c4880d13ed117e2a28c4682c31cac0b0435f8cc6197435243078c8e0c1a184c9ad1656262a183c36916f90b2e07683e284af1b8c5928cbe845302740c5c7f3192d045e26f84e3195102760808117199602720b0c731151902760b0811702020efc0c58257013a095c114409d993a370c74c8c9704ee01a41b88afb0139095e0b0818b02020efc64b8e150cd601ac269418b82c21c6408083bf0ad6045c64d88f30316325c0ec861516be095c64e863d00d22b4c65f88b7130a2a442a9810913862a740cf820f076e2752107cd35041e357c2d34257831608a60808e05022d062e0808c9b18ca045c3cb88f3077e05840778c970c2a385464e866b164227d45fe806b1596062c36f825709f21dbc438418b95a6306c0c541618202045c6658101022e0584622822882c3325c0808117059601a40b08c9b18ca1e5c4798ad3197e22dc14e8553162e2c8c08489c3130a29dc5e48e5911362f8c50287ff1a6212720b0cc970596040464d8c65022e1e5c4798ad3053a29dc5f18bd902c22c5c5918ae50ffe0d9c62c896518860c2465580c70cde2a1c5c38b8b1791058608b810119361e5c569829d14ee2f645f18c6514421fe465a8a0517f60d9c08b8afb0a8e03bc0348c9b11e604044b2814f018e0584745894b057e197c3ff42cb8202045c114cc9d0c5e062e56982ca822f04040c5811711fe24da08bc22902020efc0c58307022e15cc2ba80e900d233c42a68116860f0c1c622810103162d7464e87fb16422ff43178ad10b62285c4c28af4860f04041df8c9f08ae327c08083bf0d0a329408083bf19360c1c64b8c9f0316117c5ae85ab0c2213440348c6511e61a1432c897515223a7c3de8895038207340df8b5f17d218745e98a050c460d7c11746598fee1fe42d58c97031604041df830708be01a464d8c650ae615d40748b5d121e2f245af89e3140a))) (q (q (ReplayFast.packedGroup 6 0x326c10fc21f04a73264028873c843f31745148b570c3d014601e8b03082a326464b80510c6206ae72480de80a3014472440df960222ba028cb03007a326464b81d5193e100c6b18697205a0cf4424819d00a23fbc83590bd0bc23f6c71f8e0f1e2a1fcc708899f01322ff47648e270eee1cfc64483d1037e3b7478e8837074613441c185a30b4219ac38d80d1117a2fbc06cc4f908ae225204cc33d16f602ac34b819d133e1bdc5818c9906ce07545098e2719f21ddc26c81bf047e392c73d83a30fca1b6c36785a30b42273c600860f01be24ac03184a080a3326464b833d01321a5c64b833d033a32640348367007a21c46b181d516ae389c3bb8a6300a2227a04ccc9f0c6222dc58086df11de392a028cd41133100f601e8c9900a22ab201ecc99193a026403080510c8600f41de8d1f006600fc1ee403d807a2444159403d9932014438982531932327404c806100a20acc32183bd0a9a10ac01e8ca31581026664c85ab0132014464c8713193a087c1de854106820b8c0d580d9013227d20d5cc9b04b60d8458881ab0ace0fb41cb4253993a0c1a10fcc99013203641598051192e067410f825705663264129890b0ec223a2129c9a70f6a317c48587d7161a19f41298b8884af326c47482570bdd094e1338dad04fa258210fcc9d16021c4c3218d8509c601a42a38367155e35346c340d98132036464b82530132014464c8713193a15044da83bd192e2bc464d833d033a0acc586864302161ecc406849d0396119c72683a716ae392465088d50e8a087c6c58a2a84a7326464e805105662bc412989b51936229419e8b5718ba0f4a129c33d1c920caa06ccc99193a0264028832481330acc64c87df0b560acc8358b0d1fb6326464e80510c8611cc7f890ad1c7e383c78a87f31eaa0d94129902b120a328c3cb898d0a9a2b244ea806906ce015404c871307c5026686f829f004635741d78c61013210ac5f780d9192e3b2482a819d067a1eb444184ff19363ca424989cd0b4e167c820827287c7327403486430a9a1fe4723855e84a70acc5868c99193a01443218905194615342738ac900d20d9c12989d500aa09a41338d03053e325c6128023033a2ad404c8882856732741598c9906ce01441f0c643192e075470e43dd992e06741cdc33d03aa084a139c2730c210ace1598051073332643898c9f193a21ec34b8c97142606ec1a0cc9d0c86019c1f98e4c85670acc64f869700a21f645818341003e029c4758c971ae60d7e511819d067a33221a0cc9d00a232641598c03077a2c0c3ec8713193e1a5c32188eb08a235cc013cc97033a0cf40ea8a13068206ec033870d0856009c70682130c4608e43b489af08822e3a1a0c39d0a690ace1598c9900a20cde64e83258e260c1e6c48d84856732642d58c9900a2327c64e854d00d21f9c10ac21506ce16f214fc891037d094e3f383e3067a325a10acc9d00d20d9c47e86970c86325c0ea84de8133327447e8d51037d01de1348b0d0f6e2aca028c46904a6325c312819d193a326419e81d5133a0acc14f8541096a01dc1298051192e11a464e83dd1932150425a8b5718ba308c134819d067a18940ea899d0ff62a844cf85a10732106c10a40779936096c1b0850516ce2c043c8877d0b0606fc0d68cd7013201dc171866700890a7e14f8cb90af90a7e64c8469053e094a159c1d507ba019c0868874853f327c1d28697193a0f742a088bb0bba1324262849f094637446e9843b03360a7c36886dd05650a7e21d829f060e0ace7248439066e28d214fc341053d09f669287cd06a22592028c2b304a6325c312819d0d0e15f464e8c9904ce0cf40ea8dad0d0638ac7148c771066267c2d481bf047e02ac028804900860e846028c530b42037c06883250a3609f46e9853906ad0c96706875303aa0cf41338a010fb22bfc6068963138a1ad432e86ab06be1dd435442b3993215f41298c97193e18941d289170d0e06742d0839b193a099c19e81d5064a284c4cf85fb133a0f840228399021a1142129c41f04b632742be844512220acc64b819d083e326457885c50bde41047f88fdb1e2a38fc764873f1e3a383c70888371712398459787f30706394c7958f330fae130c4248b57161a42f48568ddb14421b0412984450afa24444c542538f4a3b7435286d50f0e349464084a9199a3f8c34c86051ff2094c578819d193a19644938769067a075418a80690de5094e815827321be2bc40ce833d03aa0c5436886dd05be197c470825300c21bca32fc7fd06f61cdc3828cf313f61c0c86b8b6319d6412481a8ca71aba336c63d8513197517be3eb8b57161a316c5698b310afe09843608cbb04aa197c21187451cb21c622e2c2b30afa11143718910883f0acc2be84451222326c4f182b30afa11144888c9b18ba326464b8b57193a0cf40ea86e30dca338c1e9c8a707a609a4488854116ae1e9462e8c97033a2c3464c87d90a121fec18486c119760a9c44580ab1802205c5f487450ea6106420f87a3140a273440e821f1a7511164fb84c3205a3f6c71f8e0f1e2a1fcc70885ef05663b2439f883707063c7464c8c97109211144e18edd0daa19ac7298bef1fe22cbc66090df16ae15f43eb819d193e1a5c85e8c9d215a0c7c19e81d5062a1b8c36886dd05be320c32c8b7b05da02ac4fc8f2b190233347f18ff9194e) (ReplayFast.packedGroup 6 0x1dc5ab805101c203f4650891507421ad40e3803d123e06ac64e8557192e031c50d8c990ef2107c0dd4077993e2cb464b40518356247c01e80771c1632742a08b89192e326c0ce8de119320d840ea8e410876108472483f9014606fc36886dd075a014203bc341193a15045ab82691216326c6f083af0262072c1a0890b19361b4c6f08269193a150457f8c97069a067459c8c991196333c40e89cd087637444418a5f089e34e403b859516bd04c664b829d08460f8c1a68bc9121e3264502820907d23114098898116ce0eb43af43af993e37bc64b426d84da06fa0d5c03d192e06ac64f8b89193606741a08a5c835722dc1ee81ab122a0eba0d5c8b71172379c5c48c9b16ae198c64c860706e206ac01e443b869a08f4472443986820b4a210c25b0ea9027604e803c883f098c4a044038682284a1fcc3410ded028e051834087e7245469643ed992e1da411442b384ce0d0401e82b3193e378c64b43e9992e011c10442b385aa00f407682670fbe325c10f41ab993606ac07780c508be0aca1f1c3dd007a078c51c8e4887bb32641e98c9b0c4e00f21e9c2d517110efe133826904b6037e06f83bb98ba326a165c33f05950ebe4688df484af0cfc12b43a1922a308a04ec09d072f0cfc34b80a9072e09b464c85ab198e0d9a1cbc08300fe0a921a0c09d007909b6042826c85a7202449a81ba8537027413ecde3073a2022136c0910549005634380148117022c281409d813a326212bcbe911c508a61cd8c968357003c2354101807209f201ec03d1c91037e12b8c22807b06ac06f803d077e040464c403d84da00f414f81ab01be09b401e8b4d17be02fc1148a6505a606ac06f803d0c8e06ac06f826d007a2d345ef80bf192e08a414d8b0314ca1f945758b81193637f44bc854f0efe31fa169cc9f0a5627a43ca8b8d0ae10a7e6258c9c85370b4c498426d81be247c12fcc99192e041c1b3833d148901de0d3807681bf037c64b42579af230a206fcc9901bd08a65a88e968357325c3f481ab0fce087e4578c988357326464b87e9032f075474840bf91822f2a03bc1971b8d01462258dd0807b326401e805100ee325c4df8c49067a327c34b842512ba012a03bc051007a32640d5821f192e01dc05f8b0d07d218940ce88d10c5e37dc56a8c4916ae37d43ee8423144e2f8c5ec81c70f2a155c27a8c01018e35fc3de841b19862e243608c2319361ad462b83710a8a13dc42f821b120102fe312819d193e1a5c28a8ad518920fe451388f311ae08e405587bd07b501de64c821f00a2325c1f48229161a0764312819d035600f446883f904ae2d742b5856d0ade183c31486171936097c05f826d1932087c0288c9707d2095c5ae8229035615ac3148c9b0c1e071c0ec8625033a0fe401e88d118b60a7c12a8c230fc201dc16e8505074236c44d8426d8a8a0b8c74486e9190e01ac05586631226108c3ee874514fa25b440842579932325c0ec8051043e0fa40d58b5704ae18e464d42578c4a06743148687053609b41d0833d0edd087e48f81ab9932325c0d54051807a381c64c80510fa2087c5c4821f04ae18c416acc990e7909f601787a284af326401e8051192e095c13e8c9f08a615145838d63059b075419e87771c4e2514577427d843e247a12bc21f1bd200f210fcc9906ce01443e88c9703aa0cf410f8bf311aa095a10fcc99192e075419e80510fa2087c1b388b7194626343f1897b09fe108210fcc9f0d2e014464c8713007a094c10f8c9f0d2e32641b380510e26158c0f686db0d9e165c30185f1119a2b0c4f281bb0076018c4ca83d11612092c47e834b014e058c51f826189161fd41d388430b25094e5fe8b57192e26ec0ce81d5067a284c5778e270eee0e8c1ce81bf13ca06ec05388e7054a01b4257421f993e32641b380510e2600f4058cc9703aa358c24a8e2115dd01460588051007a326410f8c9b060e12ca10fc25300a232645c4827c8163014401e8c99043e2ff45ab82d5060e37dc64b89bb189218bc0ce8341161a23446fa84230fba382c0e387950aae3004063858b016237dc46884230c5e1f746fa85570f2a2c345fe8c9718922d5c4dd8bd306e2316c1758e251c6e0b34130857f0b0e1f2c33288f713e502c62a2866301623174314893b152902c6303846b05c606ec25b80c901610d0610f803d17fa32640288b5705aa325c62489bb068102c605885a2859b1a5c0ce837116ae316c1758bd1036a098432c839714c608f41664397833a08e43284341993e325c47482df0a9e389c67c86dd1b9a23ca183caf1192d0b560288c99193609f45c4873c84fb041c64b88af17e6095e1348760843f014401e8c99145209f4468825706e21be464b819d1ac607642a2846b05c6087c140c2691216108c3c88bfd16ae03940358ea91202314430b890d07ee183c70c851305aa06fc0da807b1bca2e6210fcb571932014412b8c97007a358c140821f0df211ac17180c50a8a0c1c0ec819d06e2308c331832599b2217c19e821112b2086c6c9421f80a2326410f428199320144514803d04fa316c1838257192e358c1b888d1161a15fc21181c50e8a275c3398b5705d6389414080e5036a07041dd806b1cae1e6c2fa8584860f095c41880508567217c0d38734853f108c69b427d993e325c6e78c9900a2095c139c6f908d6152212bcc9900a2)) (q (ReplayFast.packedGroup 6 0x157c7a3435d838e156c79841c7838e156478d41c786ba0de478640e38aa62cda04ac1c701e6027c13880948003000407184708b3b31a43df43c38d760f0a0bcc6e702f111962ce84648c5316743844627a196437230fd0ab2175184679d8f50864344b4190460da25a44ca232d11308c9181e887860c8b3b43ac2ce438fa1ce0e3a256d0e10959181682185fba05e17ae80f85c9a012170e7f985c19fba0b1e16185c10b863e9c1638fb68b87170c7e245c19f9e3f42161c5b3058617047b685eb1ef917062e48f8a8b673d5c2b4cf430abf3cb42adcf170ab33c241bccef306f112b625690fb0b6643c2256c4ad2209129625285c12119129625290988a93252c64e894f12a225342ad89eb03821d6c52d85490abd141e2838c9a89db27ac2ac439183960e420c4c1c90ad2064c0c444e7974e2ea427684e68beb071c04f8459012917be16a8007145d07460f985d7035208e40cc81d08bcb031c64987ba8bbf296c64e4561840215822eec1f31165174e0e380948703081432941fb83f60e02264c4bd07a213242628249049a32a22e2cc5d121614d22d4cc9903d206b415a459f84421b6c37d459586de154c420814c8b171d4c518458783ee06fa2c2c93d193502360e584550721022e046808b05690cae0f1832a8b07174c206457f97be28ca1ebc56307ad15f664c86370b5e0f44119c1a9047208ca2bdcb030e8a28aa2bbc1cf037d15c62b6839d0b590e461d983ef0721159e4a7894d0789157e53a8caa8ab7327452c8a610eb615240e08a711955152653785488ab32ee45d14557a19a177c867454994e6070229cc7d30faa06f229acd6f185514ae029806d0551146e07980f70375140e53d8a85038113e664f8a9289eb0cac19a8d0d12f913b643388691955139e5d68ba9174e2eac0e0886110c632aa271d0cd175e433a26fcad915b60702214cb5d179108ae64c8c9d093618f423a84290456033427643ed95520fb225ac95b12aa32aa251c635094512ce4af8caa89470ef421a44a18f52250a238c89b08e1127e3ce8c9e88bf2c0c22f449d8bca32a2238cc5d078e11be5ce8d69174111a6682832a88bf1f94576444b97522e9c6554445954e108a21dcb570873317444c8b9888432e6c6be8b9e883f1b8c22841b98c9606e21fccaa507f1100e5ab8b9918ba031464d43f9954606f21f9ca6714d232aa1f6caa70379081e10386c487d332640d9863705690f761f583dc87c7159433b43dd87ca06ea1e9c47108de06ea161c2c31f310f0664883c0877f1fc44be42c9993a18d416441b7992206d40db43af88aa131c1d584be801731f400543a198e2002a1c6cc6f00150e26635800a870b2d0400540079416001a1a0ca09000d0b5650380068597280c00342b393fe001a14dc9b90015000e43c800284db1f24003426b8f8a001a12ac7c1000d086e3998002800b001c39480048387001c39380048357001c39280048343001c3918004830f001c3908004830b001c38f80048003000c38b800080131bd400441838de200220bec6ef001105ee376800882731bac00441318d7a0022092c55b001104862ac800881c30e3400040dd8712000206bc3850001028e0e18004813b061c0004093830a0002047c183000102360be8000811705ec00040898126000203bc08f000101ce046800080a30224000403d80e6001201ac035000100ae0158000802b00f464c805101da005472488af192d014664c803d00a207b41658e4880a31f941598050802b326403b803d0116035c0458b59039632641a0803d002a028c64b4015993a2ff45e9809d0d0e325c0208cbd033a005464a899f199e1d5c06e40d79712234464d80e0814701dc04589cd16b232641a0803d069a028c009800f04d6074c0c886870eae2f3c2bb81a101ba211c4658bd3075a28145fe80d7191e28cc3d1844f043610ac2a640d795f601da051cc990116072c01e8341123e1de400a81ba8117022c05180d719360f4a06ecc9717d22f7c4218e3b1985035e04580d705aa028a06bcc990682022c01e83f3192e1a6c06b8125193200f4051809d022a048406e8cd0824b2b54070cc9d01ba311206bc19d069a295c490408b853a022c5ab8bc91712326402880dd02120382045cc9906820a7453b803d17be325c04e8041033a0d340928be90d0e005466187571086035c133808a824b00f45f483e881bb1fc4028408b8116348a051c0770fee22da03bcc9700ee0d0401e8c9f04ce378a04ec03d17d2082203bc19d193e1a5c03b8c9f007a0d0451e83be80ef00f406e8047068201dc1a68c9f0152028c0ce86970536100c21c8ca5054a122c07e81bf16fe0274080c5a119ee32745f48b5d15a103f66c682a481bb327c01e8341033a1a5c03b80a30152100c1a684390536251c6e28c9b18ba037406fc2a51b1a0fb464c40dd9bc6037406f8c2d19ed01de5818c9f0d2e067401e80a307b201041a680a9068203dc12b81e100ee03be28c8767118a04e41d383a300f628ac527810104d901de01e807681c3326c1b8857a81bf378c054834d04d2371406f40a3993e114c01e8c9f00ef0d046f1825b1936317413484e71845014601e80510afe0ebc0288b570682316c12a857f04d200f448f81ab193a32e44de8c970aa62484077812513aa3262028c341007a2d5c02880e101fa24546508e0b1936) (ReplayFast.packedGroup 6 0x137a0c0c18117fd22562f58ba308de27ac44c81c085d731941754893913211ba402c54510890bf617e81c08fc7064c37747b797662edc65544a58fc61d14408447180ca2652219c75d0f3d088e2d98223095640aa1c9c92f125a2e6213fd0bd218210ca111c7b704462db454184a5100a09fc1c9847120d9156e3db855a86f3088c5b683788e3b1edc38e44a78f6e129a113c223044d0dae3db822316da2a0c1b542c384462db4161455984462db42ac435d84462db41ae470984462db4384470784462db438341c796da088c0e3488f8f6e409232ac7b7204d0d261a4823b042113ae14e8bd485fb32744f587851a860e7a05cc0b90299068e0d18654858f2db43db8223058e156c4e382fc88c713ac31484629117130c79447479e963c543a3487987a2327a2e2cb570b89178e0ca8abc80730ee425d402d805a00e425842459e72178a121c243048a089243bd00514f6401a433c039037d21861e8848a83bf07940ef40958186116404a485f86c627943e748438fc623aa40ec55f0b65191e3728646902f1da4326c1990c99201e64e854d00d2327431e83df0c15191e08386468ff73c7c79987c48fef1d145818a3086570cf4133832a809f013c0268a308fdf031457c47eb88aa06ea3f4c4570fbd1f9e4ed90b08fc319444ed47df87a2227425e80bb037d1f760c985a2836306c40c442c795060b1a161ca8305850bf654182fc8fb7115456b4681810201fc108467b8cf61a04524475f818a1d7a2e7c1b30b9d1ace35386b31855143e28a84530a1d1f4e03386628fa30fb40e486de8f971aac44d8c9a8f930cb423487168f8b130c7a447c1973235d45cd4433a1a6435427190ad0b810b6e16d82ac854332742198cc505411efe8028503200d1eee430886709511ede80d87af88b62a5c64f47ad8d36195c61542138052084a3d4cc9d00d2151c305479d837e141405389d288d311a41964701853a269c3eb897c8c3f0a3415a424d88b613e2122c245049a0f422aacc97067a155217acf3f05ea3d021c5c38b11b6187a115c22b20b641ca115c70111b900fe01f822a8dbf18ac0dd860f0e6915e636f8c9a89cf0fbc2bc40eb80c603aa1c8c56d08aa0e741c8440b8816326a225c44b09ce264c40a46798cf2326a3cdc15319be05323b9c3670ee51e5e152819d192d15e62bc88768c83221c32046d396ae1b4a34cc10b0ba503ae07581d70d3105560a88cc502a91e564d3897c8f0f39ac734816680f301c403c477f9fe2294c7f7444d8892113465445b38b6612923b9c06902991d9e0348c9880f301e41544761993207b4393475f86c605423aacc9b1e5217e47998f48846708cc64c43d78d2e0e8c1eb4741993a0a8468b84ce8e6b0ecc22a8772852b154c59482948aaf03fc399449da19a433c2ab849c8e6703042e94729877a1ae2393c63d05691c96688848c8e472c1457d848c8e430b1435c471f8a9a3272030cc990e3e00fe64e8c9900c218f4267803f08e9135e0e684d7037d1c7e034822a8e3300a4125471786de1a4a386c3710569193e053848c868328cc0a283410381180622980fb0a82224a2fac54d018a12da153c20b010a193a043c2a7010e0aaa14bc0c30be90a4e3ed881484630a5c14985a2835332640d482390461129640388a9094912b630084ac86f30e4c13f83791ebd0a3e1c9828e844f09fc1c9822686d709fc402839306d64112163c393100a09fc16342c384fe0e4c40282c28ab30e4c13f855886bb0e4c13f835c85fb09fc1c9880505fa4082384c27f07260de47ac4707872609fc3a041c7872609fc0e38f3488cb180423246298c0218a21c7c601071d187e403861e8df725a44b381c08deb154c5948b25193a0ef425b46f1838217ac4f58b9e8ddf325c1a181e304151bb654c8a9b03791bae79f82f91e81194664f902d09561942362cc9906c206cc2ec4499a01e404421f8fdb0e9d118e231870709321b1233cc6791ab61612373cbfd173227c4456440b934e242420546df929e1ea433f46d38dc614d2324c63d0c920bea362d13506ed05d6076836702e91b0664b80410c2a228a35ecc1f183a2e620f7c1ed03de2f2a35dc553164a1302322c6450c6e2f4a352c7eb0fde06f234cc041006d1a0e428874b0f9a223a333ca7917b228ca31fcbe30c7d0b2e51682cb1455198e3a9803703c2325a04bc0b7012d191e1b086468cbf435c86c8473217a430232ed0c121a5093e777824f1de1194e3fa869f0b9d194681a8567a092417a250cc9b078a159c250440b8f5e1612204c4090816082a26fd05509be415a0bac34303aa0cb20b5c16b02ea108204bc0970ba5192e1b3864783da0ca231cc1b50b0918c61e281c113b215fa302c17502e61a4a2fdc9dd028b28ac0a28a3281f3213c3cc881481eb03d407c81ba8b930f144ad85c883bf077c0dd41918322074c32a42498fe2261c427879916062052121c24304920f422f5cbab175a07022e4c3f312aa0f122e1d0af2185170685790be894b429484084a48b67416c8364569a062412a2afd0312089156e805902085870b0c7fa4559838e3cba113c2271dcd11c6238860520b911c61b585fb208d0dae1b585eb20650dae17e85c920450bf616385c320190b1e16185c11fed0b0e16382fd06d60b0c7d542c7858e3f8217ec47105fa16cc7b8447186f215a47ad437986ba))))) (q (q (q (ReplayFast.packedGroup 6 0x15946f6441b8ea6106c518446f8d6a1a9c3e5846e922f1eec38449098fca2c9c47548b796ca0a2c3ae8d76916b185428048a98db222a2281c503146522a62a18290912f2304351c8bf07d91a7634e86a29117096c19f88b490f3007c00c824d152621e44b14707898620a464d450f8a8a143a380c0f1051e3b22297cb150a5d084e1098c9680bf017c64e40b990ae02e21fbc90b0e0107ae00881ea83d307a41fb41c78e0e071a09fc13f19391b0654f824d1526364464f41a5834a1b021f4c3e9193103ae0758c988f2f2ff43cb44cd96261332164c2c919390dde1ef892c86ab0ddc13f427586aa09d2180c301192d219e2a989308d8b029c3924247803a006412343fd8046007c12343c39932075436243c187820f0c1fe48198e8a0fb23fac3710d6d13765fe84dc8fc72ff427546cd8d5e1a8452446bb993a0fcc27e83c88d6f03145214463a1a6442c231468f8dc226ca341c60f0f8d000e00189088c9f145c28887f48c63158c0df852d0746244229cc8ff187e30aa165c1bd0a721d14165855d102518862b187f50819085e36682168bb30f1444b86308a0734fc51742138ed206fc10983ce89cb327c34784e50c9d001e00382d5146512de0e08503112d00f62ec803d05690f4e1268a9314490aa605382a8802f005c00883d30d5612da29fc6b71032204c0558b150911133e2ac862116c112b65818682875323e40afcc5d185505460af853f02a1071e0e38c74859f154c59084bc854322dc13f85c30959021664d80c5059d017e15084cf00be01940df83a9037501fe03f80850f1d18fe1db80e88b532a4c64f83a30c7d03a607481bb00c6092a041cc99037e1da40418922881706d42054567898e0eb435d442783660dc416b435d8ffe0d7211bcd9b0c7a0764075858107a2109c4b185a9018618aa0d3c1a7046d0c060ec830081d708e40d385d8813f03a4075809f037509fe85e90b3218209fc86c85668f37326431e806912411e5e64e8a05051a182c68e474997be28aa13ac52904e90ace64b86150fc5001e1598007173910fe64c81d5087d1c9664f872509150ee605d88a90f3501ee037879b00f601c4245406f80a601bc245433b88aa0ee435c43018c2a1dda106c3bd159d071e19d870b1dca232c78f81c7041a0c02384c709219904b6094812d04150fde0dd83f715551d0e2b1852d103d1b064ab85c8849f3f6c48b40a18142174a123ceef1de2326412782468cdf261c34b80a706a21e5a326c48b0f5d0a9e3d182a710cd18fe12684c7128d188e64b834d0d81173664b83d10ee21932266c98f186e18fa13ac62304e90d76217866e86030cec3858ee51196173426687431e2a0d74180888b0e9116960cd85d70b490b262a682c892630b14526860a925f2fd45ea437586ea0a4221fca490bb108de0ec8769046d04fe446843f027d24861b885a8817302e44904247848e06fa1f4c37107d119be3378caa83d307c40f446a38d4632a2496c61b05fd034e06580d3086907a60f481ba8f5301a42a387a914da10d2275cbdf168a13aa3fdca0d0ff524860b681be923f268434947b58f6a19f21b5d0130ca9088e1b582228ab31f542ac85f916c1086e10d8a2a922f32747f785e11145245655d81cf0f7d1b4e62e86d2922731440dd4873974221cc30281c0922318540ce86970b5923d606086be91df04241a88b76918723bc7354885946e2e8a310c6210b351cce39987be8c1b239c073443f9fe232747f286f11ff23f6c21f888c8657078c1958cdf12090c8630683208eab1d5463a4881833e2c2a3fdcffd0fb7404c3a64377a166430486c870308ca2fc41bb88b7095b12b423990d28f8b3f6c37847439e2a3c743a187c48de31bfc44686f111850d6e869835a8fab3c54303c35d16c2222c303471d96b623ec44044338faa10ca306cbed0c19195632a871c8f6f195481d474d8caa40e20c0c18119390d261a48c9687af008400e83d6872b158c0ec861511090de61ca87da841b0de410646fd8e9a1bf2384c7b7219d0bae44d82ea8c0f1c2437e40b982ce02e21bcc6070ff50c061bc83008cff326c44d88f50cfd0ffe06883fe9213044c0de4905867a099c198474d8ab2130c3a645678e060d6a1c3c567070d223e1a887a28de3404444746078de23d221adc465095a2fb4303835b17d60dda47bc1d316dd23be734892a91d31e0c40181c0910f221c5c248e59a920942399c1f315751bc62fc8f2a813f027c3994577a19a433c25485e90bce15da161c59b058506064f581811745070e5d589eb1745038e1c2818d1056038a002c0050342070c37848e1941e431246ec339066915263ff8b1f0a91236e7fc888c91af0d8c1ea48d190120cd23e2c20d0f8906060038180868f3d841a348cb9df22f820eec1dd03612236807888e8bbb01b403e8962855722645d6888d129a1772154c2a919d20aaa462c4cd1e3d0f0616283c0917b0bec5e98be90b4522e644c8bbb08dd22de3038bea883b325c312841d0415126624c888e916732741d6843707fd22a603d84be841b3c7c106474783ee166a106cf290eaa3ccc3a34033992e08f4019820c912f1d2c51648819102225c58548a79146157a161c2c3058e156c61e48a38e9e156a44fcc5d17b5137e0e785ea88c70e3c23144dd97be2f5224ccff1193a3f947fc849889af415482b84dd09ae) (q (ReplayFast.packedGroup 6 0x33c1678af901ba27940e4818f07da0f443a28c9900ba204c05c814c8093012444b4081954e0a72024c115043a009401a832706460c74084830b0102045410e8025064e0c8c18e831302120a4c1ef8d211526327c0248a93193e0094149845b07de146c159811b01e501265818aa90f5e012447f84ad0492261c55c8ac5193620f44158c9913022ddc40983ed078e02ac64b87530c2a387411b85cd13361c7435a87ad0c9a0ab41a94049863a00941f78115006a0c8c084830b00922c0c0e485e3032a0fb42f980ab1302209c6004049837601240d8408181da03fc27c8aa916ae02045ab8b0311fe261c5d2899b010623fc5d2898716061f443a289811026295409180e3167a0dfc178408394ee37ec5e487a517d228141468cfb01061d4c3a2820b11020fb2041c18d10260574071838505362cec655859d0796179407d8a86810306c434b80a7192e067437b823114ee2f5469083ef0be633fc49a8bfd0062020464c808307a224fa156c1c1074e199a149c4f9192e29dc5f18bd9064e0c8c18e830b06a606c40ce869704620ab208ac10911d503ce64b80f3193e00d4191831d06160fbc36f8615126a0acc3408115008e231a10ecb030212072e6b88aec8053326411e87a3005212c202bc68507c500965498c9f0d2e015c64e802501da2a4c64f8323063a0c4c084830b192e072c1d383a5073a0e8c4f28b030392064c55383ed0e8a35dc2bd874900d62fa4437899f0176261c4a08da88397325c1938323039627945538aa9053a08745f4861514ed08763ee8bdf17022d3432b8bd48397015c64e8a930e6a327a02bcaa715520a745498c9f064e0c8c3f18dfb192e18543048dcf192e185407f810306460c7418589e5126a064c108821d193100960128c9d084a0e4c02b890b0846326c0e587b303ce326202bc025193a10945498c9f06460c7418584530526326464b80570f660e7456b8d630d7a0efa1c9c8c108650a4e64c8025193a22dc2128323063a0a4c4bb829d192e072c3d988f703262f3c1dd8c9b0d8e06d437385850d262f141c94293804a327445b84251526327c191831d02120c2c20587b3192e23dc1dd8c9b15160a4c3ca439393e20e4a205cc9d03961f8c6fd8dcf192d0a4e4c38c9703621bdc0ce823117fa2f5202bcbcf11ee0eec2054025992e015c185831d1526327c5bd80ab033a216c34b86f7004a0c8c581823116ae0a4a0d8cb7b192d03ee34284570361015e3598a93193e0c9c18e899b0e422a4c24b8c99063a325c1dd8c99063a0c8c64b81930d8e2d5c4c38109004a03ec5bb879311ee326c1fb89a7179e06d43cc86b311fe2c0c40180571a4a18940e0800713ce2e72390caa715520d4c14e8b57125d1ace4c380251526327c193831d17d22f645f1805706a5125e3908c9e80af03ec64b8a93193e0c8c084830b08ce2c0c3d988130326015a1a9c98711fe04244758b2b163609345548aa707ee0a7464d8ac516ae268c24b842f151630ac0d8c6ab0ced01ce05680a3198d009664b86b31526327c191831d06160d4c5ab80250d66213c4288a93193e0c8c18e810911fe261c64c8073011206c43d9839d049a31b21a9cb7b0d2e067437b8231814e1a5c5f48bdf10de0e8c11841b1979e23dc0da8c9b134e1e545de8872811323fc475882b112e2b12039c0250d662fa442a88531526327c1938323063a0c2c5ec8bdf00e623fc0d88977177a02242178b2b06a506c6191831d02122b1455c882b193623ac0d8887b0f6502265e08a8b185609341f1407396f61a5c0ce80a700621402012ca93193e1cd45498c9f063a32641dd86b306460c2c35a8be918b61ddc0ce803104160f4401281bb011201cc4b1472188ce1eca1ddc8f707751af664f8697033a029c6c682b088cf0e7423346b3992e0c9c5538aa9053a32643e38a768caf2814304444f84721e8a1dfc76919f10a4e1918109052630044b886151795068e4d183be831f063c0d140438086325a195c44f1b01036e5028bfd0e81010e64c81d90c7a2aa45538dbd0d661b840348a9f0a9a2a4c64f8367079e248419580690c7a07641b383cf177e2ff45498c9f153e1dc41b386e106ee01a42a6824d0d0a1f1c30a83f5008615345498c9f049a01ec47e83a701fe15ec3e840438ed20e8c1d6848b097e360402180db113a0bfa195c657053a0caa32bc771183e30741268bd50d7a2e845ef82c50e420ee432b8c4d1b961da249fc377160601a431e8a9f0a9a09341d6893f097e36042f980c114be0bfc51681c9103122760c985ac8d67076431e8a9f0a9a2a4c64f8c19183e308412686b3113a2c1c6de8d9e928b35945164943884a3fc2313c62706a921d658381be87d3327c34d83a5090d07c664c81f100c60fa2352c6a515d90f8e35383e287d71b8419541e583ca0fac43a426b8d2609ac2c2494182ce2c0c40944a18d2e13e2030c06119390bf664e87831006128417e479592161e520e1cbfd038524f61d884c70975218664f85191191021e04388608ba71a9c22b889c8167026c05985d28a0314046f6461b8d2a29222cfc5510b3d0f7630d83dd1b6d234619e88d0927718b431d8ca885ff18ac17f438194d60f22066c0cd070124d60dd860f179d14ee1ce853a92630e746c64297852e06ea32dc69b0cb630aa496ce6b017239a2490c1b50ec116365a6858c8f97) (ReplayFast.packedGroup 6 0x261c0358d1516061f9401281d506de01ac6cc8615004a36522d7cc9903aa1dc425845ad804a20021a9c353193d167e5818bdf0bb116760558dc483bf325c0dd81df0c45162e3dd84a910d21c22296c7db116214b2270cf3309862bf226ecf151ce912e6278906a892312444a3848b01562c544c38810891b144428b8dcd195218cc1e7446988de3c5441b4447804a2752221c4b91a5212fa194c36f134e0ca21b6c55f0ab2093a199c5b3141e4314313432f88b21faa16ec33319fa0cba154c6af06d9083631b85ce83eb1a9c10641eb86d63a1c26e410b993e29246e684e1091902861de86b10a9a1fba044c2dd0551020e3ed852d1d0d004e27c8013004a3a0a009c08303ea0c7c01280890106004c1c88d571931022605086de810707d418f830d0d9e1b6c01283f500b6022434b80830f3a042c0f584310e82110c2238c83192d07ae31e8c988217019c64c4089801e00341c88025011232640f58c96811307d4085802507ea1fc467e8c9913da11a43f8808888d31d4c5818e5a85d3019417441f5804a377a050c0c308b20282085cc97021600946ee410b8dca325c0f1810b067a11a2085c6e5192e0fc4086810b0d06326202dc1f500b5161e3ec88ea81c30384410455b948e28ca272cc8902ca1272226c4e50899106e64c82431245089e64c8367083505060a082268a5b40543a6450ba02a1eda26ed0150ca9131e80987b686fb0df438a44bb941a1c52259c7011e4503c60788f22810f021c64f421384263262230c46119310fee5a983fa88671c94219442983aa10a21ddc3bb193d00a60148c9688cb1aac232442387e2108a1e0c3c11931008e0118c9884b32a7c12c43e998820fa202bc45700ad0db61b6859e84bb2d1426e41d3953e21e2042c6b5010906260e981888037006c64c40e384ba038a24bc8eb0aa62f9a241cb47075111f657b8aec82830504385446f99363ca42fc829288cb1ad45bc44618a8a16bc02e81d303ae244a222c8e505f906260d78188887b156c2ac874e845b2c0c3f281ca815b0a345028c99045a33d405643538746301424542a186a63272148c5870b3509b685690b10cbe1c0c23282a119e5095612a826d0cf902d631d82908137026c05a846104e21a62185cc990c8606cc185837100d236ba21ccc9914920764491402f805e1c62185cc9900d2190c185443797ea2ac2219c48d09162c541d38a3088530d9c468434f816e12ea0d2cc9b034a247c1f942178d2a0d3c28b8216804701a423a401b83b2008c00f801b0c6e367a211c6e50c0100861e881bf0042130220dcc9900d21d82205cb150a2a10420f5c1bb0c5601040f5438198be1ed212cc7af15260e045a94129825209621fdc4bf0d72031c35a858487c732640ea8e2e87830764393435986b223721dfc3a708350eee1e886c5037d0e062638c9e85630eb425f415f8562057a1bfc6a70fd10d4e034863d0c15005e2a680c50766005a0d2ca6914ce069425985c88647230c30e850082b30564189c0bb02ad0c2e64c81b30e1903564a2858a8197032c06a84c085e33b9446542db987e0ace5a38e3080430eb4540401d8042008c00e86850f950ac6134890b06610ab65ce8d7b17350a6e79586fc85273cdc7a64249993a3fbc2f088da846f16ec2df82b48463261c1fb8aa8836338b4340877c834712ac64f419b97fa1c7c3cb41958f5a11120c8c54b1951063e4bf81a282471d6c1c041158ece248207dcbad168a2e72079cb2108bd038e0d6819081c31e6c4f240d780d62482064c9e113a21dca01eca05007902be30981be815b281430f4091886e10f43ce408383360b6a024c6b50f5900960128896806b23041f640258206009407f860f1bf632742a680ff06460c4c2148a05051a0ad404989e5006a0324305403581c200d40dd4025804a142c10e8a93193e012401280350626042418587af154e02444b7890b0846326c34b80ed1606020c35880e281230c7410e8a93193e1ebc0248c9d064604241858091160602b2048c69701da03cc4758bfd0aa6325c0ce8b7b0dee267c0558cf90062082c04881bf0ea633641ed89710f42154c3d7848308fa168c2d6852d189a2d1c0688ba316a6292c64d879f00020fb2056cc970212012464e80ed130e02b425280ab063a0c9c5498c9f1bee02bc5498c9f06460c9c0248c9d02120c74012821d01da2ff45768553154e2aa43d7831300ae063c06b8987094a249464c8d0f0f85035e1f68cb50392279406b8194815f1a5c0798bfd15da0c2c0ce82b1022a261c3a2815d193e1a5c60f8c1d01f6326c05783a7074a15ec3fb8dc9146e10e2057c1950b4602bc0918894822b2d5c0768987015a129449281150752326a056ca93193e1a5c191832700923274084831d004a03cc5fe8aed0aa62a9c55487af06160fb41e38cb50392279406b8195015a19dc2378baf1ac2325a056cc9f192e33fc35e819d1b9e02b40188c3f037e336461541959222325a0c7c5d70b7216dc3ef85b50079038e3a28813193232742088aed0aa603145b48aed0aa6327c64e8df7094a02ac0718c9f0e4a19345a9839d07460f041fd4123993e073409b83d10156193208aca93193e0c9c18e80fb01061ad461540f39ac6325a071cc990996131c0df8300810708740848049193a104406280ed004a2bb42a9831d1526327c3d783230626))) (q (q (ReplayFast.packedGroup 6 0x24e3bc809304ee09e407a4173993a0e7c5d18b9902e6372211bcdf701472ff405142079b9a22220fdc86b1cb504b664d812d039708c4553412d837200942a680691d362b040898c9703aa1f9464d8c5d16ae325c47f899b01ca2c0c3d283ed027222fc44d8a9d0cfe26a44878a87033e246c09684f7180106e65ab8c9d1bf637cc351402d80ba00b412541b786da16ca0d3ce71037d066e64b877b0f45063e47f818e831b2c6c23e41878ca21f9a0c1c185030e1efa0bec5e10fb5021662e808482f73f6c3e286ff0a1505e6127881c82ef1e1c399416b88ae0f444b140f581ea0a5a0b4c4410855059e1b38025049504e609c83ec822723fc002c005174a04e4089408184ba020206bcf2b01ae326a0aecb5705d60fe20a5c1a7037d04e647d88bf174900164b98004826727244464125911a126443b80c2823f2e8c0b98b98823b0ab40da80ac8233339c29640379fc600da087c5c70b960ad206bc8c509c101c62a2801f0176053400c80711191032e3c389c88187166c2ac40bd826e24a2049c57308cd020e05d8167029900de72e8082801724346894005992e2a4c1268a9f193e00140498519162a145c279851109de13a400589870fca1b0c035881b0ee233d411c823d0fca261c0358825134e2ccc4098c9b154e043c3a98dd50d9a06f401b84bd039202f40618769075606ea049c00b19ea001458a87e506de261c0358aed0aa620f408f86c30266326c08c8005162a002c3f2898700d60dbc576883d023e1b0c0998c9b0aa6024c092834b029a1da406381f70fda3174128867f038205741f64093800a2c5464f800b0ee21f945538aa9130e01ac1b78aed107a047c0998c9b134206342a981cb012633d411c823d019601ac1b78005107a154c0058c9f0272047406b83a30ed2009447e40d7800a01ac1b7883d023e04e429785330372327c0058771047608fc11c8b1502d2052c1f68c9d039206dc1e040cb93360a74065817d02f6060c06b836f06fe1f7c58386b5046e163428040d798ba2d5c72c80d70fca261c553829d02d60e9c0cd8c9d0086009433a84f481af34641e58e6d09fa0e140128c9d16ee20e406b891d1a79032e2a9823b047a14bc2988b5702f239640658e6d16320e1464e8025088e23f40bb4119804a23f441c876903ee1fb462e8119140a2d0a0aec74502b9066e2868a5114961fdc0fd416b891612443a982a30ed5052e64d8553193e1f94035850d14a2292c0fd816b0e8a32c4248868b1275032e64f8771047608fc34e86c1098202d43b48a490cf6032c06882070532122a099c7e515da20f42a9836f00d6052a049c005193e1494291851f082e104c203800b0ee208fc58a87e506de01ac55481cb15da154c41e811d0336126c5258a5101261b3409940939936024c0b481fa83371f945768553023229440cd8c9d075a1da401282ce85ab2aa40fd4169993e1f944c3806b021e0c9c40984910db6092c345892a823b08e411e8b8f0fbd024e3f28005162a269c4e7800b19ea0dbc0358093000a2c5455487e515da327c2918d110a3e002c3b8823b14a2292c08e8637127607ec087868b092104760358cb10fca2c545768a51139e072c1b7811d119e158c0b486be8127327440383df07820ddc1d9806101262794167c0bb159107ee62e83ed078e2f5a0b4c0c107b904ce0e58aed0aa624e2005c36f00d6002c0ea83cf140a0462005c005193e04cc4c387e5162a146436184f309d201ac1b781d909620f3c502878f036a2d5c0b4861516ae13cc28c84e900d60dbc7518c9d03b20f3c502878f036a12c458a87e5130e184c00587e5153e13cc28c84e9036a2c544c382c51bca375423c847b0fea2cd429f875d07da1d4c4838b0a801710845cc8389001621144d1882517fe204c60983f3143223620b4cc9b18ba24a40b4413380d60dbc7518c9d0fca23ac5258553000a2c54208850d026607641e78a050f1e06d42588aa902d6052e0628025029505ae210806b193631745cc83c70eb21fdc16a80250fda05a641c8d3c8267001464f85150a4601ac1b78ea3193a076425883cf0c5a18ec502878f162a06d464f87e500d623ac52581d906de2d5c5cc86b518ba326c3098aed018a165416783d102d2089208ec5150fca2c54035840b15da273c52584030b5904665ab8bc91382044e08983ec800b327c34b8b030fca261c247813303aa00143a9810f06de01ac1e78a050146075436440a393820fb2042cb470a7101fe16788ea800b25dc4c3800502322c0c08e85b5193e3a943cc891d010a07541b7806b079e281475381d506de01ac1e78a0509623a8c316863b193a028c5188a2d074e2fa46b2807f090d028e1e28a3b02d500164c38119193e0014042c77108fd001644b836f00d607541e78a051d4e04741b7806b03aa0f3c502862507d212c411a81b50b6a327c751863b0c5a3274051807f168e16ec002853907520fb464d81c50eb21d7437d8085018a202c18e831f02960f94287817f8aa6117a051cc9f074a122203fcaa900d608d464f847f004a1a44112833902fe2d741e3875d049605a41e8807f014610320bfc06b0752326c30982e507a207ec0b4411d993e1f944c3811902fe16e474e898702322c0c2da811c8b731b842dc45bb969619022dac9770b690dfe4e7837e8b7307541b78025143916d60ea8c9f06de) (ReplayFast.packedGroup 6 0x42c432f40c1a1620302074c73113de039e39b8b630e0a435c1908a4081bb417c11540cf8b824352066c9890e7103064c490c6817b413439740b58222184204fd10b0c51025635a819481271abc13d408586e602d203fc1231939016e1fa805a80e3186410b405d8232024a028c141119501167ed81b88087245c431858a805b1e1c63987ca80271d2c0fd400580e200142b184f9000a01c4549802d0086011404a8c9706861f940f68d2f1d32004c685860f193a238c124858f08b62282022c02d00860254038800506c2325c1a181ed1a5e15b42b7860f01d2238c6e0858f0b51010e64b802d068604a454980710fca00145ae81ed19360ea434d8c3b049a2aa45538ca5004a34bc74c8d0b108e0f4445080a5128e148428c85290b221bbc65b88e3024e08fc11d860f016e039c0228ac103a604c46548221013d00b60168c9b008601c43f281130026327421281388087010c581802d1936031403880dd06c2044c4c388ff000a2d7409483cb0fca07b4372830d063e1b3c19385ed0362208464e845b1212117c24b807f139e38c43468c3b0c1e1ba4055881502de02f2021cb03005a326c062807101ba0d844c38c970fca00140f680251a5e15b422d89cf13961a34307880b0dd20cd41ac80ab068a0f6c40a875302e2017406782590d421b34654893b019900b65538231049a01c4042812f07ce117c47f800516ba093403881290ade15b464b8025010a010c0dd81ed15260ea434d80510aae02ac1b380c1005a32741e68d2f1876261c1e587e50aa62b7414a89cb026e204440a875300ba13dc43285cd03ee2fe425f81c1058a10ea05ecc9d0aa62b7414a89cb1022205427b875302e208145fc85cd19521a840824051860a01440258724810b04bc0128c970f1601c464b87e5000a2d7409483a90d3623fc62e8a930ade009404283cd1876044c1e5814706ce0014038802516ba09340f682e7022a01a4063847508021dc45fe80bc828f05241e68b1917fa051c5e18bd918b210ba0a4c3c907e606944d0889902920f12097c0710bfa0012094c0050ad601c2066c0d1019901fe5818aed00fe0a541e8408586ce01c40f68c9d05ce153405d80c10c560182021c06303c900160218071000a2a9c5548013010332743f1404399360014554808500e2010c0408c9c80872a9c1188042800b1f94002409f912e2d5c0c78278800b027c00280251cf9027e038800500263274218809f09f1037631d82a8813f01c40028013193a04bc1b0802502b6027c3c6824d018a05440f68c971d32185413a811307a22ff408286cd0252125a04fc071000a004c64e831f061a1b94097802503da325c74c861511ee093424b80dd1b820de404f412f89f2044c0388159000a00945538aa91a0223fc0098b57053a0f2c097415980e200140098c9d02732ff4553829681bb325c47b80c506c22c0c47589cf052a1a341e88b5301ba06ec0598167074603445b5412f993a2ff45ab8113092e2c0c1008909133639643b183ed09ee1c7472d874b085901562a6806902b1011664e83cd11fe225c5ab8d1918b239641e58c3b085e13f423e402d85ce03040224005825e01c464b8c9b18ba18545498c9f11fe00940f68b57049a2a2c0e5800506ce00b42808b0702fd0016002836702262d5c0388c970c2a2a4c64f8c9b11fe00944cd80e515522a9c09c83ed1d260a744d489a10392067c72c840d00aa327435d8bb70001015617f880e800b23fc0028071062a1b8464d8987025e1f9447f80250c062d5c68c8c3b15522a9c14e83f7174a31644d483cb03da2c0c4758e59139e06ac27e89d515920154030412f80e22a4c64d87ab00e2325c30a8a93193e326c47f8c5d05460a6409742a380e22a4c499429980e2325c30a8d53193a044c5fe87e5193631744c38c9d16ae051c0b989f1052f03945ab8987193a2aa457183ed053a0f2438e8dc917a90a4616283fa82cf325c0df876902cd017664b802500ba0d9c4e788ed102e06fa13dc373115108362b186b107621754106427991fe0a740c68e591cd9092658285190821081e7ed8c9d1fde17843fd4201822629f20dccfe3049106b62a88374816b1abc05a41ab87960ea461d86ba8187030c45141a78ab21e1c14840bd993e1534034836f0fca261c47e8e9b0ed20eb41d187a10982122c58286b5015602f469e417da0821d440b6904c82ef4104397872b209a12ac815803682db131c743850a82cf00bc3d1412d977617a45dc859b122a10f2092cf291936126444681250ab206ac0bb405d80ba05b40b340f58a92327204dc05d0961024e7f78c9d19ce05f2038cc9703aa225c13c812d06c213e407a845303721504049898711fe39047218581034e0f446ea86b508ca1a8435783b316ae14d461d8c3500e21f5c562809b1356268c5e48a0517ea081c659842f00ce222410081bb0a2e06b421f4207940a2fd45fd84d5040e32ca038c54100d201c44808163091909e60dc812d112e09ea07ac4f9037204b447f81d50fca0d8444b8ba5004a20840c789ab16ae149c4cd84511792063407a409389f206e409688ff03aa09e45ab8093112d09e647f812d037231143eb836103aa13e444b8ac50686063c4d58b57133611445e4818d1a1603d65fa8e431cd9024e5e48a0501262d2407a83611c8103d628c845318fe069c35a85351095)) (q (ReplayFast.packedGroup 6 0x6745548aa7115a281419e822f079e084c3b583ad03f210aa0a7cc99012e325c03d805302822fa453b88968283346434d8c9d033a15341b38c9d00d223f430a8c9d0c7a01a423a80610ed217fc69a85a280a7025c64b819d1932327403486870a9a014c64c85aa80a7014c64c83671526025c64e807b1932325c2a68069029e05040bd8155193e32745ab824d0a9a06744868aa7155222b450280ad067a08bc4ac80210cca083a029c33d11ce014c0a9417b992e01ec64c816d8bb608b20aacc9700f62d5c0a6c90f112d050664e868f0dc20fd41f7842880f314ac03c814c80a701b402982a4812f009403dcc99193a025c03484a11526327c1d2854d028201ec12641419932325c0ce80970c4a075419e84a11526327c1d285a1136e1db43b481f901a230146e8840507a5025e71f8e0f1e2a1fcc7aa8fdb06ca326464b81d5067a0d9c424819d18ba32740348e55217a3fc48568e1101960f5427f8e4b092a3ca413484a116ae2a7c29a824d0a9a410464f902d11fa12ac7648df11e3a20dc799834709762cbc253815b0e561ff41bd80970bfa055204bd0df1dba1bcc36a809702a21da473a8fe50de240dc3d084b902f5032e71f8e0f1e2a1fcc7aa8fdb06ca32640ea833d06ce21240ce8c9d00d2395485e8ff1215a3844083906b16ae08745499041193e40b434b84ab09b2437c7648edd11be1b5478e88371cea0d1c1be8ce7028205b40bb87fd0e6227bc5b186f3047a08e406590352092277c09c90b11912044c133899e826b39ac7348c73026905ee8568cd30ad227bc4ef8b632162044e39d865f022505d67f187fd1ff227bc446848482db395478a8fdb1fc63fe40bd816d0faa032c4468e6b1cd207cc43287be82ab325c30a8cfd09b205520a8ce5502a105c655e8a3508ee120415c82bb12c5032e7ed8fe31ff2032a0aacc97067a067434b85a3074621bc3b780a711ce0c3c152806d02a905be1d380ab156e122a0b3c2f90cdd032e06587c482a3025c0a840cb911a032c30341519e2a38fc451815110ee07cc17a82c281cf410481a817d01cd054678a88a31aba336c4e48c0702a1056e3ed852d1aba336c6038afc82b3279474241518f0e0b1a0a4caf9075a141a08dcf150aee12a4123811a82830dac0f5867081d342b485e89ef16c60e2c39d8705064227ec381865f216203a40d189de812f3c5471f86d51902025a09ac16f09c9041635a86ab0a69013685690bd0aee0132073d04901cd03a639889ef16c61cec0748705219a433c19085e9177627ec26b810482630d8c08386b6812f133c0d080968253435c0a441278ffa27bc1c5855f0b6641244ef90b313fa11cc2d8411b99021c1c5b040ed909e2dda05bcc73180d029639d8354812f3c545b089910c0d015625988d2809f0ecc28d401981da046400c8574809b43040a4403983760cbc01c4049846606fa00ccc9b024e31745ab88f9192e0d0c5498c2b049a327c34d804d02820294265884b0e46251c1d3839d0032046c28d81c903260fb43b58be90436243a00ccc9715260504126884b0032185409a4019803242f40268fdb02323d5464d85f91e52049c0a88c9716ae2a4c64f815b0282029447c8c5d049a30ac34d84cb0e46251c764828f016a0d9461a8c3b194a007c09881290612212c2948521039e2a7c835858d215a40b41a181d51092437c76e88df01e211bc1a384bb094e015411d80970092058401b87db0eaa2cbc02788c4812f04640ba4055824e2d5c64d8a93192e327c0a080a511f231741268c2b0d36132c3918947074e212c1a181d50f46323c5f48134809f13447f84049874e326c86684a9093a16642a58009110612f415f82bd018e269433e401982a20ef432181191936049c64b8b571526327c0ad8141014a23e462e824d18561a6c2658723128e0e9c1ce8c3b194a007c098884b0a52148454f8aa703aa012400c823b047e01541b483570432194a00cc3bd0612132c00f801906861e8c020804f191e0afc6c58193037602dc04b834f1446172c3528cc711360c3c3e44141809a3f6c0a88c97024e2d5c64d8a93193e056c54f906b11f231741268c2b0d3632942c690ad187630d481685f91e5204641a181d51eaa1da47648d0b109a0a3c644819916be0c0405a8d8b1ac6437c1b28bd31fe2237c50280f102b20502026cc97024e2d5c64d8a93193e317447c824d18561a6c652834303aa0134292819a82b7049c64d88f916ae31741268a9318561a6c6528151192e327c1a181d50a32108c425877b109a06646c58bd3140a39ca0acc46f02520d1c38d8b2f094e1f6c0b090bd03a208cc5cb89530e2d04a664d9005200e060c43b88f114fe04a447440498032007c64f80a510c2132c64b81d5049a212c294852102b21a7c35680491492251c2c48591196d056622884c082a32a4c64e8c9b024e31745ab88f9192e0d0c0ea8c2b049a1a6c6b18d0b16be04d44504149819a118a0a3c23d01370d9c04d4135826a08220a0ce73026303b41db8ac081cf33ac1bd80e682271c14089407f80fe04c4676413996c6435c381872d13be1cc48588a1f21820d6a09bc75703cd04c62228c9a825f090c6df83d08223044439f4129934a26b465541278232062a091cbc7178a2e6208cc005153d044e5208cf2822322ac17840519be222ac02840c1818209b2082c9df0e06) (ReplayFast.packedGroup 6 0x81c3fe89ef00de42c43f080450b4e3d5401287e5115a0c7c4e7853b0852000603181c511fa0fb4531800080df42b485e8b63193e1a5c581865f218201340948a6b19120efc6c6806f014e1832028ce551c7e383c78a8e11106e0a4c05b805105c21d1a03dc01f1932325c0ea8c9f153e358c34b902d067a21240ce805d1fde41ac85e85e11fb638fc7078f150fe638444cf809917fa3b2471387770e7e32241e881bf1dba3c7441b83a309a20e0c2d185a10cd61c6c0688207094e036202fc1872181017627c8697192e0cf40ce8c9900d20d9c00f88711ac615340ea8b571c4e1ddc0df8a63075a014c64d825880a73504000884307d900f60ea833d08ae389c3bb81bf07a20e8c1d684c10cca2ec2018c3a70a05007e5498c9d003e32641b3803107c100d6301887e804f01740ba401f803e00c41cc401f806a327c34b80310fb2009c00f80a711d6325c3d7835e804f32740188c99006a2a7c1de87d90e26327c34b864311d611443d78026806b00d464c8031066d00d664c85ab193200c464f8c9d0a9a01a4389821501fe040c3c48c9d0a9a1a5c4f2821d076a0e7412683b90b4a37b464b40319526326464b819d067a00c431281d5133a327464f83a50d2e38ac706804b049a0f4c034840500f500c65498035098640b47ed8e3f1c1e3c543f98e1100be00c4764873f106e0e0c78e8c99192e212401e80bd1dba1b543358e53094e3fc45978cc121be2d5c02987d7033a327c34b90bd193a42b418f833d03aa0c5437186d10dba0b7c641865916f60bb405580e71e5632046668fe31ff2223481a8a9f2082249c0bb817d0f61039e16c8c9f056e093408b4035993200f464d890b192e014c4d381d5006202f462e833d193e1a5c18f86f716f61ee405587d7033a2c0c4e28b5717d2243c74b8034817b017c372803080bf014c01e8c97193e00c464e8a9f16ae11442c3814d0f5e2c0c3eb819d0d2e326418f833d03aa383467c86f7133e2dec3a987710ed202ac1d6856707b627145a986b512d61aa201ed02d1fb63d5464c8c9710923c54018803d0dca2bc40298c9f11be3c747648e3f1dba1b546608f291902032c81a8e0f0fe60d9470888370cd6394c2538ff11cea017486f86e303aa0cf485e90ad09561cb4669837b193e114c0ce869716061f6454f84da807b38fc7078f150fe63f6c7aa8365193e325c34b8c9903aa0cf4424819d205a00c402990bd1fe232748568e1120d62a7c58187d9208212ac5ab805f04b6153c64183610cb237141ea8c61139202ac25387cd0e561cc476484d90e7e437c78e88371dba0d1c36a8b2f1cea33040ad8fe30ffa3fe44f7888d16c640d43f0811b209242c47958139022605c415b85770cda00f445e405f80a6161c64f8a9f095641048358e3f1c1e3c543f98fdb1eaa0d9464b833d193221240ce8697205a00c485e8ff1193a42b47088c9b1e52017c58181d5067a067434b863d0bfa17c4301853b0b460e9c1d1820b0ede1d4c4048a2b038a019c5df886705a9017e86f8edd11be3b2436a8f1d106e19ac73a8cc11902394c02e80cb094e02f43fe87e102361cc44f790b1133e2d8c68381128063053c0a98c99193a014c074814f04d205545ab8c9f0a8212ac34b902d192e21240ce8fdb217a3fc48568e3f1c1e3c543f98e1104ce009409b833d03aa284c131831116061dd464d8f29101a317468c8aa7153e3b246ed8aa920821cfc14e83f71e3a20dc4878983131e35fc3de8f3307061ddc018805f0d2e327436f8067093624840fc81670d25017e86f88ad1dba281436a866b1902394c59784a70e56017c8678c890aee0e3445d82bd077d017e0738697199a1bac0fc805e81cf3f8c7fc80e7111a272448a87b90cdd055664f805301d2326464b814f0fae2a9c34b826904ce009409b833d03aa2d5c509826306221dd464d815f18ba0c2455484510b0e06341fb81550f4a2ac41d087810d2620d444d80e507d903a664b8c9917e640b471f8e0f1e2a1fcc7ed8f5506ca3844764873f106e0d1c72984a7193e12ac64e8ff1029e096c7948f1d1e662cbc0ad872d1932098c64b86971426075419e8267109209a4029906b153e11442c38aa7155241043fe815521be03a476e90490daa40d464080ca82ab32745818c9b18ba18f436f862b09b2071403387d30eea0fb424d88671136227c156826b177e17bc30284b682a709a4133825b193631745ab8534829f2a4c64c8937192e053c09b8c9a829f24dc0a78c9f192e014c48589a7067a31745bd80ab033a28d434b899f19321f5c0ea8137081d053e64b8053126e2a4c64c8c9d193e25d464c8c9f08a21a5c0ec8615033a32740128984823742b485e8c9f095641043fe902d206a41246758b630e560dec09c87e10f4e3224052818519b616cc08d88a6827f07bc43e4137804a1e2a065cff11c72216409f40b79c1e3c547088837052602dc0284091820603fc09b89e480a732642d58c9d0a9a014c64e80cb193201a464b819d0c4a0cf44ce8409193613e419e8625033a096c64e83a50d2e153c15785a101220ffa065c053193232740658c9b004a20820a0c3ad04b1032e0298c9b1932096c64b833d0196392a04bd049027101ee64e854d11660eea029cc99192e075464c8367193a326464b807b0a9a025c02981411a321a6c2e28c9f16ae01a447e814f193a)))) (q (q (ReplayFast.packedGroup 6 0x1cc485e87fd13de2d8c39d902d1c7e3fe444690350fc2412413681390b6643342af84ed1172030a053d0ad193e12ac39587310ffa27bc5b1873b1fb63f8c7948c9b205a38fc7f88ff9024a40d43f0904904da04e42d990cd219e04b42af409b993623e44cd8587183e2c6c59587a50ffe210441d87808133014464c81d5193e01f48208f5521be00845ef8099168a026c051c0511932065a04dca6517022b4476487a517f6026c35583611c8237f40b580c48137327c255902d1fb638fc7078c991dba0444078870f06ca212436a88c5048a0d1c25d84a70e563fc45a2864920d6266c27190bd03aa326c794875511f231747f180371ff21ff44f7838b0e6e026c64d858716361ffc034883b1d15026e72a806906ce39cc6de8125079e1f8412088e1055609fc48a85b30abe069c4514099993e01f4043c4570d4e326403483670b5e1ca203ecc9700a201f4042cc99192e065c028c02100a201660028c9880a3326464b816c804313e402c800b1932008464e86e118950086043800b010a2d1422b868900b2325c3248099067a1b2c37081d505f60084042809900162d1402c86e10fb22c0c64b86490d961b5c17d841f17be0cf422b868900a2026c04380590b0e107c0058085168a1b8417d8c9703aa1b5c365864908ae1a9c1de81f50dea159c26080c70ed20f0c5cb8b91184216141b78233025d026e0ea8b4500d222bc1b38dbd1ce6050c05683cf025e05ac22181b50d6a0b141d68b9d09be1da2010c54d00d222bc1b38dbd1ce6032408483cf004206fc475823f04760eb452981690d39026602c800b0dc22d14049cbdf017e3a5c1f64085992e0214043c6e300b10216116807d843a087a03dc4ab19a5016664c8c970bb6016203cce551fe23f6c7f18ff9193e12ac8168e3f1e5204940a887e10abe0cca031cbad11250166031807916061f942088c9d00163264116845f0aa62d145ef8c9715262a9c5548c9f053a2f2c0ec805906c2366c7214059801632645a28bdf0fca2a9c554829d1796076472c8c21067a3074266845f16562c6c64d89a700b2226425a869280f3018c0058c99192e117c2a98b4517be2c0c5498aa71552327c14e87e309d60cf43448bcb06ce281414680ad03b201be11781d9193a067430a807912b21dac1d6875306560352031c06300162f7c64b833d169a2f2c5b8871080c7325c1f540599526327c3448b03033a20cc30a80ab1389014600581cd0f9a17ec0a280ab074e021a01dd0bd09c61972019cc9b06c2096c3c8402b93ca21fa00fccd90a25002e64c8001192e2a4c0ea833d033a327c1d2841d00960f4a000ca93003e00ac11b802b1932007c01984250002325c0ce8c9f0d2e158c31b81d90c2a01c440f88b507ae0d2401d80930c4214dc005403b833a327c2c186971936269c485833d10de084405382a500da0be403e803b08a6042c2a186be80770e0464d402b9526000464c8713003e00cc2128c9f0d2e325c0ce81d51426014467184531552142427888cd1ad61e840dd82cd0ed2071402c8be907360a2c479802b0c8a06a2019c01f007608dc5498c9f0d2e000464c86370076007c64b8dcf00c62a7c2298545160e1d0c1b384608017174464f86970692193c1128621001623cc019856080c718541eb81d90d2e03cc22f855308b62c1c3a187690135017e31b86d90d5a06b201dca93193e1a5c0008c990e26007c1298051193e1a5c64c836700021c4c2b181ed0db61b3c2cb86030be2233456189e5037600ec031899507a22c24125834b014e058c126826080a3327c64c836700021c4c00f80b0804b05e406740018002009400f8c9900a2326c02f83070109017e0288c9b004a000464b84f90c2a32640ec819d145203142a287d70df20dc46e786731606185c031815710ae300419e859c80a30934000801f00a20214012805100de326464b801f16ae2ff45e481db137601ec19e8e270eee017a037c051003e00040128c9900de02161c980a280df2fcc64b405180de0004012801f193228a43eb89a712160e4c2e28d1903da325c64f869b033a1854038833d1d1a0844180876b11e60f443a98b150a221b940ae85450c2a327c5ab8bfd18ba01442a282d506ce045414840518302014406280850d9a1322028c85d0aba3004055825500a101be64c80250e790006012801f1932000404c83071bee18bc376806e8133009464c8c9b00de01ec2e2873c80df000400f806f046d01ee0838c97115e2fcc13486d280df3264000801f17fa009464b819d17e60cf40ea84191b1608f411c805f89e223ca000c025003e326451480011532017c1b886f9192e06746b181d90a8a11ac171828116ae3264012800100be325c00f8d6300f6026437c846b05c603142a2806f03b206741b88535020a0c9204cc025193201bc00085c5145101ee0008a8e80df017c418802480bf000464c80251452326c2e2876480bb017c0944001993e325c6e78c99004a09cc01286e5003e326464f80250a8a326c64b8dcf03b2358c0ce8697020e0d9c46885551c4e0002028c3c50865009600f8b03082a2a4c64c8c9703aa0cf40ce805d1fde0d9c581801f20d617847ed90ad1c7e383c78a87f3193e40b434b8aa9153e358c82084ab00f6099c12d8c9b1e5201441c1871b094e1cac3988bfd16ae09345538ec91c1a389c3bb849307a2) (q (ReplayFast.packedGroup 6 0x3d547ed8e3f1c1e3b7408880f10e1e0d940568055068e12ec253872b16062a9c18590bd10920f8c2128ff1095a1534835899b16ae063447587af165620bc72d87451d920fb448186d50392035c7f180371ff21ff44f7838b003a366c1c885770b02217c367805c803b437c3d28e6d1326007404d84a909a502b662e88f90fb22c0c4758d0f108220bc41d8e5b0e8a0fb444d89491232247440a405d8d421abc1e582db18f642b44468b6300b9022e026807395e23262026cc97009a326400b81d500e6022c72a80b720d62a4c012cc9f095641047aa8e3f1c1e326476e811101e211bc1a3902d040e1ff44f78c9b009242b464e85e11fb63ca42fc80b506ca12ec7f78b2f06d61cac3988c5d109223e45ab8bfd15163b2436a88c50eaa01143f090b113fa197c01290ad0c2a32644248edd1e52326c7aa84730ac6021c28081290f0e06dc2e14025a17a430439d8129013e433467988b909da27ec2cd838f0ab20092045cc9b193a23e43ec84ad08620264594808b17fa1e12039cc991092013464e85e11eaa3f6c7948e3f1c1e326c2fc80b506ca3b7408880f108de0d1c25d8fef165e0dac820801721be012462e8ad515262d5c5fe90ad1d922f6464f902d0daa12ac10388c50eaa3f8c02b8e55016241ac01384730159015e64e8bfd16ae326c62e899b11f22c0c3ec84ad06120bf407a812b1a9219fc72d8818809b325c7648017193623e462e8a93193e12ac8208f551c7e383c64c8edd022203c423783471fb6212436a88c50eaa40b401b87fd03aa01cc05b906b13de0d9c03484750ee218f46de80571e5217e405a836509763f8c72e81eb02ee0124856837b0a9a2c0c12680bd1caa013485887e10de215644578e690f0e04ec1588768809b42b485e8b630cbe013486081850e9604a43d3808311fa042472d40bd80fa161a05bc6e51ced01ce7aa8e3f1c1e326476e811101e211bc1a388490daa23143aa8fdb1e52326c2fc80b506ca12ec7f18e5d03d605dc00b8049215a2a4c64f84ab208240b401b87fd06f60d9c0ea90df049a02ac85e80b120d627bc0b08b63219a433c089807317722eec85889150b361f84378888d0ab23fe44a18e548163326408388ae8157326403483670a9a07544488087021e1f7a02bcc9900d207541b384b1031215341c885af13ca015c725862b0dbe07f44ca40a58536093a051c559048e0ff4479409b97be266c61f8c2b056629dc3d282fb049a313c62b8dfd1966160424f40918a9a03141b18c3f120606f416d8c2b039217d416883b302b102165818a2d0a061d4c3a283a707da139c0e481bb0c5611c203dc3d105a237945d1405788b223d2024cc3f0905008664e8bfd085900763cc80ec802f008454f8059192e0fac00e90bd1eaa021400b8c9d153e41042128e5520d617847f78fdb1c7e383c86f8c4b1d9242b439f8c991dba03c442484d10e1e23141b282450e360d1c597836b1526327c81684ab040e1cac3fe873113de2d8c0248017193a0074625808520d62a7c8208f551c7e383c764873f01e2307c76e84d1193221244628245068e0084549902d040e327c2f08fef1fb610941b38dfb16e22b545f48bfd21be395462e89050cda00b44578bb1073a0242024cc9b1e56035c02287e1206a029403d85b3219a433c2af8bbb1772093c2cd86fc805b38fc707873f01e21c3c1b2871b048a0d1c597836b1e521d547f180ac803b325c1f58017193a2c0c54f86a71932021c1b381d51526327c22b801d005a07cc3ef88af0212273a016ca6509f2167c50285d3039e012200ec085002e327454f90411eaa38fc7078c991dba044401084250f862a4c64f83671092021c86f86a71caa41ac00e80570d961b5c76484d1118a00b40d980c50a0a0b5a016d0ad1fde32742f08fdb1c1e326476e811101e21c3c1b2871b205a129c64f84ab0e561cc42398f2908de0d1c10387fd13de0334016824f0eaa157c02285b30fc2030204bcc99023100b676e85650d0a3264424855918e600b404b82f303a1025e3c3832280f701ec4f790410956025a04ccc9b11f23174472886c8117213c64d87990f060dbc19488ef0661021e0ea814680a341042558386802f005c549403d82121f644104017993e005c4cb801700a21b845818c9f0042326431e81ed010e1a14045803d002e326c01088f90b0e307403e408b80d2192c1b387110a9a0f3c084810301fe0d4412687d10e8a129436f8e5b0156022c0418c9703fe0d4c3b440878042005c0288c9903da18f4370803d1606327c5ef8aa9192e115c28e86850d1e1ad41fa809b193623e461f8aa717be2d3458187d9095a0634184808713362f7c64d88f906a235144c9833108960dbc401878311d22764333834106b9021e07c85eb0132352412880870381026e3fc8e730e2236f43e883d106a212940b7857a81332f7c40188e9010f0b2c4ec888680fb089c41d88410c710146010803d193208b4002403d802e326470a8c96802f325c03e80510042326404c80a3007a09dc00b8c9916ae0d840ea8c9f08a2390c1018dfd17a62fa471340179042005c4f2403da0d6437c04d8ec9193e021c85e8c9906ce01a42a68e55208240b47aa8fdb1c7e383c76e811101e21c3c1b28469068e12ec25381d51092115c36a88c50eaa00dc0538d63120a00f43308d92815b42b464f84ab0e56) (ReplayFast.packedGroup 6 0x89c0da825b19360072010c227036a326431e80690a9a2c0c22f8867007a3174021401d993201a42a68b0300423264034854d003a128a010cc5d1552010c55387e3058a0a82002cc9900d22a7c2a68c9f095640b47ed8e3f1c1e3c543f98e111dba044441b83831e3a410400580011eaa099c12d826304ca0d9c1a38f2909763ccc253872b0042437c5328bdf169a28140f783cf1ce6325c76488491b7a08ec3b886d509ba320401b87fd006600145028c9f1606114c40684f10da21b7451283a701a6156c28181bf089a1d02002d06b000a2f7c56a400581961f8400290bd049a02aa019ca9f193e12ac8208e3f1c1e3c547088c991dba044441b8f55068e3f6c8168f1d0016000413180211d921b5464b884909ba00dc3fe825b1e5232041b38069169a2f7c0f78a65140a0f3c3b882b5036a437c3f983830976129c3958f331936099c2a68b0304d2125409f8109020627948358aed065e0ecc4f78a530efe0fec1c580cb108240d403c8151024e42f2010ca9f193e3264000825b19360d9c132826300d21534005826903da28a4113862b08ea06d464b877100660c6c01c831b193e0994131862b0c7a2c0c21288fd0ed20eb4069843514da0c6c13282630c562f7c2fe8a2d011a008201cc03f11fa317405e4033945218f4034854d160621fc0158bdf021211541d98e470d7234ec47586b5074e294c52684e70f8100863e988088027047469540018026025c00980010016005e5a68092800b138c0104001802632640008013154e2aa40408033002e00e464c80690026153431e8b4718ba242c5818c97153e00145498c9f151607b419e83671cae01ba000c001023100e60098031954e00c200bc0170026097c5a38033121631746158aa918621f945538ddb07ee063421b84ea8067004c55380331932325c0ec8c9b06e2004c54f8005018a2a4c64f863d1b361534034802302921a8435780390026097c5a38a93193e2a7c64c800519360dc40628c971b3615340a480690a9a18f41b88587107e0504072814b012a022201cc901007202240b2861a8073052c0a04033993a00c655487e2803b01c464c8637077a0fc43d4846d00be2c0c5ef8a930afe28b401883a70ea600cc00e81af03d100ce64c81d9077a18d420d84390d3e1ae2009c013192d007e859803a803b117427340138026002c19e801d03c6007c64e8c990e2222bc1268a93193e00cc009800b003e327400e803919322a7c5498c9f115e0424475824d18ba1854026833d033a28d455e80750d2e18541b3818913ca15c42db8da0809b06745a38b0317be2ff470687530b2603545ba88848067326c3e18033018a2d1c5818109139e078c2fb8bfd009a36f45d6807a80ab169c764404d83c617f42fb86030b3e36f407181cf037e0de44f2401f9932007431e803903c62c0c009833d00162d345ef854d0e2222bc1b380690c06042407f88eb049a219c01e82271b7a06d40218c5d003d010e5ef80fb173a048c5cc8bab04ba036c03081cf096d00f61268085059229b42514031824200c201cc33d003a078c3728710803b004c0058c990072007410e88ae803b0a7c0098f55002e002c64c88491e2a38fc7078edd02223c7401c8ec90daa13747088837068e3f6c7f18e5d0fe60d9425d81eb20d62e045b88a65140a437c19e904102ee138c6258ff11ff236f47398a931816327c816824d006e02ac3fe90bd13de0e2c00e819d0d2e1f844cf81328073004c0058c99067a2e045b888d506cd00c664f84c5089200c4512402193de0e2c00ec8e10b61004e54f8c9700ba078c026803d018a0d8c72a801d193a4104581801719323b74323906b09f212ac01c90bd00e6273c5498aed164e004c07f81030c1e23dc4f283af00aa3fbc64e85e11eaa3f6c71f8e0f022203c438783650e3640b4253872b1092078c581899b1d921b544628245068e081c3fe89ef0716010c39b81c7008a1f8447090d7013e33cc4fd838f21a6430485890b3215a16cc02480a50abd004e00e805d03c63264026803d09f201cc581845b139e00e406283630f9e0b74400875f1d0a0d44035801305a2022c64e8b5717fa17dc01080eb07a2379408f40559cd21e1c639813d015d010e0218e5b0e960152045c79910ca2052039c04d00ba078c1b1810907a900e664c81e3018a0d8c35881dd010e07c400d820d0afa0cec19781bf00722794059405d803a327400b8d63009a00f42f08fef16063d547ed8e3f1c1e437c56a8dfb1896266c5ab8bfd1d922dc4856873f19323b7407888490daa1c3c4628365048a1c6c1a38b2f06d613e402e8c99018a1ac40438427049a24f4282405da17a01740628363193a04c42a28107100a2354229806b06a20b445738ae302e60f241628dc903e6375202ed06b1526067446b902d1c1a0424103875315da058472d8b27008500f664b804d003a32742128072803b325c026801d007a13e41c880e1193100f600b804d003a3954062854d06c6022c8358b031eaa3f6c71f8e0f21be2d5c554805d009a00f464c405d954e13e454980a11d92237c816824d19323b741f190bd0daa03c40ea884900d21dcc38788c500260d9412283470976129c0a0892d0172071c72d80370e8a015404884d280ab396c3a984a90aee1e6411e888f1029007600b808b0fb201341b18c9909f212ac8208a93205a))) (q (q (ReplayFast.packedGroup 5 0x237c64c8edd01e211a442486d5068e23141038755003b00b423980268037002c8358007193a109472a8017800a001c0128c968027096c000400b992e2fcc64c4003993631740038c9d17fa2d5c002800104d22ca402b807f155239645348579154e000c2ef40079526004c000831f0002096c64b8005000e004c0008d071936005c54f90410a9a41ac8168e3f1c1e326476e811101e21c3c7ed8f5506ca11a41a384bb094e01a418b830306360c3c86f8c9f04d2212405680491a1e2d5c72a89d511fa42b434d824d00363b2400586d5118a1d5401b80a702c2358c02990cd1912179c01782a6802f005c64b401b993201a444880870b7a37b200bc01309e2001c0008d071606151c64d8c9900d20c5c181831b061e00141348d0f16ae317434d866900362b9c11a86f30f4606d40cc87531cb6005c041802f037d006e3348239047a1da468983128027004c00280968027325c64c8069000a001c0008c9906ce075464f828905060a141438263092a040c4f2832f073a122c3b88b570de5002e05590bc800f00041338c9f000e15341c88b0300023414137827110162794315800b0025001e64b8c9b193e001464c8001044e023c62e8049072227940f6806906ce11d431e854d04d2006c64d80070002317458182690fb201f4576401b8ff223f431586df0ed22d5c4ca83ad151607e421a40178fb2396c411882d0cf1002e3ec800a800f2a7c003401385d21b7a003c005000e0162005c0011a0a0ba400280c500ca055c33188571cb5001e64f83910002326431e81ed000e202c682810d00b6019c11782b5058231fa003cc970002326431e86e5193e002c1f881ed16ae326c5738c5d000a0e442a08453160609a43e3809d0f6601a41b38e731b7a008c490832d07a207f40f480771a4e12fc25680990af20b140e0801317322efc003400b914a325a002ca93002e001464e800b0061005e0058005193a312c54f8c9f095641048168005193a17847f78e3f1c1e3c543f98fdb1eaa0d9438d84a70e56000412d8f291936099c64c8e1100163b740888837068e081c3fe8a2920d610944f78e5500aa0e2c02287e1002e327c00e8c990c6e00040f6826316062a7c30180350056042464b8455139e36f400d8b070c6100760028c990c6e28a40008c9d084a327c0f68c971b7a006c6818395033a1a5c46686310636202405d88e7095d005e85e84e3168e3174470873700c6435c2cf81c3013e325c414859b19e6212476489fb0446007c1c740059526001400580170002096c64d80050622099418c8263001618ac5ef8b5700420014000826504c618ac64b8b57193e0c4418c8a9f0016) (ReplayFast.packedGroup 4 0x32741268bcb053a325c005888b193631746f18c9f0996325c0f7800101520cfc009826904c62a2c6d582a509162c14294852105de0bdc03685dd074e323c114823f1492005c1ab8009097e013c24a400b8002325c0058a93193e327400c826904b6326c62e8003151616a40df40199526327c0098de30001005e29e81908007000c1cb401380060002005c047047a08a2003c00304f9001613185e28007006464c400189f2093454980011932325c0ea833d033a10741d2833d00962892000ca9f0002001402c40018002099c54f8a930002096c64b9041193e12ac003902d1eaa38fc7078c991dba04440788469068e081c3fe8c9d0bc23fbc7ed8005193617e479480b506ca1c6c253872b0026437c0058001062e0c0c18782691092312c56a8bfd16ae317476490ad17d2093432d86d506f61ddc4628755008a000c81a8e552092014400d8edd1d92327c255902d20823d5436886dd09e213ec3d08017217a2d8c39d81130e0a42c467980dd13f6157c381824f21ae04d4051401ba0d6007200bc02910e9004e0098007193a002c2188e550dca41ac00b400b95262a7c000825b193e12ac8208007193a002c2128e5520d640b47aa85e11fde00147ed8e3f1c1e326c79485f918ba012405a90ad06ca1c6c253801b21be2d5c5fe8c971d92)) (q (ReplayFast.packedGroup 3 0x67434b8ca5000a002c74c81df054a24c400b4003992e06740018c99153e312c00440038002003c0238013001a0d3464f80a9049a067434b80070016006465282a5091603f40df8b7f00060402007cc9f0002004c0ce8697001a0934054834d000e16a406f400d9606327c34b819d000209341ec8041069a02a400980f704ae07840778c9900020d3434b800d033a2a7c2128008801b0d9c00080410022003c00685a90c7e075c227401980260b4a00bc33f1099000e0018000800b004c002400b9426004a004cb5700020cfc5498c9f049a002434b85ab04ae362c64b80070ee2251a004caa9154e004c5498c9f0002) (ReplayFast.packedGroup 0 0x664c80011526000c0f68013193e02a4126833f192e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 10, ReplayFast.get4 done.1 0] = [0x408088008042400000050002000000000000020008000000820000080000000, 0x408088008082400000050002000000000000020008000000820000080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x408088008042400000050002000000000000020008000000820000080000000, 0x408088008082400000050002000000000000020008000000820000080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 10
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408088008042400000050002000000000000020008000000820000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x408088008042400000050002000000000000020008000000820000080000000 (by simp)
  refine peel_all [31, 53, 59, 87, 101, 157, 172, 174, 202, 205, 210, 219, 231, 235, 243, 250] 0x408088008042400000050002000000000000020008000000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j15.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408088008082400000050002000000000000020008000000820000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x408088008082400000050002000000000000020008000000820000080000000 (by simp)
  refine peel_all [31, 53, 59, 87, 101, 157, 172, 174, 202, 205, 211, 219, 231, 235, 243, 250] 0x408088008082400000050002000000000000020008000000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
