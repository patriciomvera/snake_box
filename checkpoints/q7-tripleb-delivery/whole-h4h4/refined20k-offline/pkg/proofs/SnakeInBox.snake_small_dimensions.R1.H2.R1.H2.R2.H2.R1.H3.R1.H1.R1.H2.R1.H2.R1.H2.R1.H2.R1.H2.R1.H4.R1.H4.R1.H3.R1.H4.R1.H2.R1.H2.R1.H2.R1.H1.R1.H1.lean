import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x144e82286)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c437851) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2b5)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1626bd578)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a433829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x101147) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14785e)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xe615429813) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1021842e851) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a625c49883) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1518f2)) (leaf 0x1762dc59893)) (.fork (leaf 0xf21642b855) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x2022043e841) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 42 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 50 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x149e8c288)) (leaf 0x1762bc568ab)) (.fork (leaf 0xe214426849) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61dc39863) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3a4728a5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x14e86c)) (leaf 0x1822c457891)) (.fork (leaf 0x1ae17c2b853) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1b235c64859)) (.fork (leaf 0x10317b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e31c61847)) (.fork (leaf 0xf61bc3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be2844f88f) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15b6af292)) (leaf 0x1622bc5588f)) (.fork (leaf 0xea1742c855) (leaf 0x6a054))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1cc33857) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde1a433863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x181efc2a8)) (leaf 0x17a2d452895)) (.fork (leaf 0x1b61742d84b) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 43 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 48 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 59 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x144858)) (leaf 0x1ce2bc53827)) (.fork (leaf 0xe21442784d) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xc21742681d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x165ec4586)) (leaf 0x1622bc568a9)) (.fork (leaf 0xee17c2c857) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e324638c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1566a5290)) (leaf 0x17a2b45288d)) (.fork (leaf 0xe616c29813) (leaf 0x5))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d42a835) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa25449815) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17aeee2a4)) (leaf 0x3643c85d0b61682cc51032)) (.fork (leaf 0xf21642b819) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1b634c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f821) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 47 4 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 57 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 121, 25] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14d69328a)) (leaf 0x1d62b45588b)) (.fork (leaf 0xae15429843) (leaf 0x110a1f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe15c2781f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x16fed829e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3783f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b232463889)) (.fork (leaf 0xf61ac2582b) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be27c4781f) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15eeb656a)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1aa1742a845) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43a859) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x202304588a1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23a4728a9)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1887092ac)) (leaf 0x17e2dc59837)) (.fork (leaf 0xf616c2984b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba3546685d)) (.fork (leaf 0x19626c45883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3446684d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 49 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x145e84286)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c428831) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2bd)) (leaf 0x1f22e45b899)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15e2444788b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x164ec2298)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b853) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1b435863) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x153ea028e)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe615c29843) (leaf 0x2023e460881))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439835) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1776e75cc)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642b819) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1be36c698cb)) (.fork (leaf 0x20220438841) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 42 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 51 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 46 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14c69128a)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xe214426811) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61cc29833) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da394628a5)) (.fork (leaf 0x16224447889) (leaf 0x118629450))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16ced229c)) (leaf 0x1e22c457831)) (.fork (leaf 0x1ae15c29817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c23646a859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61ec35863) (leaf 0x121892))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15deb4566)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1aa1642a845) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba35462895)) (.fork (leaf 0xee19c2b837) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1d239c54869)) (.fork (leaf 0x16e27c4b893) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1857032aa)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xf617c2d84b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 44 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 53 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 49 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 60 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x148e8a288)) (leaf 0x1d22a452889)) (.fork (leaf 0xe214427849) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61d439863) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023846e8d1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x168eca29a)) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae1642b847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x120810))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1498e2)) (leaf 0x1da2f45682d)) (.fork (leaf 0xaa14c22815) (leaf 0x4e01c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e636c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17e2ec5783f)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x10f195) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17e6f52a6)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b21642a849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d636c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14e29451883) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 43 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 58 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14f69728c)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xb615429843) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x12e25449883) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x172ede2a0)) (leaf 0x1762d459833)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be3746d8cb)) (.fork (leaf 0x2022043f879) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1616bb574)) (leaf 0x1de2bc5582f)) (.fork (leaf 0x1aa1d42a815) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19631c61883)) (.fork (leaf 0xe21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac658ab)) (.fork (leaf 0x114197) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x18bf102ae)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2444688b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3746684d)) (.fork (leaf 0x10716f) (leaf 0x12689c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x10e1a5) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 45 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 50 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x145683286)) (leaf 0x1ce2bc548a7)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021c436869) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2b9)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x11718d) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x14c8e8)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ca354628c3)) (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10c147) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x152e9e28e)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xe616c2b853) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439835) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x10f1bd)) (.fork (leaf 0x1021842c821) (leaf 0x11a804))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a626c49883) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x176ee65ca)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043c861) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b633c668cb)) (.fork (leaf 0x1da1b43584d) (leaf 0x123816))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 42 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 46 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14585a)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xc214426811) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1a233c66891)) (.fork (leaf 0xf61cc31853) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc217c2781f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12223c46889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x16bed029c)) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae15c29847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c23646a8c9)) (.fork (leaf 0x10817b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3946686d)) (.fork (leaf 0x13e26c4781f) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15d6b3294)) (leaf 0x1622bc5388f)) (.fork (leaf 0xea1642a845) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc2b837) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1558fa)) (leaf 0x17a2d452835)) (.fork (leaf 0x1b61742d81b) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c23746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12589a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 53 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 49 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x148689288)) (leaf 0x1d22a453889)) (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61d439853) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x17a2ec5983b)) (.fork (leaf 0xba1542681d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023846f8dd)) (.fork (leaf 0x19e27c4788b) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1686c929a)) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3583b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1576a7290)) (leaf 0x17a2b45282d)) (.fork (leaf 0xba15429815) (leaf 0x7))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc39857) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31843) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a815) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1538f6)) (leaf 0x1141b3)) (.fork (leaf 0x1b21642b819) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x124818))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10e1a1) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 43 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 47 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 58 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14685c)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xae15429813) (leaf 0x2023f46e8bd))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1101d1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a22c448889) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x150870)) (leaf 0x1762d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1101d9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ec3582b) (leaf 0x122814))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x160eba296)) (leaf 0x17e2bc5582f)) (.fork (leaf 0x1aa1d42a845) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e434839) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19631461883)) (.fork (leaf 0x1ce19c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239454869)) (.fork (leaf 0x10d197) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x15787e)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1181dd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x19a3144684d)) (.fork (leaf 0x10416f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 50 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x146685286)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x63e)) (leaf 0x1722d454839)) (.fork (leaf 0xc21742a84d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1656c3584)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215c29817) (leaf 0x420740c815))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4d893) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x148860)) (leaf 0x17a2c45682d)) (.fork (leaf 0x1a61cc2b853) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ce31c53867)) (.fork (leaf 0x1aa2644a893) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1528f4)) (leaf 0x1762cc49833)) (.fork (leaf 0xf21642b849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1be36c6585b)) (.fork (leaf 0x12622c41803) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21bc35867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 42 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(finish h)⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 51 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14ce9228a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1a214426811) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c234467891)) (.fork (leaf 0x1e61ec39833) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x118e2a452))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x14f8ee)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d85f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e25c4781f) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15e6b5568)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1aa1d42c855) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce19c31827) (leaf 0x11d88a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x15687c)) (leaf 0x1722dc59837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19623c45883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3446688d)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 44 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 49 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14968b288)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe214427811) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61dc39863) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1762cc5589b)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1696cb29a)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1b235c6a899)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x15a6ad292)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1aa1d42a853) (leaf 0x5d03a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1dc39857) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x103163) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x117195) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1548f8)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1b617c2e85b) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19224444809) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16629451883) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 43 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 52 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(inc h 48 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15069928c)) (leaf 0x1d62bc5588b)) (.fork (leaf 0xb615429813) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3a473867)) (.fork (leaf 0x16625449883) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x173ee02a0)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b855) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1be3746d85b)) (.fork (leaf 0x2022043f841) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x161ebc576)) (leaf 0x15e29c4782f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15222414809))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21c434867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1422644b889) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2344580d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c43786d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1131a5) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 45 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 50 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x144e82502)) (leaf 0x16e2bc548a7)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c437831) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2b7)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742d855) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x11518d) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14c868)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x105147) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1478de)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xb615c29843) (leaf 0x2023f460881))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439855) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x10e1bd)) (.fork (leaf 0x1021842c851) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3a473867)) (.fork (leaf 0x16626c49883) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x176ee62a2)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xb215c2a819) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba36c6589b)) (.fork (leaf 0x2022043c871) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f899) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 42 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x149e8c516)) (leaf 0x15e2b45588b)) (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc39853) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10d18f) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x14e8ec)) (leaf 0x1822c457831)) (.fork (leaf 0xae14c23817) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1b235c4c859)) (.fork (leaf 0x104a07) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14a864)) (leaf 0x1de2c4578ab)) (.fork (leaf 0xba1642a815) (leaf 0x79072))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc33837) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1a433863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x102145) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4c897) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x15587a)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d636c6588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12581a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 43 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1448d8)) (leaf 0x1622a453889)) (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61d439863) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x17e2f45d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x116a2b)) (.fork (leaf 0x15e27c4788b) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x14d86a)) (leaf 0x1822c4578ad)) (.fork (leaf 0xbe1642b817) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61cc3585b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61b435863) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x156ea6290)) (leaf 0x1da2f4568a5)) (.fork (leaf 0xb215429845) (leaf 0x85))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31823) (leaf 0x11b806))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x153876)) (leaf 0x10d1b3)) (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 47 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14d693524)) (leaf 0x1762bc558a3)) (.fork (leaf 0xe615c2a853) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3a03c0700d119c33064050)) (.fork (leaf 0x1e61cc29833) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a228448889) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1706d929e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021fc2f83f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14b866)) (leaf 0x15e2ac5382f)) (.fork (leaf 0xea15422815) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1d239464869)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x188f0a2ac)) (leaf 0x16e2cc53837)) (.fork (leaf 0xb614c2581b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1962ac45883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ba3346284d)) (.fork (leaf 0x10116f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 44 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 104 [103, 102, 100, 112, 120, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x145e84506)) (leaf 0x1ce2bc538a3)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2bf)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1656c3298)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xb215c29847) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1546a128e)) (leaf 0x17a2c45688d)) (.fork (leaf 0xe615c29813) (leaf 0x2023c470881))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0xb5563234))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee39c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x152874)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21842c857) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x20220430841) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f891) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 42 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 51 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 46 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x14c691520)) (leaf 0x1762b45588b)) (.fork (leaf 0x1a21c42884d) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61ec39853) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224447889) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x14f86e)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae17c2b817) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3d86f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1131c7)) (.fork (leaf 0xd618c2582b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15e6b5294)) (leaf 0x1622bc4782f)) (.fork (leaf 0xea1642a815) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba35462855)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x185703604)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b617c2d84b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 44 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 60 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x148e8a512)) (leaf 0x1d22c454889)) (.fork (leaf 0xc214427811) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61d439853) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x168eca592)) (leaf 0x1822c4578a9)) (.fork (leaf 0xee1642b817) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde1ac3184b) (leaf 0x120890))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x159eac292)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa15429845) (leaf 0x4f01e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x101163) (leaf 0xb956b236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x115195) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x154878)) (leaf 0x16a2cc52835)) (.fork (leaf 0xf21642a819) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15224444809) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b633c6588b)) (.fork (leaf 0x1de1bc35867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 43 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 48 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14fe9828c)) (leaf 0x1762bc5582b)) (.fork (leaf 0xe616c2a853) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1be17c2781f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13625449883) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1736df2a0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be3746d89b)) (.fork (leaf 0x2022043f861) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x161ebc296)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a631c61883)) (.fork (leaf 0xe21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13225c4a889) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x18c7112ae)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1b616c2581b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44688b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1da3344684d)) (.fork (leaf 0x108a0f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10f1a5) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 45 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 50 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 62 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x145683504)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c436851) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2bb)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742d84d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13e2444788b) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1646c1298)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ca31461845)) (.fork (leaf 0x102169) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15369f28e)) (leaf 0x1da2b45582d)) (.fork (leaf 0xb615c29813) (leaf 0x2023e470881))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1141bd)) (.fork (leaf 0x10218428821) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a62cc49883) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1776e72a2)) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642b849) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2022043c841) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b42682d) (leaf 0x123896))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x114a27)) (.fork (leaf 0x14227c4c821) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 42 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 51 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 46 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14be9028a)) (leaf 0x1762b4558a3)) (.fork (leaf 0x1a21842884d) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x102131) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14224447889) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x16c6d129c)) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43a86d) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61bc3582b) (leaf 0x121812))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15deb4294)) (leaf 0x1de2fc588af)) (.fork (leaf 0xb215422815) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x118a2f)) (.fork (leaf 0xde19c31827) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x184f022aa)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1b617c2d853) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13623445883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3346584d)) (.fork (leaf 0xde19c2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 44 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 53 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 49 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(inc h 60 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x148689510)) (leaf 0x1622a452889)) (.fork (leaf 0xc214427849) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e23c4580f) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1686c9590)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c23817) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x157ea8290)) (leaf 0x1da2f45688d)) (.fork (leaf 0xea15429845) (leaf 0x87))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17def42a6)) (leaf 0x17a2d459835)) (.fork (leaf 0xc21642a819) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x18628c41803) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1101a1) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 43 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 52 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 47 7 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 58 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1468dc)) (leaf 0x1762bc5588b)) (.fork (leaf 0x1a615c2a853) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x340580a012223846010) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1508f0)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1181d9)) (.fork (leaf 0x2022043f87d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x122894))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1616bb296)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1aa15422815) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e42c839) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a631461883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de3b4758cb)) (.fork (leaf 0x110197) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1578fe)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b616c2981b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2444688b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3746688d)) (.fork (leaf 0x10616f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 50 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x146685508)) (leaf 0x1ce2dc578a7)) (.fork (leaf 0xc21442784d) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1d439863) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742a81d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x165ec4298)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1642b853) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ca35462845)) (.fork (leaf 0xda1ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b627c4d893) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1488e0)) (leaf 0x1da2c45682d)) (.fork (leaf 0xe616c29843) (leaf 0x20238460881))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1822fc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a6ed2a4)) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x1b21642b849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1b634c6589b)) (.fork (leaf 0x14622c41803) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844f821) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 42 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 51 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 57 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14ce92522)) (leaf 0x1762b45582b)) (.fork (leaf 0xb615c2a853) (leaf 0x10ea1b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e234467851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x16f6d729e)) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xce595242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15eeb6294)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1aa1642a815) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3746a855)) (.fork (leaf 0x106a0b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1568fc)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1b617c2d81b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15626c45883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba3446684d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca29451825) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 44 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14968b514)) (leaf 0x15e2b4558a3)) (.fork (leaf 0xc214426849) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2d857) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1696cb594)) (leaf 0x1622bc54831)) (.fork (leaf 0xbe15c29817) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b235c6a859)) (.fork (leaf 0x102a03) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4d897) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15aeae292)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x1aa15429815) (leaf 0x6704e))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc39837) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x105163) (leaf 0xba56d236))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1816fb2a8)) (leaf 0x17a2e45a835)) (.fork (leaf 0x1b61742d853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15226444809) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d633c6584b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e634c59873)) (.fork (leaf 0x16629c51883) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 43 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 59 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x150e9a28c)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xe615429843) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842f859) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16625c49883) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x151872)) (leaf 0x1762dc598a3)) (.fork (leaf 0xb215c2a849) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x2022043e871) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43584d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1de39c678af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1626bd296)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x19222424809))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21a433849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1722644b889) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2b3)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x19e32c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1161a5) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 45 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 50 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1640588828687130c25f8232867f00245dd8c1318790cf657b8aff18dd0cde54c833686772bac5728c6e8673113c2288226866f2a7411a43358746089a199c80b0fc50cc64468d07110d0c9e09b813904650c9633286348647262c190cb5f165d0c7e31a831d88961124113431b853232c414a4315888210fc11342c3946e0b0a189c40d082608ca188d0fd221909f613e8f5685fb09f47aa42fb84fa3d4a17cc27d1ea10bde13e8f4e8233046473642f5823239aa179c1191cd10bc608c8e6685df0464732425584aa397a176c2551cb90bae12a8e5a85d3095472c42e784aa395a12ec25d1c810b9612e8e3e85c7097471e42e184ba38ea16fc25d1c710b761448dde85b70a246ee42d98512376a16bc2891bb10b560c48dbc84ff09fc6d642d384fe36aa142c2851b3d0a361428d9c84cf363c14682671b010b461468d7c859f314c3fb42cd98a61d5a165cc5506fd0b266288360830731540c1405b98aa016a163cc19134a2d3a162ca4d05872bf456b42c1911a33e444542bf888e089a15ec80511150ae662f85d706f20ffa158c23d0e9e290c3a442ad825a316a145cf6b1eda0a1e4d3837b18bd09f67a580011e9909ee62d8129005a04ba135c08300f5098e1e4806507a1098621884bf06d212da12ece35047e38da12ace53102239520c5ce43195a391208cce610486398a085ce090216382a005c00b1c363824705818b001609e41448e1b0232373c6ef8df1001638746fc8e028317378c6528de48233382c7048dc51932371a005c2ad02320a246f082791ba60a1c6e1827f1b66062c12e826104c609ac12a800b221644246a1400b8016354212ac2551abd09ae13d8d6884c709ac6bb426184c6361a12ec25d1b2d062e13e8da482330a2413c818904fe0a146fa8df71bc637946ef8dcf1ba237146e38dbf1b5a367c08c826704c235fc6c08d7b1ade062c6b641199b1e36246c5811905150ab66fc8e06851b0a346b582371ad90a361308d6e85171e8c62d42899baa09046eb427983120a1c6e0418985120a2c13c826704c236446c98d8b1afe36046bd8d6f031235b2145c2851b410a2613f8dae850f0a1c142827d1b450a1e13f8db0850b36640018d9a84ff369c11e8da884fb097413c8d9484bb098c12e8d8484c709ac1318d7484d709ec1358d6684f709ec13e9109220e350213ec00b1a9d09ee12a8d5c84f309741338d8284bb098c12e8d7284c709ac1318d6484d709ac13c9107220a34fa13cc00b1a9909ae12a8d5a84cf09741308d7084bb098c12e8d6284c7098c1339105220634f2133c00b1a95098e12a8d5884c309746b0826104c6440487f8d3884c7002c6a3426184aa355212ec25d04c2440c8808d3a84c3002c6a4425d9aae095662a8d52801731446a24009801233cc005424f801233c4005424d801233bc005424b801233b40054249801233a400540078012333c0054005800a31fc0034243800a31f40034241800a31ec0034003800a31e40034001800231dc001423f800231d4001423d800231cc0014237800231c4001423598ae314c635423398aa3144634422998a6315c633422798a2315463242258016313400442138016312400442118016311c004420f80163114004420d9872002a0ffcc35001507f6615800a83f730a400541f9984e002a0fbcb1b001507c658b800a83db2c5400541eb937e001a0f4c9b9000d079e4d9800683cb26c400341e3935e001a0e7c9ad000d07364bb8002839725bc00541c992da002a0e3c9690015071640d80068387204c00341c18fc2000a0dfc7df000506f63ee800283731f6c00141b78fb2000a0dac789000d06c63c28006835b1df400341ab8e82000a0d4c73f0005069639e8002833b1cd400341978e66001a0cac731000d064e396800683231cac003418f8e52001a0c6c727000d062e373800283131b940014187800e1b8c002417d800e1b840024171800e1b7c0024161800e1b6c002415f800e1b64002415d80061b5c000415b80061b54000415980061b4c000415780061b44000415580061b3c000414780061b34000414580121b2c005413580121b24005412780121b04005412580121af400541238cee002208dc6090011045e3038008822b151400441138a860022087c53f001103e61ca800481ef0e4c00240f3871e0012078c38d000903be1c5800481db0e2400240eb870e0012073c34b000103961a4800081c70d1c00040e1868a000206fc3430001037619c800881b30cd400440d586660022069c331001103460cb8004819b065400240c983260012061c191000902ee0c780048173063400240b78316001205ac189000902ce0c380048163057400040af82b60002056c159000102ae05d8004815302e40024097816e0012048c0b5000901fe059800480f302c40024077815e001203ac0ad000901c6055800480df02a4002406d80ea0002035c071000901a6037800480cf01b4002406580d60012031c06900090186033800480bf0194002404980c60012016c061000900ae02f8004805300b40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x19fe53b8c608cfb286c62f46799426317a33bca1518bd152611f816288f711ec630447f88fe3182240c48118c112162428c60849309242a444838906318233ac23d00f503ee07d8c58820b041462c40fd81fa316207fc0ff18b1040e0818c588ce708dc017419984860662305c24b0c1501ce00180728ce308fc3f14341800e0d02200c40118bd19361278c368813102462f43ff87fe317a31fcbe518c518ee5f48c628c73002461e463797c2318a31ac92d18b918ce5f58c628c532f8c631412b8256316a094c12918b5189631b8c628c471eec62d461d847a1d22309c7bf18b518263da8c5a8c0f1ef462d45f98f72316a2bfc92918b915e64928c5c85c7002435a42d98af215fc636428585c60b647148e2b1c42387c6fc8c59027e316c7048e0f1bfa0a146f187971bc90b6616c8e090bf231646fc8dfd050a378c0638de48c0b31744938d111255036e1d883b7044d035e06d80d7044d180e62d832900a204a2300cea111323a8a097c12f18b517fe11b87190de90af644882bc8bfb0cc40e188950469100e62f83ff08060db403482328b07160c6c642d985b2384a2b6c56d21a117ee2b690ce8bf30b6470a45698ad236e22b0c5611b9117de01e806b079517d60528329051d17ce4c68a7a8be342ac5da90ac8bdf3efc20a8fc08bdb3bc44838ef28bd3404454f90128bcf0efc29b87b30255178e5808c5a8bb70f2407883ca8ba33cc41df8f2e8b673bf477f8ef11de63b946668edc8b5b3efc5138fc08b572aa463745a998b203f464e80fa8b4b2554492459b8f2a24922ccc5e31782317a2c8c3d119060f322c7c33b15b9161e62c8105190604022c2c5e1034216e2202c829106208a21dfc95918b90b6e1df8c6285ab203c44142ad82de1162144c16f0606075213cc71b0e3a09762028c5e84ab21044218228831708dc37a4189907a20d41144133948628fc114411998b60ab464b81328217130425e8c6c82132b6c6998ad681d32ba4576834b0919002e0c585850232095413f8e5104ba0b6c16a800b031209e41448e311c3e38cc6f18df90212378c70f8db501d23162084cdbd1ba2042c6f28de31c42387c6e28dc702121e7c62d410b9bbe37346ee8df31c06042c70b42d585aa37b46fc8e0085b737e416d8e031c32002c71945858ace39ea0c5ce8d1d1616140c58e7c8b0b09fc72682ed05ea0b962b38e7884ff0b942c282d91c3209fc16d8e048b0b38bc16c8e131c12382c7168e211952387a16cc27f1bf23802142c2671bd109fe13382d51bdd099e16c85850b0e09fc142858304cd161e2b48dba8b0b15846e545838b06316c6c5871d1b11160e6c480591b1515f679e80071e7d15ce7bc80051ef515c62b88c5b208614dc8204571a0820f14821456fa142172c851456da19a13e4865456ba1da093c87742dda1ea002487b42db85aa37cc16e856104f2373a16ac2db0ad615a416a456b8ac237322b4cdb518b2023c6db45679cde31744228e708acb021c62c456386c22b5a2b0cdc5014e371a2afcc6108620d6c242455d86e60ec41aa455b98c62904278455998be286c50a81e70e1e08d22a3ca29145a08d22a2c3450451067644381c3033a08d22a1cb311a422cca2a0ca7118c110b61118c6c8387220c0e18886884710b421182328a7f11cc29ec09d046514ee808901307d22abc63045338442074a28dc295051e02dc0c142bf88860afa289cb851a262e32287c63b18c5143662d87950a0f25543da44fd98c630645f044fb895e03bc25a44f997f2193463144f5853a0a7c1518233083e12a463644f3845608b411344f197ea2faa274c5bb0b7e31b2271c93b18b200fc07f44e198da0c6414e829489b3324c13a44d7834213160b6820303b512b614f816d04ed12ae01f8106895316ec21083d0894f08b403d41f783ee072c0ff8c6e8943155c2aa8226893716f42e08c6c892f317c202840919120f1462d449598c226345748a4117ea1222247cc6114ee348453c41ad98b61ee40d687b4891b0c4c1e5448994e63182239c28f052a02dc235c2a10465118e04680fc88c3420c5b1908488bf2aac558823488bb2aac5548ab1046a116e4508c6e88b309c4647827488ab2be45818c6e80b3016438f8c5e88a70dc426784b0871f19941c7444f94b21e6456b436194b20d8221fd0d30cda435221cc40318bd0fb658383ec880f3a9c75e43fd9de20a9477943fb99ee1efa098c13118b50fe662e8821125d0fde53d8c6087eb0a1c5a843f396a234945aa43f1904e0fbe3f587e287db258c61e43eba16a092c85b43e9a022131480943e78266316a1f2c4330c7104b662d8c9502590f8e7f18ff887c34134124904e87bf2ee45c743d9a1ae0f621eecc5f0bc2100a1c6c38d21c10f661c690de87af2d745ad8c6e878b2c442998c5e8787304c6058c6e877f18fc66286348773295c1c543af9826256c61e43ad8fe208d21d4cc5f0bc210121ccc64b072f08bc31d439591661f8a1c9c64b0c750e4650d8cf914310e3e1178640871b436c12690dc8717232c4648228870f29541c34389904a2e3a1c3ca5304510dfe5108a2318dd0dee62f8a1086df3174416892c86cf293457e8ae086cb2554494436194ae08a21a9cc5f06a233542014351880e317a1a7c8c318c50d3631c8c6286970e7c1cc8226866b0eac19a434997f62f8a1a3c1770531)) (q (ReplayFast.packedGroup 6 0xa623b6c837106608a23b5c1a7044d1d9605380a50c111d8e63783d7173e2cc23afc52b018a13fa3aecbad112e221a3adc94b12b60f5a3abc1ad0bf2065c39d419d8d1e19dc0f1819c8eab20ac41382288ea31bec0c5474d8066118a253cc5901961c8a223c4470196129a3a5c169033615223a4c83917722e0a3a3c2a1013a0a4a3a2cc610e9e301c3a047059022203414940d781ae1c123a1c82707dd1d06630898d0de11cfe4c186908e7b199433686368e772d7c5b082348e73081c39bc03d0d2d1cd6649848285330a5c64d82988e67192c27c86288e6320b45cc8b8e8e5f2614354446398b20c0c2314317862e0cac636472d929624d434a472b8066033c0cf86728e530ddc1aa472798c2192c042847c87330e646314725848e0914113472398b20c0c04080fc8e43080c1038342861f0c3c345471f82f615222a9c5530aa2089a38bc1d319660752385c203040e08ca382c52b09fd129e0518081094d1c0e181816903a91c066318bf50c511bfe01a81bb0ce51bde0468c608deb2674348451795da145c63046f395da2ba462c85c3007e0f2a378cc6115d21222377cc5d104224dc31a46ed98ba20dc3cd85788dd731640828c9101fd15a684385688dd3419483c46bfa0ca41d217dd05b20720bea35ed015204d1aee7f690068d733fb480046b79f8a3f6a145c28b1f5d15f67cc8fae8ae715f42b946b59dee3c2a359cecd1dc11ac67668ee686970d2c75e46af9d023a6216fc2df1d251ab67408e928ba3174435f90168ba30bdc35e900285ef0bdc35d8fee85ef0bac35c8fdc85d70b5c35b8fc685af0a2c2e88fb085170a2c16b82eb05ee3d82145c28b1f350b5e35582d70d6a3c8a355c6ab0d663c32355c69f0d623be234fc69f0d5e3b8a34fc69f0d5a3b3a34fc34b0d563afa2b3ccc50c921914270434b85de159c75442ef85be0bbc74a426b847a004c18a826a85bf0b9c16f8e82805f003c006823700a60d2c017466f98ba20dc4aa879112490e56419823f10161fb41ca43f1847e23241f8456f92ce1d722b6cb130eb515ae5e387fc870730c455a432f98621f5a0c2c32f03090d8e337838285a31a7c1b1426784ce383c168856f1c4d0b9e13382e70ad638421f5c3eb0ad91b0e1f586c28dcf420484746e5a0fe423a371d06120e11b86830906e8dbf40c42b046dda01a408a36dd00f20411b6680690208daf3f8c7fd46d59f763f42369cfbd1fa11b467de8fd28d9f0be47d2427d9e2e09f2366cf1904f91b2e7778f008d933bb478046c79dde3c0a17acec51db1002e0058eb485db002c759426785da099c6f542ed9bce37fa16ed0e505b90b9687290e884ff09fc74e42d384fe3a6a005c27f00163a7a142c2d31d0909fe36382e505ea0bb4142827f1c9d1b1e1698e888d8b0b4c74342dda1ce0b721c6d0d9071915b6864856c8d87431c2b645fba18a17ea360d0c30bf50fae84f83ea8b07426c2c14571a132160a2b4d0970ad1158681f856085fb40f417e43e1a0760f842b8904687c30f8482946bf9ffe1af67f586bb9fb21ae67e186b79f5a17461458f9685f33d9c17c42f39eca0bca178cf6305e115ce7af82ea85170bdc2e885731eba0a2c7b745738ae63df22e8cf891f1509f6795827c85d33c9c17442e19e4a0b822becf2105ad0bde35a82f70afa3c7c2e88f328afb15f47a046b59e121ace77a86b19dbe1abe76586ad9d761aae75285679d220bbe16f8e7e85cf389416842df8ade159c17782e71c8e388c16f45678ace39ca2b7ce0d0ad7379c6fd428d9af60a32188cd7905190b7618882dd0ad643ca16ec2dd21f50c46188856f0ad643c22b7c2dd21f10fae1f590b30ade42a21f5c3eb2179160e2c190b10ade429a2c1c3eb217515a62b490af0ade42922b4c3eb217115862b08571209515861f0905685fb0bf42b8904885fb0f8482a42fb85f615c482242fb87c2414217cc2f905f60a2c7bb42fb8ae63e1217ccf891f250bce17982f905163dd217cc5731f050bce7c48f9085e30bc4179828b1ee50bce2b98f8085e33e247c742eb85d60bc41458f7085e315cc7bf42eb9f123e3213ec27d05d6174479d42eb8afa3d22174c2fd05d2174479c42e98afa3d1a170c2fb05c2174479b42e18afa3d1216bc2f905ae174479a42d78afa3d0a169c2d305e60a1472582ea85a7159c73b42d185a20bc417482e11c910b462b38e74851b0b5c2b0856905a60a3416885828b571fb445d86708a6f40dc81a8537206a145c81b453795da31821e2c3c50a6e316a27ac2a109e91176557845c863f318c330831e8367318c332831e82c708fc0d9817b02c514ee80890130a7616aa354c001133e25f2353c23d0e9a1d2203dc23d010201ea352cc5d12aa166a2aec0010ab914ce11e80bf013e01ea26cc29f02da136425644f1807a14ca1f7c23f07dd129e11e84a687db13c4631400980120fb21d7c009075d1a8e0048c3c8d430e941ce82c518bd1136631844d06490cce11f83328d3b12d466b84b68d3712e464b84b28d332b646808ae08d2f075c65581d8825b04b409843918722317a34ac92918b902f612080bc8c7b18f4631447d88fa3182348c00112f9092e1258bcc849b0934616468f9422317a127c24f0d5104060808c588d1724ac62e4689924e3172342ca7918c11a0e53a8c60867f2c0c19f41839022060a1aac00106a9) (q (ReplayFast.packedGroup 6 0x317a471cc5b112a14c40778233064e013409848db807620c2466c0f301ee16423e5c9a30d210dbe5fb8bec829f31640a782ff01f5034e2e188cd0cf61a1c30b86270c3e18b406985b106dd03763ce87cb01b9234614b8c950525231602685e686df23b44628c5918ba00e446888b918ba22dc1b78c590072317405681d911c6316c09c88d30f3a03721b7c36f0f3a1f2c06e48c5918a236c2a448ed98b223a60b4830304dd239e28a878882070d7c4c2847c81bb316401d85150205034e0d380d301ba05a42a448d398ba22dc49b860491a3086c10f810a86df3174473868b11a222e206ec0dd11a60dba06ec0b1015a09c413780b701ba0d0c085836f043e00f40ec48d398ba22dc476893b0c090dbe62e8bb30e61034e62e8c5911f602b406988b7060609ba069cc59015a23fc05680b118b223bc1b788d318ba1e5462d8c59097e20b40b98343064e034c4748bb311f1234e640830103b2042c05a821f06850dbe62e8c5911de1e5462d879d097e23b40b9836f06860c9c1df88f711a523fe181826e91f7069c0b4854891f32e6c5c748f780560462476c0b1015a23b2477c0b1015a31744758937127623b603181db016a0d0a475c30b04dd23a6214851500760f2a46bc3bf12a2235a473c3bf12aa254446b8c5a91cb24fc07d803b18b1045e089811718d9238e62e882106c9238601d823291bf317445b89370c09237628b8ae908f922ee45d8c5c91b705cc1a148d7814a0a3a469c79d0f960412468c03918b1034e62e879d0f2a042c4688c5d00561bac06e80d30dde20844a882450cca0a540528c5b12aa1e5449848d182320efc37748cd811a3162463c9510dd923160b28342917b30645f647cb8f2a1f2c62c48bb92a21bba45cc9371276075a458c0a5025505d60ba81a70a9122763cd83608f2f227413d84fb0465031e063879718b50e1e60c838717d922be7d48c5f1f923f2c2d68f950af9228660d8636913b316c09b809b025d225e7508ea30432088411948958a621cd605284ae8abf10c41ad87350abd02e60ea80b903ad181e62d85f919f6181a449c26f017609ca448c35d07a1223638d85f8905704ec09e8c6c8f0725543c142e784ce0b9c09f8e088ea31e4441587150ea122161df8951052d22061e38cdb079d21fe630847b19c211f243ec64b08f91b7e582879515ad137628b83c509ba2b821b2c79506c917c612182348a6f14dc36f42fba0b214dc17d45698be215a21f0c53707c11b1618886c48ae71ecc2b942f18f660bc2179c7b305e51b3e3d986ce85a70c44169428586220a1213fc31104fd0bde14687b306220bdc80042d786221ecc14682d685170a3418887b305151a7e188828d0d3d0bae14683110f660bac7ed42df851a0c4416f46ab86220a34355434b86220a341a542ef86220a3417742e786220a34173426786220a3413342f580160bd21f5c5f107d51b0e2f886c28b0717c42c145718be215c2371d0590dc51b8682c86e085fb14dc17e45618a6e40cc2b04879a0b2417243bd05920bd21d662c813900720412439c17f0a9121c63c78a5915ad21be1bb84ae80c7075403181da8b4b169462e486d87fa3bf2435cb91172a31ba434c851049231b2433c103190204023e4c99f0f9121963418d1d0cfd218e5238a490451218662c8509006a03f242fcc5f0e362efc347485b877e2544117831a874f13242688c6c87430e841d38226872f318c332839685db0bb4114485790a20f2a429c30301f92146207841118d9213e57e8ae2909302340478488908b2ba456c483198b203fc6478102905f021c15082769053316401f851508c5209e62e857f0c6a1e441c5481b871a1b041ec881a90472e5c5c6481f844e05a413b481d811a3162176cbf5130a2cb2005c31105da002c3ec8e8e80170b4c00543119c8605bc722428d8622010c146481ba1d60b7230ec78f0ed2187240cc5d70b71205e3008e7c902b147c27f4813878a2c0425c47938f261c4c0c5480386e212fc34d413f9c4204fc70f41e783ce2d523fec05100aa316c5828c5e8ff7141427f47f98f1e1e4c11447f780a61fd601986728fdf188c0c68608808f00c402386728fd3317c5dc871b0d1d1f9e1ba83548f6b00dc33941e783ce2d3a04ac0950f691f8e041853284cf37e413347e181121c2a3efc14f06811f767ce8fb28fb7040403080fc8fb33a841058ea28faf404426a90128f571eac62f41c5900a2d540e2888a8fab419c83b47d19d923b423e7c28709711f2e09c8c5a88bf404422f901283630fdc0d884888f93260434847c5813202f23e1c32701fd1f064078bb305aa063c44547bf8e36316a3dece211c3e1eee0a6815304651ee633882288f6f402480e47b580fa19d23d9cf5906be3d6a3d8c0550e551ebe4cb867c8f5b2ecc16a47ab934a2ec433e47a9976e18e23d3c90304691e967688ee48f47317c3888bb90ced1bee37d82288df31be40c547a18c9618921fcc93707f11e7e06580cf044d0d7e4c7835f18c11e2e4c386a88f13170c01f83c88f0f0a4c65782948f0b08a43b6818a86fb0df454884ae8f0724dc41089308f03316401c815301fd07e60fc8c6e8eff176c38581d68efb318c33282da8ef720ec2bc477998c619941cc477797ea318c27c822f0a1d1dd62bc8d0d0d151dce5df82d4815f111c2798227015e09ba3b8c29f02ee) (ReplayFast.packedGroup 6 0x77a185c30b06ca3172247c3cd19a20f2a032c06500d203ea1c3c21b043e31b219ec0a10ce90a0605f80c1044d05ae2888c6c816305a405841178bb617dc11940d390ee41aa058c62b0c2e034c62c8117047e317430f862d0c4e02c444e87950f361e640b58c5b0452093462f8387116e11642da85490502044c4d186908163316405880d30d2618ac30b86270c3e18b42478bdd17be1a8c2da833c8d470c0c470448f98ba181447288eb060e02340478c61148223843ba8935127a255c5ad8b5d07ae163c19d81f1091d0e1e62f823f070e0294089433d98ba208445b84590eaa045c2a4828116b62d74351857f1292255c3ce83c5067a12d45d082c50c9a2314575881c8f3b2b742c7879c8d4722dc48888eb126a24f40468c61067a163c5de86a2867b0f1419e48e5926e24ec470c1a712151bde57486f707a1237e0468494903b31842ca87cf86ba08ca08bcbf5022d1e7628b8c61011a12023aeccd109010cf619e84b48de31e6c3cc822889eb023404786f088ab04a464e812a87a3145c5748480816318ac30f861718ba034c11f80b1113a1e5462d879b0f3205ac11f82290d22268c143869a849b1a444ce89a10d3505ae3cd823f0f3208a462c835f130a1652058c0b118b1044e25a8cd3096502c622a80b102260d7c0b541138162115406981130c2e18ac126898f11f505ae0b58b2e8227069c181890a816313d422a823f0d26044c1b080d318ba19ec34386170c4e187c316862b02d2242446984590eba02c42a4887310220a0425a8c19070e2d441fa838a816302c42d883d10a2e2b623aec23f06c216545748ad88b2b31842428c9108fd13d611f869302260d841e28ad687a315242ca83d104c613d23aac8b702cd115606986170c562fd408b43f593461f3a089c6270c5a044c5e88169034e115208bcc610a2a0234240411381a61a4c30f862d0c56189c1fa80d30d263174313861f0c5a18ac5ee8bdf022605a408b424d98b2318440e824c87eb069c0b4854910220fd45268bdb02fe2d44143869b0cde316a22ac549102221cc5d98b5487eb31745f68c19106e169462d80a5022612d42988c5e858f145c56c424d8a2a121c240898f11f5045e62f839d0b6a045c56b416396ae341c5a84113858a2b5c36f83c518b6043e05284b481a71a4c62e86870c2e189c30f862d0c56034c6308a410f3a23b41638113119622dc5ee8bd7071631640878ad9058a2b5c36f83c518b60294257828702d22bac62e816308b2242415287550e320fd40bf88d70afe1d7449a824d08a90fd65df8b56821f059c6308a41108a317c1ce831311be1164091829d11c216542c584e90a9221cc087881107ea1022470cc6118be0e740b3831314822334119803b079a12344c78517109223a2126caaf0499237e0b78b2f131e170c2c8411798be1524439881102e62d545a8831317860a1c24b411398b21e7434980d318c22904422879d0d26034c6308a410226145c56c411381a60b1c6308113131e318448388e4822723843ce862d0c4e185c0b488e50cf61a1c08985950a92237c0b984590466048c01d81171101044e08985b104c6234c0b38232822715240b982330076234c4408459053a044c21488fe918b317c62e854911a6255422c8c5b050204e4462490d809a04b2483cbf511f523fe0918c6c822f0a7408b48e18d2631743ce862d0c3e185c069816911ca1dd41df8c6114821a1c3158bf511c2237c22c8123053a23fa470cc5d119a23843508ad711be0f1422c828109f523fe26384e891cb069c01f85c30e052386466839d11f22b5c62f828f160a12a60528c5a858f24243ce869301a631845208c5d0c2e189c30f862d0c5612a42d88ad715b20f140f6851715d63164350839d18be1b7c5818c5b058e02b447288c312a21dd2163c54910e6234c22c8811148223845ee8281058d238662e877512920f5a254c79d01a6318462e86270c5a23fc05680b110e6243428b8ae915d62b9462c890f015a20443ce869301a631845208c5d0cf61a1c30b861f0c5a18ac45b8bdd08b2048c05b8281053a0b1c62f831318be238401d823301e603bc25488cd18da162c48348e198c222044c788e0921f1dd44ab894907ad2436349879d01a631845208ad8811f023c62c490b8b86238a484c1a718b200fc2e18702918f231c62e48e598ba234405280bb09f6208446b8233064e15fc12c88e4858f2efc1638b4f15ae0a1c1e284ae920f043c204459988720d442cc8287169d2416026823291ff24143ce86270c5a05a42a488d30b2a034c630867b0d0e185c28b8ae918b21164466812311fe0a74119803b0796044c2148c6c920b1a4c0698c6114821e7456c4903916e2fec5f648ed8f3a1a4c0698c610c4e18b447648ff8c2e18b40b38c5891f72cbc6818b3491c331845fa8a410b86238247cc8c318362fb2470cc6111f20fdc62c8517119a238247ccab10e7623de00188ef899e08ca476c98514822b6428b8ae918b2069c0b485c30a921aa462f839d119a05cc47048e3807e0752470c8e1091b0e74246479d8c2e034c6308a4118ba1e6c11f8799045218ac316861f0c4e1e743ca8c5911da1cbc62f8c5b130a059c05288e313461a420b3c167053e1162476cc5b148208fc62e88b717f60e1c05288ed034e15240b288e30e5e317a476cc5b014a29040b988e30e5e)))) (q (q (ReplayFast.packedGroup 6 0xe744288c6d0b9e1022531ca6318b129962358233011609da531ca4118c225cc11881cf0a2a02341908a5f16be05bc59a8303146a136401f85cb13d6074c03380fa94bf2d7c47d4a5d8a4e296e25b8c9b097129561a18433090d294e1b983fe94933164044851510cd058e0f281eb02c528d6181882e8f532c1c3d44a2d98be14c402b8a2c946708a44768690945b317c2f0839d07fd0b9e17381e99bc6031c6f241cf839e07a40b14a298e362c2c50e4a278b323eda1ccc6650866192c1a68ceb0731289611380a3095d288e45988b504510ad618982b510a1150663085411a661a0a510cc6115d20fda50fc08f011a1a0a50dc8410ce128665a98d2716a9285e0b78b2c8be3133c55585f0942b00e402481d29427316409c89dc942319a439a4a0386f219a444a4a0198ba22dc30249ff9f7e108c7e049f385c23bec78744e5818e145c2728ad8886310c41134931886627ca3fcc7f9126127f62578ce1096127ee3a48c5c93f3025c11949f598b220c40828517109127ce1a18803096a026c11949f1901e2d62170c87705c115ce43b857285d321dc17446cd90ee1b3213ec87704f90b5e43b82d6851721dc14542eb90ee0baa3e1cc5901721f0a4f7cc6117f612224f5cc6104660d0c1ae848293d313e431945f18be208ca4f3c83912aa221a4f2c43106ab0da41aa49e3816a02cc0ed47e1890a12041ae87e093c3317c582819c8c8f191c12749df863a0d324eecc5900721baa2d5c8090b55276e1e2881313aa24524eccc5d10661a924ebc1810aed275625c8077095d0d266318a410691274e6318a4d0c6d1f4611d844b014201ea2f6c5e91ff916ce77e85b30bda1f4244dc5170a12145456c8a4118c12016402889b1115274638d89550385273e7df8a311f812736324824e93971c6434748bb95d22b82388c8ab117519e63888a310cf127265fa88bc927b2b6446486f0926b24d449e8c6e938f145c5748788928f1e6c1624783916e1e0a03cc079128d27160438106932b31744618994926f021c49b49c3826e021c07d43a998be0c4c1d449c183e60a3a4dfc2a3053a31b24dec099025d26ee574869893730c1c31a49b7853e05e4468425d98be1024644825c936b24cc4a486349367316409b894682d714740b549b1901a19c24d7c79904a926b663189730c6d26ae14c829f0a7d26a6052852b095d21de78e83071e3509fe43b827f134e3a5a13fc27f1d5d269e7508ea3197e3a3a21bcfd71faa10dc5228c608f9b13e45fa84808f8f1f1c3e68234934313e4308863a90e708ac2a78872933b0234181826f1337330413649978a0a0b1a4cacc5d12a220ec2bc40ef81d603bc241499195d2145c1e880f308f90dae1b58354931f2ecc5cb8b8e931306bc37e498798b2145401f85a8801b0a04006478d8f1a1e44114420998be015c29683fe840b08241028c6c929708cc235808b128301e44a0894b017925f673e86af1d563ab43ec8e8f0d5919fe6308aed0cfd25ee610863892f32604099869092ef05b410c81da8e3b406480d85e91ffa1ae202cc71d00b2316a4bac08d04dd25ce21b8a4118c1218e431892892e329345808ad692df31842418c9309091b2e1e288448d8f1b2c3638ef11de63ba46668edc841b2ba45208ae283f308340fc48578022005c15f83730eb7149c2574757878a2c14257837318bd1b8e27488568dc3316c3ad87568ac3158437142f18ac21b82170c2e105e10b4e1698eae90ef09fc75846e390ee1b8a17cc87720d90bce17987b305f23e9a4b6c2f31f4516661798fa086a70d4c2cc47f382c21fca495c99512551fde0ab8147122d1f1601087c482eb05940ba46fd81821fda335cc590dfa214a1bec66b06f90fe61fc8c5c8e5b1cb462e46ff98c62fd45f1426b87561bfa006c00d04d515361d8854c869701441a5496b9456108c51885f090cb219463047758eea3172397ca3f0e5d0b3604782cc85930d7c16446af8d8a1aba4b4c4310975259e60c863292cb22dc314496198c6128431247e797ea318a2a6c54d0fcd0bf681682fc92bf2ecc0e145c98b92093a4aecbf50c651fce39d87f3165d25663f68670929f28e44d18928929b14b427f40c7818e316229bc5370dc10d2e060819f0fe90bbe177834b080e1f6474743e78b862144247412f98b604bc64483e6929701bc03a8272928f31640438586928b2ec43984879a0320f8643c902907c1250e49d8578928302440558272927f05ac434407980f2025c139493b918222fc11449378042007c00c846b0f8924c65828ad68c9b300c326492f98ba0c1c496c57f1a321a22215cfbf08563f02495c97f0d2124a64c28690884f3f042138fbe924f3efc66f8fc08d7b1af417d4923948a248a492c109124710cc630492198ba15fc34483bf1a320a5248fcc630c4a339431e467798be2c1438d86768f5f317c57e87ae923b316c58286089237077464281da90cf219c62c4917976606245c1491581ee08ca489c26f00fe09d2488cee51df50b9e62c8df905cd243e5fb8b348f8b0c9c3e2446b853e11aa484cc59007e0c0c07d4907887623fe32586408e9b31642828c59019e1d32476ca4b149e08a2472c0350791231609d813d05b20c9a422cc5f073a0ae240eca4110891e7639d8b548eab317c12e8cd308711a8e60c83ec8bef2904422427b878a2c1413d436582d2) (q (ReplayFast.packedGroup 6 0x31822cdc59b18b928c655f8c6287cb0f9463146b78d6e31724f2ca3118c11bd651c86f493972a8463143998732318a33cc67918bd258e4e58c5e8f071e543c147f382e21fca365cb050d951d5e58087568f8b007c3e2455f8abe3182017c0c1005d1ea64b187a88fa302fc3e8471186b227922a7c71118b905d62a78174901b22fc4068742954f1c643d6c9510f5904a60948aa696db2ba44274b6b90722d32486cc5b02722432402c94910092da6325899c96cf02042994b299c42387c59487bc833f0c1c344419b833e066c1134b65929e09525afc08b01792d461478075052d2d364a888ab0af12d2e1df8578961b2c342354b498716262a5a3c16f04dd1eae57e87aa94fb317c4d28a7c968b1364325894a954b2c045524b4390561baa203c4070d61284e38988828fd32a0456e45d198be26943f4453b94260d0a003c5d1000e14ea59fc1db190207624bec97d151d2cf628483d295730de455c4b3b8e1a184a595cae515f22b8235ac387046515ce35a8572965300143e34aad83ba05bc596445588aa316a549caad18b5273e194812888ab029419484548b37254c2cd48ad85f241ea35acad50d69200645688008afb3e5462f8fab0bde15f2493c3d716a90c467df8fc1139e0c4242fc99f10bd22be5498927115d2c8e7d983d4963b18b430b826e96372ba456c419598c619840ca4b0b9e260ba239bcb0b0e6e29fa58cd08316c642122a2c4d50a8921be3308227063a21ba58bceab151d0f1e1e383c8944b0afc5124b15881a2242589c6450c811d8604d84d509610f9632583e487ab3f2454943c787aa0f1a353c7610d4d2c465748a9d8de22b62163ca9d058e0f22586c41f137d13b61e284ed15c12c2e808901314fe134c265838695ff33041484af584562bce0bd85f484e309c4655827295e3101c7694aef8e161a5a56fc4fb095e0b2e14382ca95ab101c3594ad1885e17ee1a1853c8be3404480987d70a890f662fd83d88a8b2ac42f84189831215124f0c9e105252b3e7d99005159b3f245498ff0914f2fd44534ac998be0db4206835090e73a847518897048221ca29ec4b9096a0db429e42e19e1e0b82563c373095d2b1601e841307992b0e2e58b8a8c0702943014abf8caa19142874ab993aa0c4a4e6c305139910fe21f857290c7318c4318a6290472ec44114ab5814a26fc18c8290946326345fa81b094570efc4a888d71982029414849598de20b0a3d1cc5f14621e8a3d7cc5f14561eba400c80d12b109ae02880c104d51f963c682290e2a062a17dc7e51002286a01ac2fb044d00be01a802e955b029422a4aa7877e15e2384cafd15c10c26184851d13991be638486f8954b2ba45714aa3980a300463746b792aa169468a857e85170a2c2f786b6920730644814aa18cae191431e457d8afa1ada54ec50907912a6e22a8c5a95331dc429f44c9981618ca0a0c09b0282132405e45fd888a14243af42bd857a08d438685fc864b11141924a9784621a2240bce8f102d2a5627d8472902f0b7c40b46f5930a1bd240dc583103529fe3eb823314f74044267901293932e5c5c7498b9476272240bc407102e07a247bd01120261f5c47b845e82cb05cc0b248a7931a12223b5c98b0ed5227e4c2899f0d2121de336866507d9218e464838b133e218a439c89f114e08d2403c16910e51ece39d8b5707e6266440382348a9305a42a44195888a0b6a0c6c18d032a221a3d0cc6308761e8236bc03114f51b0614586b68ba340442659012886f29fc1144311945608d2146c6bd051a0fa47f342fb863a1572177c6c107b10b3e2ee885080b7016402d41e9859e07a4177428d886e07a4167887705f61ecc14683110ba2409a35bc4370d6d1aae21b86d687c710dc1f142f7886e07a4167887705ed0a2e0f482cf05151a7e0f482cf0d3d0b7e0f482de887f07a416786aa84cf07a41334407859e101a17ac2cf05e9002e167800b1d8a3b6a1c6c43f07190f6621f83d8952710dc7ef4a91859e3b0a547c2cf1d812a3621b8fe0951720444454a8590722e5c1ef4a8384aa2e3a1fdc3fb0c4529fe4068b4e94fb317c58587150d1d29ee0228672920308c430247a792021e9a3f4cb0b0fd10bae284878885af0b3c21b81e905ae1adc19082ea903710fc361881a94f3032413a4a7789f229a443f43f994460fe20bfc17f11ad29d663182db04720c72003c00718d929ce0b78b2e94e3172c0eb4a6d86863182471c5cb1732238a534cbf5011a3182531cc6314821c020cec71b035a067252fcb0515b52786408888292cb2c1445d491598c62fdc4b248d999b20f1a46acc5b160a2232054c0a900d22452467c52f05c521b60d689e08fff2634510416582ca15222b5c21704650c867d489271f550b3e75b82311d71073e76e8ee910d906fe01e83ca837b00f4209848e834b00f4246416382c608c40e781bd18c61ffc0df81a5073215020f3c0d320f506fe16781bf1766079a167c7ff039e06f4631816304620c845d981e7101e073c0de8231059d0c861cc8540859f061c1908a5f02de236416788cf0ad62352472c51511c91ffe5d98b83107231723b5cb5f166915b60d7876a837b29a45318163039e05f40c3832114be05bc0de82cf0ffe15b453686330c96267462c4a6f89b22992536c541034a0b32535c6b50ae529a645b8c5c94c7298c45b8c5c94cf) (ReplayFast.packedGroup 6 0x67c62c803f18ba170c2a083950de1150662e88b717ea1504302877b1266255c1eb419f98b200fc5fa85c30002067a344cc5d0d2629040008689072a3172344c6f115b1150662e88b70c0a157445c811700fe1db4158874f014e150426a8a870965157662e88b70c0a234c18380b8833f317445b8a730b6a2cbc47d890f03aa1fb45be83070de21a2203fcc5d0af2067c1df89510b4a316c04e85a900fe0a521f8c80b0f710ab631586170c3e18b462e867b0d0e1a4c675855d002e005419a85c3148200041aa88f918b20c0c4e38591007e2b643cd87950de21e645bd838b18b602941f88429056a1c143dc839505590fc623582330e0a23440b680b507e2074a49ec30308d625040b684588abb185c5fa869314820004315862d18ba2ba449e898d1316157462f896516222b6462c8c5b09da031c18184f517da21d461a846b072a09c24c5ca41131529561ae8a54989b02e4183860498970c1c4c34c498cca22522aec5550ab9311e5d98b8a8ebb024403784b488ff31843ae847e8b673b440e78eeb0b653116408880f051d310e00f801901360d0c25a4b6f977e2dba620cc5f15fa26943474c3f815601fc23f4c3d8986026c09b80bc9423016438d82b886ef0ddc5084c3b98c62904314450d814e02942864247848e2d9a61cc20700722ab2003c0072021273e62d809f139d30de62d8e0b027e0b7a200cc5f080233741a8474598c2290c3a2473f883a182a285c50b18b119d64cf873e810b021433a45f582ee17d2450cc631186228261ac66d014a13ea619c8c30c6d30c611888b704e113f66318a4d09f9035e21780d693a7318c60c89d2985f25cc25f8594985b0d0c2ca4405880a2e3a615c4b5078a1a3a1f9cbd107e530a662c808d0606261a34fcdf918b2316c705813f0d3d29e60b68a7903bd1936575864c984f24a41144c238a620ae2610cae90d3104be2be86b88127316c1938233012604ba5b8ca3716e130761418272940f0a1c50383fe95ef2bdc1eb4673818219ca604cc5918122a6a60bc38b0c5130162068c04856f2e6415b48f9948223e236cc3e30db130562358be4981f12843be4c0d8b7610442c84c0b97661cc25f4c527088a2fa2184c67b061130261e2852d02110ace206841305650c8e1918234883711ac20d89be8fe3068438582008a87262411342b78fe22d842a142b3856e0aca602c36d081123ae32f853905c51dae18388ea875b1cec599876b07590d2663188b70691300e63188b718032fec314494188d625041194bff88d605444df4bfd97322cb25fcc14b02a208ca4cdc79516020832475c99b11d51a8e6318a3b0d4525764ae8c6285ff31b44df82ff04e50a9e153885097e72c140844be98f3e142427f42bb96021e5408442b785760adc1194be7894216e25f2c17705350e0662d805706522f8a168c13d049108ee11d807a820b021c08242c985920b441c04941810e250248ec0f308d51f4e0a987d2919f08bc332834c8cbb1974467468b8d1606a448e4911860e03f2170ced112220b822c2c5c30b090c262df830893bf19944ef49bd98b604dc4de40f181d603c412e406d98b20a04113807b00da224c193858697c7316c2988a9297c3013c5edc4130ea92f6629384fe95072e5c5414a5f8f2a297a5e7cc5b018a316c19480a50a561e5a174cefb05d12f360b68232971b172c5c64b5796ae34245a9437b80b20dea5e5c25517050b968028f9f05c92f2639d8b2e978f318c4618c1b0c750bde7f386b8851b0bdc14645ad8b5a3e5248dc20312352f16181890a97872b4c2bc4bc1874a17f2003d01309a6001a591cc5f1f5617bc591463f918618fa3dfc7bf12392b3e7ce8ace85cb3ecc56642dd85ca0b72552c79515492ede04d8130976b199418e86409233246456c46098ed218225d6c22f120d2ea638d81ac967b00fc59e44cb899e132a436cc5f18b62554582886c929b03144a64a1392aa284a5d3c96d1f6d2e9601c869693172ba44c54533848e14ca323c30d0c8d00d6250803485ab254441b871305a91ee63b687b88dfb1bf4583c7d1044d25ee583897a8d6b192435a4b9f8e7e08a20f2c1e5046923e65fa88f8900f069c4034b938c9610cc1c7410f8cca043a5c4c4f917ea247a579c665048a2bca37ac76d171208a2227cafd128e113c37a822897131c644a882d4970b02e41194b818de22dfe4c287ca85d70e941754b7b818e1e544d98c5a96df203c5b74a758cc229d418f418d831a08d23e3ce210f8e387a59dcc5b031a2cea5bcc2670d592dde7e68a90872710ec1c94b758c96023413946b58c8a20aa265c4d509961ad24c5c98b127a268c39f4b7386da12c2085c433021612d2586c395161916ae3cc86f10eda16aa5b8cafd11752dbe61289a5169d2a763978a9c969b01340394269860609a44854b0d8e5e1bc2546d00b203925e6750821d1d4522ce3cc8b6c8d3f3b2434f83fd14d51f86580879515b90d0610a8340856b26fc2128b0c85670ad415988508d9f318428a87e0801b004c00a800c8d9b05744bc42fb91660bea179c6cd05e509f613e82f2871b09f436742e5871a0b92355ca8d0d552afe5468ff695232a347fa42d385a62a4213fc27f15210ba678a82e8951f3ab454740e998c2090407481b094cf299c62f49db9602276a255c30709552a9e4218aa695432d3462e48a7914e))) (q (ReplayFast.packedGroup 6 0x316c62c80a118be01a4315861f0782138c03e8227047e0242271c07f00d231743ca8c5b18b202c43e88226867b1a0c0478753067a219c1e0856d026e0eac24386f30ce625ac088810d06fa0e42238c96b07210f0662e879518b6316406380690c5618b419e8867044e04dc058409b80fe317404d80a1161a317a126cc5d0f2a316c62c87990f3622dc12686890b56204446888d7017603243778b3e8233290462e807f0f2a316c62c8799018e0b241e080a118be01ec1af88b700d218ac30f862d0f8a11dc238846910ce04dc05882270066046412680fd0eda26e204dcc5d00fe1e5462d8c5905920f04034862b0c5a31843e2809b00d218b462e807f18b21e5462d83c118c21f142b682c90c56187c40180c7116e00cc08c86ef09960c1c41c86348137026c113890f047e1a7444e84ec8997316405c86ce8233316c4018c59077e235c0bc832702320114524823280ff0b2462e88b700d2187c31686930cde316c62c88530cde316c499851718b2317445b86050cde316c034861f0c5a2ba401f84e317f629043378c5b0f0601ec1af8c5d116e18141838c59007e16a4047868311a60f04034862b0c3e18b433d86870aba22e4265869b01d61f0c14080b1107201fa499c78318c1214e56c8a4114ae2964630876d0f8a15e446b817f1022089c11b86888cdf028462f869318ba22dc4ec866f06c21b7a164c3c10142317c03d8c5d00d218ac30f862d0d2619ec34386eb18c229044998ad90a2e2ba44298c5d116e1814183835f18b200fc2e18c6117f629042d4808f0d06138c62e88b70c0a316401f855d1172132c34d80eb05920b2a429cc5b0dbd138e2b685b1107602fc2ed8853064e138a499cc5d0dd631840508b0d18bd1bae03d80a10dd6316c62f835f18ba0e543c188bd8f361e64354478398b200fc03d835d0b8601a431687c50ada317445b86050aba0c1c625808902611bae62e88b710721a92371c6df1082210c1b046cf864e1baa354c22906c21aa2269c0eb0d350f0662e88b7055902860508c5d116e0ab2098c32700d202c4119828113b903d618986f2814324cc30f862b00f631643678783117a2fec3168895014a03ac08980a1018e25941ce8ae914820d7c37983c107b614c4034862b0c5a19ec3438a9b02621d7418c813d0162036c19e808f01ea1a0c26986e292cb1b3c5208bfb0c3e01ec1af8c590f0618ac45e80a5022601a41fb89ef09aa023c058853301b5028662e88b7107214c42bc8aa1014124ce62e88b710721a9245ecc5d116e316c41c86a48997134c26547838d9e3174349862b0c3e01ec234811308e2290462c88b700d2029462d80a30f2a1e0c2b68c210b8600fc089809d091a3132367cc5900d218ac30f862d18c222f429887c518861b3a45ecc5d116e316c41c86a48d9f02c406d45438e421b3a06dc0db0a851cd60bb87f08b2b171461c444f81e603ac409407b889e317c03d873518c2165462c473580f6145c2278c5f0c56185c62c8595090a130c0588c5900f6145c2278c5f18ba22dc034862b0c2e11f404180db044e262462d88390d4916561ce89c680f7113c62f862b0c2e187c316807b1482293452b8c610e6a316c2988c43016231642ca87c501b622f239ac07b14ae317445b8a59033d01ee03d869315b1028642983bf15360a5402680ab046501ee62e8c590f2a316c2278c5f0e6a2624034807b044e02c411f86f1116e121c050862b0c3e1a4c4c2869115c213b41438a8913a90286034862b0c2e3184487859480f731743ca8c5b18b2031c315862d014201ea39ac44f073a317a243cbf717d9026e04d80a10e69113e349893318ba121c6308a410dbe316c62c88b70c56187c316803f131608fc058809b13f2145c22783bf12a2344414a896500fd27e63498c61148231745868ad89317316462e8c6114821b7c62d87d106691d7662d8137176d113e62e844f18b2290436f8c5b026e0244084830f078a1d7407d409198b204dc52080c70de2219c4c280910499121e499869318b218ac30b862d18ba14544c580890986121a4c5c0b1066a020c23e8a410dbe1f1462d493398b2262c49988e6931731743498c61148231644e38b0d15b1259662e879518b62904315861f047e02c437880ab130a0932499ca8518b9243e31687c509861cd245ec0690c5a31643e2856d18ba22dc30f867b0d0e130c26080b10502089c11b80330dae0d0c45e87990c0a157418385bd168522f662c8c5d116e1db445e88d70dde18d418386eb017216f441548bd90221a22429cc5d154215e41df88d7014a02dc14a47c58142003239ac0b1044d0ab65fb82ac855f1f1415482af18d91a2645b82290fda1ee2156ca4d1179067e0cf8c5c80d301a463082ad011a3162156c06918c218ac30b82ad06b63182156c47d0a2a31620cfc76d0d4903860638c590606224c43a823280d3000431586170c3e18b462e869314820ab41af80df01c20d6c1ab8bf5033e01a4244868911921bc456c4689811e290462e8c5906061a2441c8c590d4a316c1938587018e2b62382c0c710a63162034c5c315da2ba43798c5907820c0c2a080870d1208cc246806918be03fc0638a41058a2fcc56b8c5b078a1cd2344c16d053e09d22a0cc590606224c138890900ca27e20cfc2ad06be0d6c07080df000218ac30f862d0d122bb45748aeb15ca) (q (ReplayFast.packedGroup 6 0x278c4d54825904a311a1a2c71b177e0d121d7cbbb075d2646582820c832b318c2a586930329080619480570401262e4ec83608d1b149c29e45298d1a14a21d7cb0f075d26261b08c628a5314a417146cd850e1b324c1c01f003225cc5208a6d022525ee62c8281136519fe33f835f079105f601b80b882e305f40b8813f0f8e316a4bac2290e261e122b4c1550ad10b4e1698ea104fe0a1473e8cbd1d4516c623385b087e305541f8496b87362fa24b2ca37170122ce51e88b292b709543f2442188423162499c9df18c524b653a8c6288f711ec630490f983230d203dc07b18b5240e6028c5e91a7308c62f48cf873a3032448c8cf18c516161ce858490c3170c5c6464797c2317a28cc5190c8d214e4ad897a87270e4c631482996d6317240dca3b12051ffe3ff8c609017318c31d8d370c51121e2438c5c90072fac63143c188820f020d2c83303491f6e0448c3c8f9f0f1450347b1925a31721dac3b50f611f2652387c88f8b08b45b343b7876e2622366c1570d991e46045847e8f07259c631473f803a006444b46f78046007c44b46ef8cd212c2375c03f0e051b3e630835d097e25ba301c60318b51afe5d889c88d3b2ec4541468998c212fc4b780eb096d19be1d2866e8d030d0c52d4673936a3172337c39b18ba317c5dc8839170518fe51b8b6c8c6b102402f83fe8c4b08c427c8bd70c4915062a08c608c5b0d7c424462b9866318a2cfc59f18c1187e60b8c628c2f317c1a88c8b08110eb65cc83ac8b630d7c2328b47165916ae1ab83548b3f192c1178c61011a11f4240889301e625022b4c80b07e22c945aa4565a11242fc40d450798b61c4c3c885068abb010c1e5454186b611f229dc16f1339082662f83b30bc20822127c681049d14ce62f8bb114f913b62e1848e89c728dc55244d3845e26fc13a4077815601dc14d44cb8f2a2c1408444878afe34542bc447b8116130c2404471846222dc2564429818e20a2210c79f10c2089a20bc3c50a4e2b5a201cbf518750f0604185328707318c241847b12e613e41c1828f0cda2faa1c1cc63183618fa1becc610a2a00ec4f5436f811609c21b5c4f90c9618ea1b3c01700220c7433284ae867b0f142958ada86672e5c28942c990763172081c51502050ad64c187ca849b2efc5144247850e269425941fd98be03c4206859083e311ac1198459016623420f5cbbf169d06964648332829f0d5c1b541318d7e15a208cd01b07c104560528786816322dc1b7409f853e2f9204dc51715b101ee19489bc80f31b5c119406d8fb60d0a034c56d00c500be14f82a1056a10842148232801b026c0348c59001a01ec30b862d0162021c474400d801a31643e88334801b00343e8856c801b316404d80690502027c349800d18b200fc2e1806d0c5a01ec30b830314f201e411985db0a2e233404d8c2918c22904315802f18be0d9c26e810e813f1f44113406d80f63164181809b00d218ac30b862d00320074058806d050206bc1d586d6813700342e1807b0c2e18b462e869318b61e5404d859f013e007401e8c59022a316401e801d0036006462e87950b86145c1e5848d0a82317c0468b0518c2042208ac11514822b6208acc61091e14540468540813f316c04d859f0b421a4c00685c300f6185c316809f18ba1e5462c803f022a176c28a8c6114822b6208acc59007e0c0c53c8940813f316c04d859f0b4200342e1807b0c2e18b428b809f0bb60f2c62c85410606021c53c8232813f00fc62c409b98ba1a4c3ca800d0b8601ec30b862d01362f7c34c86df0a2e317c1ce809f022211ac6188565046605b422c8c588223170c00c801b0349038628b8c61068611fc24285650f9d027e206836d013e2c1424b409f82122b6c63085171121026e62e88390d4901fe20b89be80d701ac200400d80f601a431586170c5a3174349809b18b20c0c070807b0d26317404d8c5900d218ac30b862d011a01fc3ca8c5b001a01ec62e8c59011a0c0c063879518b618b430b88930a7500361e884ed021e02341e8879518b623a41b38c5f01b6027c006407f8c5a185c03d869318ba026c62c807f02de0c0c046889316ea18ac33d86870bee2b5c56c8997078a1bdc4c8847d0156048c098823306be316c01c86df01f6053c62f802d022a019c24d8c6d0b9e1cfc20185b116c6044434b40e198c212545fa8ae90bee26340478a210d322b840d8879904e223a458e81f118b60b340b78b2f0eb207ac0fe838302322acc05584cf01c10466574836718be091c06d411197462cc204dca5714b22f7c04d819f18b5043625f836d1025026e04d835f1482318403d862b0c2e18b462c8303011a2dd46178893187e04c204dca4d148231845ea807b00d218ac30b861f0c5a026c62d8c590606023403f87d111d2224c50b856d044e0a042e28ba30066132c29d84d3185d02863e880da81372f7c52c8a57033d02465d2823280ff0c0c4ba407b8b8601ea03ec18106520a6a03dc07b0dd6318203dc07f01362aec560851718ba1e5462d8c59018e0b240508c5f00f60d7c45b80690c5618b45fd8119007e0cf462e807f18b2026c574803f15762b0428b879518b6031c16480a118be01ec1af88b70c56187c316807d035e0eac2ed86f30ce6024409b832702220434243824d06fa2ac4238409198b200fc418407d8136145c62e807f0f2a) (ReplayFast.packedGroup 6 0x2d3a056c3df18c229045fa8bec80a714c433282a10e8e1d7422c8053015a0c721efc36707820f7c2ab80da87bf00345c941a5834a31621ecc0a50bf6318457489810d9a0fdc258876111dd06e61b680f3096104c609883d8820706dc3978c610866023408141b78c96261463041a58f2a316c60c87d1034a029433688c50b861bc4214800118c215b43978c5f0d361bac5d98730834b23143ca8c5b0e8608fc60c8c1b014a19b400681a502de06e40db87ed060608bc3e8882f0d36317c5df87eb0b860cd4184803f178a074c0d7856d09420d545da864507be148c29a8567070e15aa1efc4af10de0a1c5a98b2107bd1fae18184490ada242a3a1cbdd17a21d0c3f58b4117322cca022cc5b04660c9c022812c8d370edc34d4c0598c210bc3674bef948211325f5c5dd05fd2e161af898d05d52c8e3ca8990935731842198c2c929b0d742e18b848fcb3fa463086bb0fc906460c8868e915f2c8c45783d492470a8426189aa91e3295c33a47bf92460c964b98c628027203c0f5400f802e003c0098c6309420c923c7c64b0bc917ae51b87088bcb0d34006854b0c811726284894c8a3b0cac2f5430d8a3a0c342e445398a72179417145418a82318234dc5310d3514fe11883bf11e214fa281cc5b0f1e1da43df430582b6051c0ac8c5d10721bc44a1424f8ca20c14281824e8b730e9434985b88a93155c2a44be9860612b241acc5d106a23242d248ff886623fa503c01d06da281a5f2c32d05c52f860b689e28a8314542a04419883201fa5eac081095927b609c88a78072041a104cc61114e2fd410449c5826e2712104c9ed091103b662f8209076614b402b80ed07b9176e01f85c30a120e942ed4bc798ba0e2c0cf43b198be0dcc1d84b8b8502041a1d8c3b107fd2b0e5c58c5c94ab007452a4a519d1e18045c04a1b8b662c2a2eac66f0bf9143e51b8a5118c2192c1a6c50f19d60d322e6c5cd0baa31b2438cb0510e109d645f8a1a817705b405d8274929713e43258bc6902f0064010894a8f230d0c3c882328d67205c359465d850e10022fdc6650bf517ae2f5865c80eb027403a82948bf710cc2fd4a7d94fa20e45618b0f03792eee336862110052ede1ce864696af20e42a8cbb3171d0c7e00b801118c6154418f402980522d5a519c3670e49258e41c898e8e4f268c51946d398be26945df89628883318422087268da31b4436983211f6d24c63308930911b223462d4ba580ae17841ff4ba398be1c6c5df8ac70ed92e3662f871b177e067c563cc5f160a267c347469b844e0c7456343678a6202941b9836686ab0da41aa80f30d351ab617386ac95872ecc41c8ac2971720e435244b98416223a075c0eb01e612e242fc85f18bd2e0674b8b168c13316c3c68609045112ce07584b296db23c4479888293d302341398b7513d12dae337875e91cb0eac47249b598c20fdc57689b496cf2fdc47e49e18f0e278246fc08f11bd2d8e341886513d90c9663186930e4a0c924c9cc61146e0fda4bfc99312fe28ca5afcbb9170523667748efc896b2e5c46c407580ea02ac25a4b57804e0ffa5aac9fd18c10d4662f835117662c3a53bcbf514ed26b621989ac968f12842c24b4389422e4a340c42f0d0111fe63084330c9611fa21fcec907fa10fa59ac35b0f112cc628a8c610a2e290456e4b25918618ea58ec4f914d211f21e1c3c318de2fbc5f64983813a260a4f8cbb313e12c5639d8b568a5f14bc6364b0f873a2e0a47fc66111fd2bfe0e4888a91fb19b4332863a91f7147c52d48d9807e172c46c40bb817603240ed484f909e318a3d3ca7311f62cd42e587168cfb172c2e18b8a89b313642e18111162a08ca0c8c1910cf91d9e11a87a70ece23f2568cbb30e61054e0a980fa91b32364560474b836605ec3a5465f8bba197a262c5cb1732131232fc65f05c50f3e20683ce9583172c01f83c88a833184046864b0a8113f663188cb09f9200642088009017202c6314347853e0d1a55dc0b503bd2a962938ad0934319b44d04aa184b20a624e8cc61068611fa462c83917662e0a436cc5f0e3621b240cc14d011203ea2c0c54b103115ee462857b0b0220aa0c6c9d103192a6e05380a51513316c4aa87950f7d29f62e1839d0379065e0d685f9032e08d253cc54303ad29d61af8a6d8e762cba524c39d1492317a523ca4718b929261d286de948f20e43524a3d8b86080c34b43cf86ba0f3a514ca410dfd05f662e823110721a9201bc03702fa045c0eb4a1d818a031c56b4a0788660d0c25d494392a2250a4fcc13316211ed60d783ab0f6927be62d8795160a06b24f6c35f05d520b662e88ab1059278e11784588edf316c3b78b0112a61e54311482d98ba20b42cd44b3897e12ca4efc1a1178920662e1839d103127265dc89c893bb10cc314480b97ee202a1a5c3bb069527662ab833880db01b424049b98b8600fc2ed49b58d06023c07e47fb8b962e3a126ca4d15fa1fec1268ae2907b01c43c3424d8ff6093441e89470d42145c4d28afd17622e3c2e287190829251e5d88b828abb3184217847a851f2bfc14744158d1e28740c584150ab9213e60c87831a2e18da3fdc79b18b91f961f490188c7f10bc3fd424d98ba29343cd884f18b218fc421824d18b6318428b808d128e031433585fe849b26940ab814702aa1f944f6824c935702745af49978a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x69662e87950d6d0616046887c83070efc4a8829482870f64314404598b60304022410b9762310206bc3c5160a2bf425484fa812f025c41e40d5878a13ac56b40b39f3a25fa04fc0590839014e0ac83f080a312c467284b6804f08a412a89b0804b2ebc60f86388027317c3978c61004a004c21d800d02ae057462e836107162e4c2ab888f18b61404013866f000223c462f8bd90f3e3162013c231116e19bc01383c50a4e217a012cc5f0e5e3184009800d0cca056c5d68557111e2e3462d401398ba05740ab836107b2317c56b83c50026056c36f82c515b2145c354835f0cea1cbc6308c5b0866043c25e84c1001a0ca433281a5014a2e4c1178441013e128421a834300a2098c1e3814309d1004e62f815702b6057400986a9036e056c0ae81570d520094219898518c100962a5800d071d004e02980130049014e62f815702b605743544025839a317c006889f17263182009cc5f177e004c62d871b158d004e0098c5d18be1d241ec86270aae1a841ec8c5f00021cbc16280d718c1004e62f85570002055c0ae843506c223c4397878b002613942208227004a164c1e4401382ba055c0068557000210d41b08c5f133e004c310862f0e5e318444788f10f160294318861900a6145c3f28c5c80a7121425f84bd0982317402982e3078a2b7c1c2818501aa042c40880b3016a146c0f583bf065a0c645ee84e90c0a1dd42bc83070592076a085c01b08d6234206ac3c5014a0d0c0c1826304f623442dd85bf065a035408547e582ba055c1b0805315b110d662e8c5f0e5e155c19a83a502ba055c1b0878b00a62b6428b84408027306c00940d78a02035a0f5c99f03d5040e08187e4886310d421841d9816a02cc0ec49d78ca619142f2488d8d262b5a2ecc5d913ad06b662d871b035a223239cc1a10b861ce258bc5c30b710c4618885ef18bd29461738a511cf90dbe150836e940f3a3c5034b1396ee273c1908fb28a5b316c296890c92e31e544b84ae78a220e1a042c0a3086a02121e6c85107990af64aa882105792b8e2fb82c516a92a3e01d823288c731642828462934f08c41df857885cf0b9c58b8a8f134e1ab2500c3d9140128961a1848094270efc4aa8a9293f329ac44b8ad48fb31f6458b48b18a4e00741b6868088cf2bec5738ae287eb1f6456a43c798b60ca4458402996722d0444540278cca2e4c2ab864b09fe27e400082871346267c1fa8a2518be12fc0138029004a10042c483c70826119c235827093f31a441af89850882128401285c30791223e33780010a02035a3d8c6f115b2145c4fc8c590b862f1401f81d702da16a404381168087010c463441d80ae220a20dc837142501fe03f841d08d501fe03f841a8d631ac40e742a986320aa404c82948a6b317441b86b6841714d45f2404392a21bc4460893b0eda1c643d88785111e010c42585c304161a5a583c69307bd293e57e8a4f15ad2b061e2886e957f0f142958ad6956b17643f84a9198ba0f64514c8c30af1286e41c857885c70b8c2b1486d98b61e5443648bd876e22f2133c267162e2a3c4d38b78940f153c74b8a8f14a239f45bc427d85ea09f2471cb830b6a238c5c749cf9f9e2a424b6cfcf157d1aae7e786aa8da325b4368498392da3ee22ccc5990da125fe2cc8fb885a70b4c76a497585a63b5a005c2d3001509fe13f8ed48d6309fc76b41e983d21ac2357c1e91da50b9e17386ae8d8b0b9c362426784ce1aba4a1c97f04511e463c88c608e530054394450f8a1e318a37ac8c1117e1bd23c7c94318b90fe61fc8c5c8f1b1e344ba43f182ba0fc22e4c78f18b90e6e1cd85c88a93069c2a4496792ce318a40bc01f102d0f7e21783de93032e5c56044038806318a4beca4d1305229e5fa8b1c828b142459841279452318a08ac66d0229049609a8145024e049455a43fb87f6316a1a6c34d18c506b60d6818c90db21b462d42b594960ad2363c693178109f63638a1b04f921a641c8b5e905b3b741fe86c88a9f099c362438d9e0a0e344c0800b10d2229c3638ed51d92153c173882d12f9153e70582670a9e25f24c0c27f05ce1b1246ccedd07fa2362477c1370112041a45ec367160d229e76e800b07fa1b22434c00b1dae1b1a3f6c327020d1fae10281d68ec320cc3b0478f90661692394c5530e511d864aa83448cab1954589475d97fe21a23a1c16f16591c7637887ca8a9b11242a646bb974a317a2fdc08d0c9615ae11c88e88ad3316c02b89ce8a7705b41198327114d0f66029879518b50b8e029879518b50346068845880a7014c2148c60834b177c171405391f2014a081c6bb0e3902c65df86f480a7014c62f80b118c206943cd8a4117ea2fb4397838a81630f642198665045e1e3c0298c5f177e06943cc8c59020631643cc80b10c96227452b8bdf0a760fc2081c5690de2040c45e456982ba23242b48bec816306941ca889d01610f7e2828b6a87b3014c3a48c5e80a71e5429880a50cca0694063805318b2243452683d900a61e6c5268b4916fd0f6663080ad0cca08bc325846b0fb602c40f840ad8046281a029c8c5073a031c0d2879b18b214c448680a50cca02b411888b717ae2f7c1c583df0a62243405286650866186c630805303e2008c1b681b907b212c43978985099e131c2668309119e240c50f8bea87bf12bc27d8a03050e11ac14988111766) (q (ReplayFast.packedGroup 6 0x15da304d0050bd22b32033c06703a513265f884c8831301640c445e79456316a152cec90fae29ec15289f88bab04cc35345bb8ec202c22b8c62f1fe113a683484e88ad32ee41c4cb9907110b5e7d48c5f0c4e0b5a0cecc5f033a316a2b2c46101a515263628a5087cf00fc1f341cf92ea073a202cb990809130e845906720ee034c2b2408998c20224261848283d3316c705813f03d1151e6318a4d109d14ce5cc88248a5b317c2a385588a53424c2b842ab85560a9a27fd08b0b050d661ac8232874314241d084fe8a33316c062852c8a1f091c16e415fa00a057c56644dba0ce136a275cfa918be1b542d6859885f30be437344e985f241f2069c0d30dcd136e069907c8847402c80f4419a0121b72203d009203d0bd617a86c885df43043614247a1820bba0f6cad703da2b62036c06d18c1044e0898246879f1c9c11442918cce0a420c2c18518c101fe20c807e85cf008c45842bb88921ca2158ca4d0a1d0ab633d8518845b1b0462e406380c6318a105c66704150216116808483d30ab40f4424f8b82093a11cc2390a9109ee13d85be855b0b9c35740259612255c012407780ee23120bac3e30db501de0ba82ad00ee1a4c2dd42ad855a316c36042ad85620ab403b8c63147622dc38042b18d8e05d2156c17507be3182085c10b18bd05d64b1817484072e7412542018f2a254c3ba4175918a01dc1568c63056205d4274867b0d0e068415d85e1030208041e7839510721b041018c6112ca101a1c8c79b11da1c7215dc07718b60e440d242b182ea108c02b8077055a318c19482bb0d0e19ec1e78c6109b621041c88b6512ca22d415880a71811136e03b82ad18c605d421182bb0d0e19ec1e78c61072a25945d9857300ee121c4a4895710f6286457b8108880f01dc51b832900ae170c1ce85e10586121c0fe870b064e02644de85e714390f3e194805704d600fc1ce85e10a2a239c1e784ed0c420d6c208840f02f6101c3f882050112136c15742bb884601dc1568c6302ea13ac1e08c61057601dc21182ad18c605d427583c118c202fc2b483c5072a2594084442398b61b021c8c7951602210442188ed15ad05d603b82ad18c6317c2948c610baa12dc299839502ea30944558c5f134a2bf44a8880f118e2efc5ac894303222d843b3417584d6317c28a803f134a2bf40c08663065218841228b5102ea1b4c1c888ed0452108c3c588808a6701dc62f8c5b0dbe0e5429988ec8bab01dc62f8b6f0a52318403b82ad18c617541358af30c4117561ca807718be316c36f853311d914a603b8c5f0e5e0e544ac441d98b62c1430443c9928a317a195c04b15690a4619585288017002c41640778d8201dc62c8381128a317a03bc65b18b20e0462d8077116e2d9c1488077116e2fdc32d81a118b2316c31c803f0a2a1cd413487390d9e1f92148cc6111f2049c5208af3001a0f6420e826b0baa0c7456c8517021200fc2e18c5b014a0ca41e284af07921e5c0bb8290879302fc140833501be0f2220ec077116e31840938c5f0e8a10723f2ca3d0f211cd613588f9024e1cd4093800d07b20f7c2fb47d99bf230da03bc07718151eae29182d08e6b2bcc31045198b821462203c5e10342101c0bd820080ef1b0403b46218782145419a8b35044d01de62c807718b6318c579865b034209ac18e87ab18c60c74675873480ef318c03b8c610866316432d81a10b86188203bcc5b10521e6c32d88010de204cc4c2872f00ee1a423d5c269072d1cd61348890854f0a9c189465b8cb631641c086c19072069235bc3c50a4e042233ac4450866132c6304291853e0a42310cc610c960c0c310465b98be20e45af45bf9f52317c5d385be8ca702742618112848f317c1238c2a8c9b03045608a1c8c731efc4ee463194e22ab2317cf9f1f6622ba313c5ad0d811886630803f14f10a9677982a51de10c46011802113fd057e0af8161062117a600c801b13fd16fe5bb85ad071d16ee63188b71015164e40c8c588ae724e45ca864c8a371eac62f45018dee2ca2275c26b168d13a62a58584897f2ec454144b78f32293a242c1a1162d1106282879f07662f6221ace970fb1107641186bf00260952203c3c101b50fc645b8c62855b22dc15643e18e6a08ca1eac3d512d909ee5d3827a871f3e741c743c794721f2a1cccaf1080d068e0d181a1128d0e3e4c18b12825b0e8c3924077850e28b2031c22f0731018603b8936809320e44e4402b807a00ac5dc804900562ee441f85b51705012603185970b962e1c41c8c5c805731740968061071e018c033804900560f84031883f00320074030870b1772019c11080490056316c1e38719110e0efc052812a87c3031c41f8c5b0af20efc052812a878f0e2c3a48001034e0a0462c412d80c20e3c031802b018e20fc00c801d0e162ee409682210092316c6318c59014a284c54986650af20b044d3863d102223cc226829309ca097c2d4438f8b96170c5dc8b8710723172096c12d00c6164c2e58512825b20fc2d78b8280c307740e98cb7107e2ee45c1402b805601840ee81d3196e20fc5dc8b8280c30124033812c805700ac030812c870b29045f642e382da2aea170cedd07fa15ca14aca0118b909ee2f78b7684c70ff417041eb87fa27ca081c10307c1076e32d865318d907361e2852b1175041662c8137020906de2f48ffd2009) (ReplayFast.packedGroup 6 0x9603a800f089608b462d80250892036c2b685c3007e0f7c381405f865a14e2012c02518ba21a462f402598ba0094631800f12e62452012cc5f001e317402f800f025a170c01283ab0b6e1bac18e405f8cea316a02ec2ef00b714a41234025801e00940d781a70639009662f8c5d00ee08b4007814318c2291409685c3007e20e40d280c5018e13940608a1d004a121c16389b907960f141df80e319ca2a6c549817f0e4a017c02d88d7030601740ec836304660b2c05541a598ba317c007814318c229140d28b0d00e1069609685c3007e26e418187c28127418c2308418804b317462f8c611656170c01f883905861c2401285130126146a0bfc6630502091462e80c7050205fc24341438866003a096c12d18bd043e1bf80d4801f003c03acc5d1189003e62e822d18b6003c05288390e520e541a48665021e14c41db8c4909f628cc1438075090e1e6c37881331251043e0078c5d045a316c39483490d8e19942b980a5176620e462f8b0d0212140c24383c515f20efc4a484af07ae0a1c11784ff11ad024e57689c70de60d7c51783c70722288c17d86731546043a007c7290a8e317440d822d18b62ecc41c800f072a0f7c4a7867d0de209a424381a5076e0a54332814318b60efc5f1804d0cca02941ce8c5d0aaa155c2ce84a10e4a0a040fe88d7030602dc049407598ba254462d8531014a31741df818311ae2f8c03a80b71209091e12382dc852b317451b8b0d0db909a662f872f18ba2c341ca8a370a262bf403882290e9e09a41d284b684d3317c4d285c3007e301c5df8789079619fc1af86790fe60cda0d2c6930735050e16d88910b6a09a2096cbb90e623172087cc5f15fa28dc5dc83cb0f461ebc19b82350ea619fa06ac7dd1ffa101a038caed0a122b62007cc5d001e20e45d98b82801f003c62d822c801f003c1ce803f09da1044207872911ce11dc234847506b614541db8c4b052a318c1e082ad0e4a2584321868707ce20ac157831906020a9a007cc5d18be1d242e18c5d18be2efc01f85150e5201c406a8c5f0e52003c5868c5c801f003c631866518c6170c23c8477069a239c472812c801f312c480800f18c60b0c08483c50cca11b4087407198b625543ca81a50e3601c429a8ac711aa0fe441d88b514861a2c45c830f1492164c3b040d58e52317445b8bfb14821acc0a182950e8a1ca45208c4b08ee11bc47380d50d42043a3a2ca4718b511b6236834c852b317445b82950d651ca6630822d1852316a1efcc5d15a10a9e2e1848d054e0d02038cc5d17460692007cc5d00ee318c62f8bbf0d26003c45a83df18b62e8c436400f98c61a4c62f851518ba003c62e807718be2efc3638728801f00fc175835b07be003c62d879f12aa06943ca88d5061e20ec2c987810e8901be26a84b100e201bc08347618172045a0c4cbb3046e06243fa474585d6088601f894c80e708840394735810e04dc433417382e62342394c82110d9190e3218c6281ff137407f440782be058420340838756145447783350106041c09c843113d51c9e51b87e08e3b19940528be3188a027a20cc7d505de14a420c460982721c72203cffd1fce31843db84070c1217c238ec03b08262d32055c0ab00a11c0619a81168dd3226444546e7941a1dca0afcfe7071e1f747f38c610f6e101c0af845e8db728dc57046d3912a0dcc06d442398b62c145d443f5829602f20dbca8d036e108a16fc2df07e914061af888087eb382462d8ad50a020fd2359cc63148230021bac37501b50aa61548850854b3f9c1524575814a317c29886b289ff31142ba8b528013304c00444c3915a418c23084c285ef3ff426d82ef05ba091c27f90890faa1aac83986bd12620bda359c5d5120611ca01ec03d04421a5a2eacc5f009a2f6a2d6c93b0baa08a2281cb0302110e66397850285cb1cec53942a58f6e101c15282e4868f008c00d822f065219940528c1483d70e640f5428f918a31720bbc177068e0a3c11888fc825f1994052892082333eac7fe8f9507fa3b744f98acf1ffa21e408c82a5025d160e267846a8a27317c57e86d2879f30943fb89170a260f3c4d18b1f13e10aae2d687dc852f0c4c0bb82ab052d106612382dc85af0b5c2f68418886f282438c84368ae33ea42b844b98972220a0dfcc63182618ca017c46b005e06fa294d0890b050fbe49d83ee8a1f401421182fd1632079c06982ef0a52143a021c15518ba055c0214435940e153c21a43eba11a0faa2c1d08d0b050bbe84582ee8a53422c29446aba0ce1ba220cc6ab08310f8e1f1841885af1aac36d428b85160b5a33fc8650cfd009e49d8026899313246314201840231721fac3f50d650aee00882ba89d70bcc275427d961609f427546dd95fa2b5a13ac80904e90fbe1f78228885b3a84751897908591b260c189e08d072e445d58b8e8cff19fc34143a9809e0ea2361c5df04651b0639c82328b77318421789d08263418c230813086ff3ff41f487b684070dfc101450392a2316c28185ba87df20241f7432b803a0caa357cb9716ad082e2ee820a80fb0294334807c8caf318c60c8bf51476200a2f9cc6117ea17ca0ccc2170331190e321865706991a9e1f48a8c8cb709c4240891d08f918be5de88528c4f302c73e45df803200843a38caf15310a462ef829086570064195414f829e089a310c3790cc2))) (q (ReplayFast.packedGroup 6 0x1fc2568123068625bc1af836b1192232c35480ef18b2141403b808d060612b41a1896f088e05a41ad822681df29bc1c280ef11f50e161488c5900ee0c0c0d0827704a20a743a883c686d70b9404a8c590a0a01dc046830300fe12b432d804f06d61ccc1eb8a5714b208cc34e85da85cf1304240426d840e0c0c2de849b062e26fc3ef41518a0a147c25e8151084a092203fc07b012a02bc1008c5b02f9013e172807b012a02bc03b82bf18b2111c1008c5b060602341278505052219bc62f852705ce01fc027846b060208c427983730d0205b4136834b0e6501fe62f85e100ee0f741d8807f09e6207a1a5c9550dda262a180c277095a05a41a18681044e037c4b742e580f602540578c590402316c18181a1170a2fd418082e50032081c605833885cb316403b80af00f60b94181808d02da11c45b4812685cb02541008c5b0602290443b834b154a0b921a5c07718b20c0c175825102fa11d40b6894086731654048430198b2176c17382e59646317a100cc590606023428280c50a562c1c05289ed0402243c2ad86888403029419480770606023423587db046605b40bb84f904d902be03b82e518b20804630808d0c960c0c34982bf17261554057420198b20b9463088c31836025419c820118b20b946308505012a170c60283008673316c1b58077060631840468505018a27b4240834302da2672180cc61011a230c60d836b08d211ec39080918606068426b80908403230c10042e594820e6a15fc09518b20eec067834b008e1cac62d87fd0f2a0b9415f8c1b11861d346308bf507090afe62c8077060608bc33285df057e08342ed8bcd04a10b9662c834b18b60ed462f82e518b2033c023809502da0ce41808c1b118631841b5808d08d90ce662c834b18b605f462c816d0696316c1da8c5f019e011c11b8303049a176c591874d18c10b961288b230e9a318215fcc610a0a167a126c077046625041eb85df09f223f41dc8632812b316403b83030f7e139c27b8445085e318c6308095076a011c3018c5f0f2a26442ed817d04a205b44a0823309f20f7a04acc590606068415f81690b86302c01f81d480f701ec117823113a501ee03d80950d26269462c8c6313a6293412688c911960e2c5cf878b05d50646397824d1691025603d809518b2251417282b50d3a064411e84fd18c20ce43a684a08673064415a869d18c22e4c27e42e586060684172816d12150b962ed86c083231cbc459869c812b01ec57e8c5900ee0c0c00c801f00420904417894109f2269404a84190c9631845c28bb103220b920eec03f136901ee62c81dd00f503b646f825080f7317c2f08c5b0a3203140768057065201ec1f041dd98be077462c80770606114462f85e118b20ed403b83030672316401f85c300ee068421e8c590a1200fc25385c307660c0c2ed840d11be2cf44748357084110f6385869718150ce6631848513b212841a680810196307411d41dd89f2316418181a1012a1064325833918c2081c01c8b8518161a5c0ee85c50e850ce627c8c590c9631845c2833909c6094219cc16f02da2cb41198b970bb5025627c85e118b20ed41d98077060606844178169012a170c20c869317cd02560658095087a0ce432b8c608833106463144518032007c01089408507318c0408451019608ec13982830699094601f85db001e0c0c2e181a103be1c2c0be882e831705543cd8ad7078a2b6428b81570ff2062c0ab81470f3609544978b5f02aa051c3cd8ad90a2e055c3fc8c5b0d3a251445087d1048d062e62d879b02ae051c12a8329152601644a28bb10316251c4ef87fb00820c0c0d081d70b5207841288aa087372fd460d839a848f091c01f89c2880b2ec420243c7840a0f1a1fac9d10647317c2f08bb6862b318418a854081d303a419143a7807e25e47518ea104461bdc216816b022e021c150809d074e0fd2079c7cd01e6229a004cbbd0011048e630864f04e6048c240418581e6061220fcc6d02d6107c3d5446d8a0a2892234cc6311860c844d687cc883329344b3440798c2192c219848087f3148429743df98c618cc314823107af19b460d85de878f126c59f43ab97721cc21d4cafd0db50e6e4618bec85bf382416f42178df61e32033c087007e19141328c6d0b8e074c0338217023608cc1ab83d2833b317c5dc819c872b287c27c8a690c790e461d4823286ff20845cc855086c704ec35a81db0bc90d2633189b6866f31844c6868486430cdc63142ab96ee273c19082aa84fb16cc13e433798362c92187ca4113750c0663188c31836290431b42fb98c23082177c5c30dd50b2e41c89511522306c3158a5914ae230c31d88c7004e2c9c5ab407780ee3162157c0c908b10ab67ca85ef071a1b520ddc5cb037600fc34b82530a850a9e630851506ba1b3c53b8638852b1c8c19a426982d21e7c08341bb860606ea123c1a10349091637583348377172c01f8716808f0eec0dd8046845b286c62e4067860600e4033883082a700e40a941d9827200e418188751062142c42441d18b8600fc0e94101810e04dc08041a5860600fc2e186eb01721c0434b40d1818603420bfcc610a0a061203bc07718b9050e0e884d2804b079c012412d878a2232055cc5d1072263c0074075865a197a02dc6870bba23aa012c2ef0faa016a007cc5d001e009463189731229) (q (ReplayFast.packedGroup 6 0x1c345e4406984662fd402380e91512317c2938c590072000c04a8c6302e62324465817f18c22ba4223830318b62e144f285c3032601ac3668373042e01a2035cbb300d6085c49582bc80d7074c50a806a832705bc536406f98c622dc2238c61060608c417585c30a1200fc1af8111079612344a08a35013a13e40b4806f046e089c43b885680df318c45b8231146a05a4223852706060e2c00086330ada089c3cf866d0fea26d41ed806e831b316404a8c6302e622dc181823101d22a2462f8c5b12aa1e54580899b0a0e188c1c585c30a1200fc000848d010e28d40a6826882ff05cc62c809518c622dc11883030a0a03a45448c5f074a06340b98c59012a318c45b8231060614140748a8918be316c1d28b010a0e0e2c3c182b509f205fa0c6c42f031a258c26c418d8ca60a8433689e882ff0dbc26c417381d2316c3ca8955045903a6074852b18b2031404a8c63060604a40648c610a0a10bc04689ed022e05cc52b8a4d14b22b4c3b6860517860efc4a888fd02a905ce04a80e90c51055606283030a0a02344f6852b085e029454a84f30066244208bcc61011a0c0c0528c6308e20d0c49b823308321a22064cc59088e04a42b68303018a318c1d28a410c5203bc46188c9119605540648c630a56316422381291482300c07781550606029406284f5022e1f243e58c5f0c66036c366866d02d212c44d489fd04ee137c51089ed0b05045e6318a410a5631642238129180618a4077815509ea232c4648303014a03141c586f10eda08dc113816904ee045c06281d8822f11ac351887709f6137c217866b144217fc2678b7318bd03262e18509007e2714064803f0b8603bc63181570d5218cc62f866d01b6123414f817281930e2c11b822706ca045c05a80c902ca2eec4684155970a31620a8c231118626da094cc5918c60e942218129148218a40a8808f011a05545c28c5882ab12244e380df0d4621dc4d441298252110c62c84470606029429580c518c63184282808d13da055463080110002293452c8ad304c21db42358301116e2d9c0c1848682ab18a42388343126e0d6424141519482000462c8303018a0e9446488cb08e20e2c378876d02a20c0c052852b018a14144f68343126e08cc3888369177625a20a8c1510a1227b20a8ca4118b20c0c29580c502a229042218c590bb60da457486f90be608342a28a8114b505461198937170a13540ee41298886005c0008c59088e029429580c518c608c40948c63148203ba094cc6111fa03bc5268a5915962b4c1a589fd0da61db41438c5f02522efc1bd40e998b202540748c6281e7316463180e989f203145fb8a6917ea31841818505085e26742ae80f30a7503963498447181d036633682db0fa2128204acc59074a1a4c2fe8a8918be025462c80ab045e19940728447088a1a4c1d2850917b2033c47c84a105b5025662c80ab06061a4c1d2822f0cca111c2228095015e2a2462f80e50eee2e144b185db0b86142401f830907962f6408880cf094219542dc8bb3059e0e2431880d9132d0396222869318c205fc48385fb01ca1102057cc590d260e942fe409598b21a4c1d280950d2631641d285fd18b202ac11781a7035e1a4c22384a1036615b400082c90d4a0e2c38988cb1192255441387950cca2d0c6308b8517122fbc22283031512141c3098c5f157a1d5c57d81cb006a122442481b10f0a0274166844f095a064c3ac8233065e1f4a04ac5fd18b501ee4aa8bb910720632027c22f06061a4c3d0864b0e9a0a0c2504047874a3164223804f18c61a4c62c80470aae05a44ef85850791011e62c850918b201ec5c2804f18c61a4c04a830303421d7c62d80ed015e0efc4a9877d052208bc3328555094228c43b887770bbe1e7c0198047046620542ed82050b86077c34b8b9b142d02be0278c6318b2080404a804f18c61a4c0748a3101da31643af8c5b0f2a0c0c0d08b0502a2013c0ca807b0e5e318c3498c59012a1d7c62d8b050f2a081c62c880d02b2055403d872f060606840578026840f081c027819500f61cbc3ca8c630d26025462c80590e1e1c5439585ad09420b6c5d8866d0f65081e303841d13de051c11b84a105b62ec433687b30326256a0a8c77d052219941cb855509421e7c019872b102a016410287650f0e0a7412d81508403317c1da85e1094212120a8c49b03bd03b62e089cc81d3013c1178c62815f05bc485407b98c2018c027c077015e31640278c61148203a427c80ef10ee01ec0b68be90bea237c1288c5a80f702bc62c804f18c2290407484f901de21dc2ef8b8501da01ec62c8095009e31845208877179e03a427c801d0bb61ffc59184cf0d1a317a076c23318161c2c18181a1067103a60278c61148201ec05782bf18b2111c04a8877170a2fd4076816f02da05a450b8bcf044e03bc07485db06d21ffc59184cf14ba317a074c79518c22fd45978b5d16c2170c520887700ee0c0c4a085df0006081c01c873b01d202440d88c5f108e2e8457283af0e5a1d8a076ca4110ee316403b830302a20a7c6608bcf01da09ba0a8c45913c608c409340ef846208bc314407f986209cc1178126809f025462c808d0a0a0b94027864f05cd013e62c807f040e007400c804f049e0a440a8826d128a024203fc04f05ca01ec04a80af00ee0afc62c820118b60c0c046824f0a0a) (ReplayFast.packedGroup 6 0x1c6308191073a3064006807501560c2462e83d9016e08bc332802d08d611cc004818301960c64322881110a20d4c5d9809e805b2b2448180591766173c364829d054626fc263841e801308bc05e400798ba0f6405b80ab045e00340038c5b04160024016806518ba0f6405b800718b602ac006800918c229041ce80a908261bcc56c40a98c3631241438531014a199427d8c5d00be0f6405b822f152a11ac1df80cb0af220445ee8bb3169d01960328c5d07b202dc00380ab001a00246308a41073a104c3798ad880cb02f41848531014a199411781b906da233c02884c7099a1382016cc61148231741ec8ae915b1002662d85310fa20294332822f0c9610cc0568b431886030448681f0800f1994055822f18ba0f6405480f30b4a0c2c5eb8bdd11961b7c00388df05f62b5c06784170c9610cc40b89e9021a145c1e888dd112611ac2d88a8f00ca27dc07d8793005a19745cf400798ba017c1ec80f30b4a1b7c7d58bdd17ae058c0048955016e02ac8128f0520e60034156830902521864325858518162ecc7478e7d038a1f1c07a8411081a21cc56c90631d920b4c46c8b0b1fce17bc7d58f95144e2ddc1fe8edd050a2e043d289f301aa0bf40f384611ffa0f8c29b86e518c22bac6fc86ad05c204642be86830faa1ae4294908907d60b74098828d0d7a3824105800681eb03d46304129873a31741ec80f30b4a2f5c055814d011a31842e18117025105361ce8c5d07b216945eb80ab061603cc117889304e60a8418980f518c211fc219851506fa11f424785c50b6104a6379862d0b21045e1178413081a02f207ac39d0de62b62079cbdf0b4903a6425833081cb0c4c3aa405f801a152c117805f11fe3182067cc5d0f2a2b6205bcc5d118602be4a8857880bf316405b839d100e02dc0578c5b076e0c7402380b7015e316c1db800d0cc6017c4038c5d148208bc2eb854b0c821f144eb8a030c92089c1ba839b0a9a0d2406785170e120ef412e40cf8736033c58d88df007e1c12067c9b90222170c01f823305520f2a057c04701560c0c4038c5d148208bc05b86630a9600343ca830f0b0a20e42c085c3007e16940d7895517ba2b5c34c80af11360b1c3d486cb0de604441af805907b60c745ab89db0662257c4098b91095a11741ca40ab81563162065cc5d110a28a446840b7808e317462c80b718be152c006822f11fe318452086df18b61f4454d8807066a0e6c54283490606170c01f80c90c9a316c19387d1136620c426e804510dd03264dc8371119a137402840b798be0f6416240af95d61a6203dc23906ca2044374406f8716318a035c79918b9013e09c88da808f3174002c963008e31642848111001e01ac631804f00f6258c0238c590a12044400785db00d6013c450846b060600fc2e18005014e0e94118893d09f21064319866d088e215c149856d05c62a94037407b8c521bfc27c8a6918c216ec034c30302da11c4399899c808f01a462d89550f2a02bc05b806918b6011c62f89550f2a108c46a818700f502de62d8c5f0e362c1433b868f03c6065a057cbb918bd02a646485c880d7011c034806b1072316c62f8b0512aa1e540ce406b80d2316c00280a7008e02bc0d480a9047e08e440880b700d618445ee861b100e2ecc20d8b4f04520a1c4d1875a80d702a42ab869300d502de054855718b202ac2fd823902d202bc11883030d2615ac4898459016e247c0478c61009e0e9462c80f5041102a60578c590192032c0678ca109ee13bc3cf869309421894118803506be0394035864b18c20dcc1d2800518b20c0c02780a70c22215c25d8a8707ee287c48486f308e202a2072c4a11769032662c8693000a029c222852704760e8205ec46b06062f844a040af80d2316c561406b888a1df2034cc5900d21b1c631406980d601a45fa80c880d71b1c62c406998b20e94630850500d21a4c21d875e80d33184217852b18c2316406283030a0a02344f6804f01e6045c314404f98b21efc02780c500d201ac5208bdf17a63184282808d0a560c0c4f6811680d7318c62c86c7009d01a6027806918b2013c00281ab15a61efc1d28a4114ae2934630876d0a0a1d7c34985790c0a0efc4a880f3025223f40aa4069815e318a027cc5b009e0d2c0278c5b12aa2b4c3df8c630d261bb42e481330ef23182027c04718b6255400281ab014e3164118806918c61a4c055806b047e07041a28c5f009e31845f7855512d501ae62c8005014e06ac0348c6301561a4c11883a500d6316400280a7035601a463187bf046e0392035c2290266000463085050bf60e4c04684070f3e124431f404f809e318a034cc5b12aa2b4c56587bf1482295c52688c918c20e2c3c68505011a1c4c020830308e217e4231859302a613bc3448232800b025463180e902e623240028acb0a0e0d82002cc59012a318c0b988b706060014238808f02fe05b4118829f08b213e45b1824318c203a462d89550f2a2e141048abd0a0e1fbc311838b036a0794348400582fe318462c809518c605cc45b88cb01d2316c3ca818d00d200142ed8ae9092a17cc4f28467099e25740fd8ab3156e15bc1664069812a318c0b988b718b205fc630818d01d22a2462f823118b625543ca83a500de2ba40348c610606316c00c8241010e0a8451a809d128205bc27c8b850be6135405e814d0c26)))) (q (q (ReplayFast.packedGroup 6 0x8540b1806506e615b42798bd480cb316401f8839001a317c032808318be01641ff83c50a62316c0da871313122b5a041c33101060efc33386590532214411881730619020e5d988390662279c2f34069891a060a032c3cb092e0512014c0e306ed00364fd8bb1150a25144308c59007e060c023800d1082210c41f8b7d032626241448c5b00d2298c0678130801b011c5d88a8510c231640c1808318b62c1426581a90dbe0494192800d18b22a140c18945176221845c78083008e316c26586df064a01941af86cf18c2297c5828b95060600fc1ce85b703ca02e41448739005206ec070824109f2252c53a87a70396058438385590a5a1b82032c6cf18c200fc4738089096a16dc57781e4801b01940d1800d03661c6c4cc841480cb251401f8bb110c21b3c630808d060602e407d8064810731645428945010a2ec4430803f0306020c5d88b8f172a25140238a8510c203cc62c8303007e060c05b87e70e5e25742648b2b0a062b6430f866d10d630a42d480a50316201404780870102069c19a81a50ada1c644a489c70cfe038c19881e30225020e6308069011a0c943678083060600fc1d185b701720bbc0204083966a020a042c30302d22382041c08d0606010414080b9010a15b2034cc61001e0c0c01f8069017e0e8c2db82ef0502020a05fc08d060600fc4dc8789064e0d6c4918107008202fc0d340f381e6011c43440fb8f7603ea0f2cc5f177221b20aacc5f176205545c141db8ada06920aac06318c10156080822f02aa1994094851d0c92177c02a8c590702132c62e405598b2079402a839f03b501563248665045e07ec3248665045e127c2908787137e096c2e9875500aa0c740bd89c10e3d07ee30b848b09460db43c3846b053a191c2e9816b0eb907962078411062e0a5a0aecaed0a121c9a0abc03f060631840f2808d0a2a17ec5c5412582ae057409241f78606068401f85c30fd5069e0d381a480d302340348c6283e3008c52a41e798be0e741c841e58022005c18a41e395622aac11a88a515522abc22d407b834e01ea09ec13d06c504660078118838f1a6c62c412f952e04ba06cc1c7000e03620efc82107dd076e11780070e95046e16f8c58822b31741a58c6281bf1efc06f40ed8cf603b202dc32d00b504360e38114820308bc00389ca81bf0d7c530896e809f0eac2a58517060604040ef8c6116e20c2401f85c3009e20c4391813d027606942b683a307961e244dc80df01c608cc0b681d1016a033408d81db021a16842bb41df860602344c3400f801e316202fc05f18c505460a88c6283b30b2c63141cb849a318a012c007004901fe03f8c62838f306c6314093800e024a02ec00700b907161538c628383001c17b41b9800e143a031c00700c506d641a8c6283672f1c63141b1800e0d320d6c8df18c506ae003831e835321c4631419f92fa318a0a2c14518c506560038194833b11c463141979862318a0c9c6e318c506460038932831b001c3be4187800e24b20c2c00707c9060e44d8c6282ff17dc63141739342318a0b1c99518c50556003891e82a72274631414d903a318a098c2ed18c504a6003877c824b158c631410d800e0b6a07aca5718c503ce1628c6281d3296463140d597a6318a067c8cb18c5032e003844c817b001c0d940b79482318a056c8c918c500160028c5c81532554254818280eb302c4ef406d888a280a003cc5d000e231202fc08d00d1010614087ec80531ce41104013830a1202006cc5b12aa06b2003c047000e004c62f80ab045e31741ec800d18b2199454d802914b229045ef876d033e3184302857918b6192c04683c1077e1dac5a18c4502de08dc3dc402980be31740038c5f016e0f640098a9b0cca31645df822f001a2b6428b802917ba230c46588c907161b7c56b876d046e1c6462d8af90f0a1b243e88b4318c22bac02083bf12923114493404198b21f4425080410cca08bc62e83d9001a1a5418385a904be09645da8af501d22382014cc5d07b2001c62f80b7017a31741ec8ad90c0a07fc0148213041e08441e1402998ba0f64003801318b21f440148c5f15b218140ff85170cca2efc117800d00ea08940548811101e235c3a3857900da217410140a980be31741ec800718b21f440148c5f15b2145c54d8665177e08bc5a983f3050e02a455f8ae2815318141838c5d007e16a4043806d03060a7c12c80ad10b2213442a824b166e28bc28040758fa218141838ad918ba01d46308ae5067624d40e380a90af102f662d88390b4902de4ab833e815b170c01f81d111c21c02036cc5d0eea1dec0d2402998ba0f64003801318b2317c56c8605060e145c0068b5b16ba00a462e83d90156001c62c8c5f045e003427c8bf514d231844498407172610cc1a185550aae01b400182810e76316c4aa842280532fb460981f700ca01d43e88c6115d22b9419d89350392071c123802901531bb43bd85c3106609143d84075860e145c04683c10b5200cc5a1406598b6255446a400798b2317441c8c5d000e25c4055800d00ca316c1e0864b0cca02942988b43015a0304486800880cb31741ec80b718b6001c60c822f001a31841ce8191061201942988c5a80cb01d40328019003600740268139121a104c0228439017e0d441a984a10b9e20443328499094a049432a893e80cb316c0528c5b18ba) (q (ReplayFast.packedGroup 6 0x89c140803101fe0112032c06318c2317c3978c59060602d40318c61012a317462f80bb02b208f40a388c10f322c4404d8085066a170c01f89b9017e254c30e87690ef6023c3d880b900c902fe05d823d18b2018c63080b518ba05640428335028e0c0c62d85b50f6102ee62e8c59004e025205acc5900c631845218a3f012a3174013806318c2290c51f840518bd009e1818c5f1762095447180b50606317c5d8807104aa238c39c816f154e009a05ac16f0f36009a04ac09500c63182057c71b12aa0cc204acc5d18be16d404a8c5f147e267c4944095812a056411e8a430f322c4462c8071013600644a281a4812b317462f84cb18b616d404a8b7105860ea462c80c715da1f441bf87350349025662c8ffd0156018c7f38c5d18be132c62d80a50cca095476483fd1dba0bd4705854f04fe23647828b0b09d6165c2da8bb120e608bc33d8687204a3ea41818945097e118473e8f9511c6099c513816d20c6020c1558737021e1f741f182fd05e2034c0128879200a2b34213842b0bd20c442b3893c8117011c81240899fd231841f4817481073b74131406f8f4a01ba007c333001d01fe41c80ae80270f145828454801f3184007807f18b9003e0078c610c963164181808d045e224c62c800f18c2192c1818089102e31842198c5918c2192c0468515002608cc62f808318b902264348c5c810731845d98a7c80ff10a402f40718046002402f80ab08d608bc41c830b0e922dd463080470995019607d83fa804701b4011805f00ca01fc038806c80cb3184325808300ca199454d89ab086612ca041cc61011a192c21d8505002501c641c86bf00e20014084407180be199401080d70f7e112c2248071128a076a03fc86900d901ee41c87ac80df27cc782402d814a00b2036c06f00da318402f807b00fe01ec0368c610106290c51f8bb31505020e0238b1a80ff01fc62f840d148a28dc33286b7120603ac2c6859080ff317c20680470de62b6203dcbb310722e0a037cc5f073a20e45d98b8280db017c28a808d0c9607c2032c05f15fa0b0c56d892518c2145c325808d0025002662d805f00121b1c147400980ca01b44b18c5b10722ecc587805f015611ac11786650152002438e8c6106320cb451b893d007e19f427c86450c920f34428835f0796145c3f4899280cb01b4032896318b620e45d9806f1f564094839805f015611ac1178665015200247f3812f060e02ac83182ad1ffa17bc7ca8ec91c16153c13f8381140e16cc62d8bb3045e1c747828b0b144e2ddc1f18537065a3a3c3e880a50cca2c3c49e803f0cfa191432483a700fe14cc03d81c680ff17bc705854f04fe16cc5858a2716ee316c3e88ffd1cfa2de40f587dd159a06e404281c680df017c055822f128a2e0c0428303168a318416188bc80db20e4032805f08d6316c1178c5f176201b40aa872f17062e3c0028b951722042457c8665014a04bc05485790dea23443648811140a2d3c1608b53039207e2036cc5b0652317c5d8883900be02ac1178303168a31844a28b83171e011c2e181a1007e131408481d704660f14332845503c20182004c64b0011019602f80ab045e11ac62d8839014a216c037853106f20194331806d136e11cc119800906320cb40438937028213443248bb314ce2e0a036cbb3170614c4407809f10890196037806500be198c2358c5b045e01fc02f8bb900d901fe501807d014a249442d8a0b141a20e437389e080df017c2358c5b045e01f462f806500be198c2358c5b045e20e45dc80a910d2152c0318c61021204bc2bc830700de017c0328c5f177201b4055846b1072316c1178663015221a409783070af2165c2da807f0c2a020c62f8bb9107208bc1a488f305821cc44bb40838466018c6308109078a316c1bb812f060e1f444038227050200cc082407f9282251405d406f819606ac0378349060a22fc5b68719140a309a037c869177208cc4bd80850e6101b6331822f15fa12dc56b8a4b05622f2a032c05f00fe20e462d805f00da08bc04183bf169615fc037834911ea22fc032408398b6017c062866308d608bc4de823302f2029414d407f98be0654434406f818a08cc19380870a1212aa032c305012a0f3a02fc00d008e231200fcc5f073a0392006cc590d5e007c0378c6100ca23140068c5f0106017a037c01f00ca003462f817f0fce0f7c56c851715a2231401f830303420e742e1877e80cb00340328c5918be0e0408a4065816e31646308303011a03d4118834f01aa067403787f718c214541928077011a048c367832307ea08cc1a18a650ca2177c49180df02de199c0a58bfd03ed007e46286af00ca008400f8019001a317c1ce807f016e0c946308c590f22193c328819f1246199c0a483e680ff0194044800f18b20c0c03280870042007c00c88391766228426482a100fe13e40df8c3b01de200c336809d171e07b429f8747124221ac4088afe8113318462c8083801e022c0068c5f073a008400f803f06061454473835b01061ccc1b7822b02fa010462d408385420c0c045801f0032003462f823115ae065c4f483c508ca115c33689370bc614f2034c03f0b861234573823280bf003c2e18515007e017c24640658d5e2b4462c85c3007e003462f806918b2003c18185c3007e003462f839d02da0a7c05c81d10b4e16d40d780b50432) (ReplayFast.packedGroup 6 0xac7d587dd159a401462c82ad073a31841fe8edd20c63b248128c5b1c120c2c2a7806b0d621e9417480b3071e0144087853705fa1184069801118b602a4017839d202229fc2f8870d13c2029c05184931676302c029401190f2004401286bd20e61ae41bc806d0afa00540178c0b009e068401381e6802b019c2eb8e8f005e152c0558c5918b60c2c1178665015201e40318c611d92090c0bc82930c42029c06680c301a22cec0e884f91e0a0eb40b8801480cf08cc04e86c914221ada01dcbb3053e01e44b182a106260a74151802b005e0e7462c830900ce016400f85cf0bba05ac1fc89bf159210045fc824908d6122c01d848d0b12162c0c64067853e0a7415182a1005601e44b1802f18b201c401d80670b9e17742c6816b0919019e00280ab1d9200ac017896318b201c41918e8f05a6236414f807905420c4c7fe85ef00c63f9c7ca8fab0fba2b3480282ad073a31841fe8edd20c640942ea8c5b1c12255403581c30f4a23dc17486d910f2057c29b846105fa034c012907300cd01c6036846a8073013401c402b80f20014017806318c219941178a9b00fa01fc41c86c900e20014017806318c201e403f807d0cca08bc62c8095148a06c412d825700ea2fcc62d8531009a182454983bf110e2264015409592c601c4002802f00f2026c088407180e2316203fca0b021101f6506810880f300140178063000e3182039c367005e31640d08af30df901ae313826680bb31641b380a0802f06dc3538c60802b0ff476e8a6b1bf2046a002c005005d0046274906308c21594355805c801f004462f800f0746011c4e385ea802300540088017006a003e0078c0b18b9003e03585e106ae15541d1873913be170c181803f090a05b41198c5d146e2dec0068b1b18b6003c0ae83ca80d70d5c62f8c5d00e601ac62f40738e72277c181816d0466011c5bd82c280d7251462e406798be0de435b840880c30f140308c5e80cb08cc2a9814e80c30de431a4055860605b415781d280a7009c3b8819b03e607d4529405187aa0b5a027c22f0cca177a024c79500bd011641c8951111500e601c813900e500de336879c805f00bc41c8c5c805f2ecc5c1402387c617b40ba402180fe3172004c0230011003618180190042021c5bd8137001a02ac0ab802f001100ce28b85a8805f0574484400f80ee0c0c1898b7b001a021c209840d007e316c019815d001e316c03b830316f60034043803f02ba03ec484876f045e25043078096801f242407d800f0ede08bc4a0860d012d003e62d803f06061614007805502ba00ba019c30316f60034630864b022d00be07d876e804f05b448d400798be27ec019800718b2317c62e84cb010a316c02287d1066a00bc0038c5f18b200cc62e84cb18b601143e8822f014a02146998027018e030419e84a1017a21bc04a402798be1cbc5d8800718b200cc62e8a4304aa0114332822f0f7e06c404284cb18b61f4419a8303004e06bc1358bc50312096c0544027894202f41138355012a009c47189b704ca0c9c2c3402f805e012462f872f176231640358a8306062dec37880c7010a132c62d80450fa20cd401f8861005e06bc01b82890a2e09ac0c4891900a501260d780c10dae01c2017c22f094200bc05e404590c61e6c00640338ad2317a003cc5f07522bb408580590586031c62c86a317621cbc01f872318ba25144d78749010a2e3c01987b5066a260403284a1044e038c003877c8067011c62c84cb058617ac62d80c7009d00be62e8c5f005e132c62d402f814a02ac62e8c5f18b21f4404a867b0d0e33ac4038061005e00cc00086df130a031402480ba8067025462e8c590fa202d4181880700660b244198837066a1ec2019cc5d12a2317c675809518b21f4405a8807014a19ec3438045018e1bc440482c118be31641818807014a1f440288033035e041402483030b860cd401e8977019208ca028cc590606201c05287d1045e21bc0c882270a46137401f83350b5220c409d8c8f00cd01163c78237025a21ba017cc5d18b20c0c04a8807014a1f44331822f0cf61a1c67589b7005e02ac62f8ceb0d0e19ec04a8c5900c6201c05287d10cc608bc53d837100fa02ec57488bb039a035c2298051008a185419b84cd026a02fa022c0a506e201f416c801d1632418c62c806100c63f9c18188070fa2198c62e8c5f10de014401981af0182133407b842d0b9a126c636860b0aee2efc1118811008a0efc41c888a808b317c5df902501563b24362827f1e0a152413e8ffd0b662c2c04185bf07c614dc3db82fd01a608bc33189b71d1e029462c83fd18ba0c6c0228821015e222402c8a92808b3b7462c813f1ffa37e47828c5d204a02ac7648fa91cfa0754356825905c203f42b8809b200a1e5443c8e0b05160702017c327008a07342e1803f066a01e40c8822709f20aec1af89f509ca047c017831a808b31641938303014a1f4443780330182041441880450f2a026a062cc59100e089c019830305020414117867b0d0e00c400d817902da0a7c49e84f90c2a27d409e857b033100c6018823280f331641818011035e03044bd8078817f023c17f40bb8b860cd4064407d8a46131c0284061814a198c117818100fa0d1c194832b00c20a7411983710bb20b6407c85230ddd02d662f894518b9025662e8c5f128a0192018cc5b064e))) (q (ReplayFast.packedGroup 6 0x317462c8c5f0a62015c017826b0bc2302c1d88085044d000e001804880bf000c02f40618006017a02ec00302a1016e00181d880b3000c190405580060712029c0030985014600188a0809f000c0d6404d8006100a022c003024d010e0018382807b000c086403b80061a8a01bc00314c500d60018172805b000c0a9402780060532012c00306490086001855a803b000c1f6401b800603d200cc00301d1005e001834e8023000c05b400f80061f9a006c0030159002600183f0800b047409083fe800700bc001806318c1000e002800918b631743ca8003146e2c0456b40098012302c62e4009805e00240318c6080133164004802f000609ac3e88085001e089a004cc5918ba002411780268013003400487950006001451b8b01005e006c56e400d80061744004cf05001230a46308003000a00bc2f5801b000d0026747802b003a3e54010800501563b241698e0b140e16cc58580b3071a1664001902518be3eac2f787dd07aa00dc62e8c2918c23f9c566801705fa1584012857d001a39f4300882105c20024017801d18be04442888018801300243cd894f00590036747801d1f2a008400280ab1d920b4c7058a070b662c2c0598c5f0bde3eac3ee83d5071a166401b8c29204a3f9c566801705fa1584012857d0d3e25e401f802f18ba170c001800d112e00ec2d185dd0021009600e8c5f0bde00847ca8fab0fba3f9c5668005005e0e74812810308c2009462e837e804b0be401a804d20c600944699072806b118417c8005005e021462e8003001a0edc01f83030b861f4401a84a101b60d5c8318233004a02e483985b5030d00660178c610036016c05583030612000c00c8609043e13e40a1402d805a077a01bc2d7011100860558ec9004200dc73e83fd1e0a27cc62c8df903d100ee62f839d03f900e67648edd07fa01ba01bcc5d181500ae3ec8c58804300843ca8c5c804f31840468433004d00860108003146e3184031802e804f00bc0018c6108fe192c24e81b08043000c0028b0115ad00764b18c5c8037016c1ce80ab15da2ba437980ed022231642068411022e0acc01f83030c8a1ad40198851010e0c641a082328033016c2e1839d146e02ac11780190c8a0a8c138808f10921d0401040198c12087c10d8413003a006c00c8309146e0e1c034816b0a4a1ffc54f82d080430d7c562400398ba2ecc62c8c0b0606009c01780370006203c330854b12a20e742e1803f1072008462d87950b3608c40c28c610056284435b402b910612e40d081d68043009c01780370bae152c1ce8c0b107231640428bb306060de4001880f0cc225443e88531076e027c06d831d081600041aa8ab9004205b4015888a806f317c0138661005e152c0018951101e2efc01b8039107200b42bc8231117e0614630872f0f1e02c40d080428073203c4a8883918b21e5462d87d10f360c0c62f802f02aa1cbc378893b047e19c40b7833513be2dec2e1890b03a20b0427881af04320c740324037928a317a013c02715a100b60a3815b0f321e3a010c02f073a170c181802d0d762ecc5bd8020805b1c2c0484027800a20e401d8c5912c600fc01785c301560e74027802f073a3164042803f0b8620e45d983030006203c4a8802d00f61f0402280270fa214c41db80db09420c741b985ab006e00040178c59076e14c402c80030b6a169c18280d90762283c21b4037817200f41198241006e2752013cc59005e021401385af035e16d418e8128804f3164017800312c6316c41c8795004e00b45d982d502660e64317807b00b2203c02289510f8200fc2e1830303ae02e445488a3043a00e42ee85a3002100e61ce8005003e090458a879d0f9e00e2027cc610c9610cc0de88e7045e0d7402a87908077001c0aa40219072203c01780210f1e1bd40d08042807330442c7402d800a00bc1ce8c59010a00fc2e1883917660c0c001880f12a217840d08a3d03ae0a240f784b904ea00b401785e1000631643e8853101b60c1400083b1008608a2016cc5b0f2a132c386801f04822c543e78108805708640e84027917e172200ac1a118b23184046803f147a1ce44e84003800a00bc0318c61000e31640018795018e316c298890d005e016c1b387d10f321e6c0318c610cca08bc184839d060601742b689b3047e155c0b28085045208cc410872f0059000e002802f00c6318462c80790006302c1c0804f0e7201d40b68233099601b2001c00301563b247828549010500461ce83090b9e1674080885102d60f2a001c8391ffa258c03c85ef000a00bc05580631fce3e540158fab0fba2b348028c59055a3184332822f07fa3b748318ec9204a00ec0548bb300220c8c74782d311b2000c209803915162342001cc5b1c1201ac3d282e901660e3c028810f0a6e0bf40018413015200bc1ce83790bae018413c850d13c1000e747801d00361ef439f800320c60014055902520e61184372802510f2040c22f857d056e39f46fc843e80232ecc00280ab045e199401d80a91ffa258c03c85ef005e018c7f38f9500563eac3ee8acd200a0ab41ce8c6107fa3b748318ec9204a0044052853100e6234436484610a923a3c40880590f4a073c44582b905d2063c83980b3071e17c4028810f10f214dc17e84db05f2024a008cbb3000a02ac117866500763ff44b180790bde00bc0318fe71f2a) (q (ReplayFast.packedGroup 4 0x3c008802f100e00fc181800d018e1bc44c281dd13ea0c9c22981cd09ba0a544dc4013804e19a402e8011100e00fc2e1830315ae2b6404d83c50066021c040833513720b1c0148030800b00140018c5a800b316400c8c610a2a0014046802f04d60ca400a8017046202943b8804700260054006802d00c1004e0098343126e157c119801f06ba05ec021401398b20064630808d009603740098ad680330ca400a8017046200bc0088019002a0034030872f0de1006662f839d0bc200743368574802b316400a80030701005662c803d005e010400a84f9006a016400c894518bd00664ef873904a61b0a00ac02f18be011401080250032006c2028014804331640228c610a2a023443f835b005e014439e800318b609ac57a8021003d010602280410006316a020cc5900ee00bc194826b014a010427c805902ed010662c8c610a2a023443f802106b6059c00f403d98b2011402a4021846213cc026835b18c1007e62c822708621f8a002cc5918be015c1948005005e09ac62e839d0bc203c42988647076211ac279803d004231843ed804f003d0016017804900820012027c05b0ee1010662e8c0a800b316462f85e1073a0ca402b89df010a170c01f83030f1205b41e9804f081a0c4c19380410132271429880e7000a04aa024cc590f8a) (ReplayFast.packedGroup 3 0x18ba000421480608003000401b8c608003000c0098c59007e316c181802f008e0044000808d085200cc56c400198b200ec008803f18b60c0c0178047011600340028e8f0012316462d808118b200bc023800d00be2b4400380010de10026019802b001e2a740028e8f002e002c0048ec905a623641fe8edd1c1610d43d282e905e600e436890731fce00ec8318c5f1f5617bc13d80230a6e00547fe82a51e09005617e80530d5e0464782401398c210a40304001810a000406d400f98b2316c6148c61005e011c0098c590cd201740528c2918c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a4080004000000800010000000000000100080200004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a4080004000000800010000000000000100080200004a0200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a4080004000000800010000000000000100080200004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 77, 87, 100, 156, 175, 202, 219, 226, 229, 231, 235, 250] 0x40008a4080004000000800010000000000000100080200004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
