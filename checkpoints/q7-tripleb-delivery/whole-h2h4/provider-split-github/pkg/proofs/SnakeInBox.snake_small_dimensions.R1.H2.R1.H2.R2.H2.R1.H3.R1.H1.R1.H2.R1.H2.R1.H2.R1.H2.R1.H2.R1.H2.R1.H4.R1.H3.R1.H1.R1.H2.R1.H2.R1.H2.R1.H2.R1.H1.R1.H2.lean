import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14d693524)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021842f85d) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1722844c889) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d636c668cb)) (.fork (leaf 0x102a03) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1d22c454889) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1686c9590)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e2344678c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63d4798b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14a8e4)) (leaf 0x1762cc5583b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x73066))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6985b)) (.fork (leaf 0x17a2844e88d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3446788f)) (.fork (leaf 0x19623c45883) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2b44682d) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17def42a6)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e61d439863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10f1e3)) (.fork (leaf 0x1662ac51883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 44 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(conC h 0 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 52 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x148860)) (leaf 0x1f22e45b839)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1b235c6a859)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1da374688cd)) (.fork (leaf 0x18624c41803) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1d62ec578ab) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1508f0)) (leaf 0x18e31461883)) (.fork (leaf 0xfe1bc3382f) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023846e8d9)) (.fork (leaf 0x1c22844f891) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1a228448889) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1e638c69873)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x161ebc296)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10a169) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de37c6788f)) (.fork (leaf 0x19a2744680d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1de2c45782f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1578fe)) (leaf 0x1b232463889)) (.fork (leaf 0xea1cc2a835) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e2a4538a3) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ae2644b893) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2d452895) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150e9a28c)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c31823) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1762744d893) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x16c6d129c)) (leaf 0x118a2f)) (.fork (leaf 0xe21bc3382f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1be35c6789f)) (.fork (leaf 0x14227c4e891) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e234466891)) (.fork (leaf 0x12223c46889) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15eeb6294)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf21a433849) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f636c6985b)) (.fork (leaf 0x17a2744a81d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c6588f)) (.fork (leaf 0x19a2744688b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da394668ad)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x184f022aa)) (leaf 0x1ae31c61847)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62dc59833) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 45 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 53 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 49 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 60 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1498e2)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xee1a433827) (leaf 0x7))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1b235c4c859)) (.fork (leaf 0x13a26c4681d) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x15226444809) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1622b45288d) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1776e72a2)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021c436851) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x109145) (leaf 0x1d6394718a3)) (.fork (leaf 0x1822844e821) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e635469893)) (.fork (leaf 0x16626c49883) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1171b1) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x164ec2298)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17e27c4d88f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19e2444788b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2bb)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x105177) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15229c52889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14b68f28a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 56 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 23 1 5 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 51 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(start h 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f69728c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842c821) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x13e2744d893) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1762bc568ab) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1696cb594)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x10616d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e2344668c9)) (.fork (leaf 0x10d18f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622bc56891) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x15deb4294)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be36c6985b)) (.fork (leaf 0x17a2844e81d) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c4784f)) (.fork (leaf 0x13a2444688b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1816fb2a8)) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 45 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 49 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 59 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x156ea6290)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xd219c31827) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13a26c4a88d) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x112a23) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d62ec5588b) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x151872)) (leaf 0x1c631c61883)) (.fork (leaf 0x108a0f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x202384688a1)) (.fork (leaf 0x1822844e899) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0x13625449883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e22c456891) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14c868)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d61bc35863) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14227c4d897) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x11318d) (leaf 0x120810))) (.fork (.fork (leaf 0x104151) (leaf 0x114a27)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2b3)) (leaf 0x1d232462889)) (.fork (leaf 0xf21dc39867) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e2bc53827) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16e27c4b893) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722dc598a7) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 47 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(start h 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x152e9e28e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba334658c5)) (.fork (leaf 0x12622c41803) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1d62b45588b) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x16f6d729e)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1de1bc35867) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1822844f899) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1121d1)) (.fork (leaf 0x14224446889) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1e22c457891) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x160eba296)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21a433829) (leaf 0x12222408809))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be33c6384f)) (.fork (leaf 0x19a2744888d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622bc5382f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1568fc)) (leaf 0x1101c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ca2b452825) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x111195) (leaf 0x12781e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2cc52895) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 46 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 50 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 61 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15a6ad292)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xee1bc33847) (leaf 0x5702e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b235464859)) (.fork (leaf 0x1422744a88d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de344678c7)) (.fork (leaf 0x13623445883) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2b45288d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17a6ed2a4)) (leaf 0x1ca334628c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14e29451883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b635c69853)) (.fork (leaf 0x13a2644a893) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x165ec4298)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21b43584d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e2344678cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x121892))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x19e3346588b)) (.fork (leaf 0x1021e43b869) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1d239454869)) (.fork (leaf 0x1622a452889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1b22644b889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10815f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 48 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1468dc)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1021842f821) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1b22e44c889) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1d63346588b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f63b47586b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x168eca592)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a233c48851)) (.fork (leaf 0x19e27c4780f) (leaf 0x122814))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622bc568a9) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15d6b3294)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x398370680ce18823026) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63746d85b)) (.fork (leaf 0x1422744681d) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3446788f)) (.fork (leaf 0x19626c45883) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x154878)) (leaf 0x1ca33462845)) (.fork (leaf 0x1e61dc39853) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e634c49853)) (.fork (leaf 0x16a2744c895) (leaf 0x12689c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762dc598a3) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 45 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 49 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x155ea4290)) (leaf 0x1101b9)) (.fork (leaf 0x10a163) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23646b899)) (.fork (leaf 0x1b62ec4d893) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ba3446684d)) (.fork (leaf 0x10ea1b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1736df2a0)) (leaf 0x19631c61883)) (.fork (leaf 0x1de1bc3384f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023846e8a1)) (.fork (leaf 0x1822844f821) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ae35469893)) (.fork (leaf 0x340580a012223846010) (leaf 0x124898))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1e634c59873)) (.fork (leaf 0x1822c456891) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1626bd296)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be33c4784f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1de2bc5588f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x18c7112ae)) (leaf 0x1a232462889)) (.fork (leaf 0xf21d42a835) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 47 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 62 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1478de)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31843) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1762744d88b) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6588b)) (.fork (leaf 0x20220438861) (leaf 0x11a804))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1762b45588b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x14f86e)) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1ac3384f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1c22844f89d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1a233448851)) (.fork (leaf 0x16224447889) (leaf 0x123896))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1822c457891) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14b8e6)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d21e434867) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f636c6585b)) (.fork (leaf 0x17a2744681d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19e32c4784f)) (.fork (leaf 0x19a2344580d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3945686d)) (.fork (leaf 0x1622bc5388f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x185703604)) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba3646a895)) (.fork (leaf 0x10e195) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(prev h 60 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x159eac292)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xee1bc33863) (leaf 0x4e01c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c23646a899)) (.fork (leaf 0x17a2744d81d) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1922a444809) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17a2c45682d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x152874)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021c434851) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e6394718c3)) (.fork (leaf 0x340380600a113826048020) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1a62cc49883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1656c3298)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ba3546685d)) (.fork (leaf 0x13e26c4781f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1a233c668c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023c4748b1)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2bf)) (leaf 0x1b633c668cb)) (.fork (leaf 0x108177) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23a472869)) (.fork (leaf 0x1722a453889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1b235c69897)) (.fork (leaf 0x1422644b889) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10415f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 48 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(start h 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14fe9828c)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac33863) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x17627c4e89b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021fc3783f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x14e8ec)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21bc35867) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c234466891)) (.fork (leaf 0x11518f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1622bc56831) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x15e6b5294)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe21a433829) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x17a2744a88d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19e32c6384f)) (.fork (leaf 0x19a2444688b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15587a)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1aa34c62895)) (.fork (leaf 0x1aa2744a815) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2cc51833) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x157ea8290)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xde1a433827) (leaf 0x5))) (.fork (.fork (leaf 0x105139) (leaf 0x1f23646b899)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x15224444809) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2b45582d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x176ee62a2)) (leaf 0x1c632c61883)) (.fork (leaf 0x1021c437831) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x105145) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1422744c821) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b635469893)) (.fork (leaf 0x1a625449883) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e22c456831) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1646c1298)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1c23746a89d)) (.fork (leaf 0x17e2844f88f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x13e2444788b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023c4778d1)) (.fork (leaf 0x15e29c4782f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2b7)) (leaf 0x1d234464889)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1111a7) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023e4748d9)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 56 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 51 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(start h 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x153ea028e)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe61ac31823) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1b627c4d893) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba3346584d)) (.fork (leaf 0x18622c41803) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1706d929e)) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac2782f) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023846f8d1)) (.fork (leaf 0x14227c4c821) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1181d1)) (.fork (leaf 0x1a224446889) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc59873)) (.fork (leaf 0x1e22c457831) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1616bb296)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x104169) (leaf 0x15222414809))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1c23746d89d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de33c6384f)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1de2c45788f) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x188f0a2ac)) (leaf 0x19231c62889)) (.fork (leaf 0xf21d439835) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1131a5) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3646a895)) (.fork (leaf 0x115195) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722d452895) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 46 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 50 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 61 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15b6af292)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee19c23827) (leaf 0x6a054))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1b23544c859)) (.fork (leaf 0x1ba2844e895) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6384f)) (.fork (leaf 0x13623c45883) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15a2944682d) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x153876)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x107147) (leaf 0x1e63ac71863)) (.fork (leaf 0x15629c51883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e635c69893)) (.fork (leaf 0x16a2744a893) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762d459893) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x14d86a)) (leaf 0x1822fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1be27c4781f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1a233c66851)) (.fork (leaf 0x13e23c4580f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021e43b839) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1181e9)) (.fork (leaf 0x1d22a452889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1722644a889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 48 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14685c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1021842f859) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be35c69897)) (.fork (leaf 0x1b22844c889) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b63346588b)) (.fork (leaf 0x104a07) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1d22e454889) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x168eca29a)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21b42682d) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1a233c64851)) (.fork (leaf 0x15e27c4780f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63d479873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15ceb2294)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x79072))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ba2844e88d) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3446784f)) (.fork (leaf 0x15626c45883) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1da2f45682d) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17e6f52a6)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e61d439853) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1c62cc51883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e636c69893)) (.fork (leaf 0x1aa25449815) (leaf 0x12681c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e62d459893) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 45 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 49 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1488e0)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x107163) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ba3446688d)) (.fork (leaf 0x18628c41803) (leaf 0x11b806))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x172ede2a0)) (leaf 0x1a631461883)) (.fork (leaf 0xde19c2782f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023846e8d1)) (.fork (leaf 0x14227c48821) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1a22c448889) (leaf 0x124818))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1e638c59873)) (.fork (leaf 0x1622b454831) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x161ebc576)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xde1b43584b) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de37c6784f)) (.fork (leaf 0x19a2b44680d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de3ac678af)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x18bf102ae)) (leaf 0x1d232463889)) (.fork (leaf 0x1ea1d439835) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e2a4538a3) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16e27c4c897) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x112a23)) (.fork (leaf 0x16a2944a835) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 55 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 62 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14785e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1b62744d893) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d636c658c3)) (.fork (leaf 0x2022043e861) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x16ced229c)) (leaf 0x2023045e8b9)) (.fork (leaf 0xfe1bc35867) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1be35c6785f)) (.fork (leaf 0x1822844f89d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e234466851)) (.fork (leaf 0x14224447889) (leaf 0x123816))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622bc54831) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15eeb656a)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf21a433829) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ba2744a81d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de33c6584f)) (.fork (leaf 0x19a2b44688b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3946686d)) (.fork (leaf 0x1622bc558a7) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1857032aa)) (leaf 0x1ae33c63847)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 53 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 49 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(inc h 60 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1596ab292)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219c23827) (leaf 0x87))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x19226444809) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1776e75cc)) (leaf 0x19a324628c3)) (.fork (leaf 0x1021c436831) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d639471863)) (.fork (leaf 0x1c22844e821) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b635c698c3)) (.fork (leaf 0x1a626c49883) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x164ec2582)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15e27c4888f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1de2fc5782f) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2bd)) (leaf 0x19e334658c3)) (.fork (leaf 0x106a0b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1622a453889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b235c698c7)) (.fork (leaf 0x13225c4a889) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10115f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2dc598a7) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 48 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 56 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 51 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(start h 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f69752c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13e2744d88b) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15e2b45588b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x14e86c)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10c16d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1be36c6789f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1a233464851)) (.fork (leaf 0x11218f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x15deb4566)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe21a433849) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e32c6388f)) (.fork (leaf 0x15a2444688b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x181efc2a8)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba35469895)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 45 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 49 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 59 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1576a7290)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xee1bc34867) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x102139) (leaf 0x1b235c64859)) (.fork (leaf 0x17a2744d895) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x13224444809) (leaf 0xb956b236))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17a2c4568ab) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1518f2)) (leaf 0x1a632c61883)) (.fork (leaf 0x1021c43786d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x103145) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1c22844e899) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x16625449883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b448831) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c8e8)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1ac2582b) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1be2844f89b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x11718d) (leaf 0x120890))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c4778e9)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x2b5)) (leaf 0x1b234464889)) (.fork (leaf 0xfe1dc39867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x128820))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(start h 2 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15369f28e)) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac31843) (leaf 0x2023f46e8bd))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x17627c4d893) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19a32c6288d)) (.fork (leaf 0x14622c41803) (leaf 0xb5563234))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1762bc558a3) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x16fed829e)) (leaf 0x2023045c8a1)) (.fork (leaf 0xfe1bc3584f) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x116a2b)) (.fork (leaf 0x1c22844f899) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1131d1)) (.fork (leaf 0x16224446889) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622bc48831) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x160eba572)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de33c6388f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1de2fc588af) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1887092ac)) (leaf 0x1181c7)) (.fork (leaf 0xf21d439855) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea394628a5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235462895)) (.fork (leaf 0x114195) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2e45a895) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 46 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 50 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(inc h 61 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15aeae292)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xee1bc33827) (leaf 0x6704e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23646a899)) (.fork (leaf 0x17a2844e895) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0x15623445883) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17a2b45282d) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17aeee2a4)) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1d439853) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16629451883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1aa2644a893) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762d4598a3) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x165ec4586)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21b43582d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233c66891)) (.fork (leaf 0x19e27c4788b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e3346584b)) (.fork (leaf 0x1021e43b859) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1722a452889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1422644a889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10915f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 48 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 51 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14ee9628c)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842e851) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ae34c63897)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1d63346584b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1696cb29a)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c2344668c9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x122894))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15d6b3564)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ba2f45089d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3446784f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1548f8)) (leaf 0x1ca35462845)) (.fork (leaf 0x1e61dc39833) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d2394718a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba354698c5)) (.fork (leaf 0x1aa2744c895) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762dc59893) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 45 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 49 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1566a5290)) (leaf 0x1161b9)) (.fork (leaf 0xde1a433863) (leaf 0x2023f478881))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1c23646b859)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x110a1f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1d632c5586b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x173ee02a0)) (leaf 0x1a631c61883)) (.fork (leaf 0x1de1bc3382f) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023846c8d1)) (.fork (leaf 0x1c22844f821) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ae35469853)) (.fork (leaf 0x12e25449883) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x102159) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822c456831) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1626bd578)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d61b43584b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de33c4784f)) (.fork (leaf 0x11218d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x18ff1862e)) (leaf 0x1b232462889)) (.fork (leaf 0xfa1d42a835) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e2bc538a3) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 47 4 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 50 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15269d28e)) (leaf 0x1822e45b839)) (.fork (leaf 0xe619c31823) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1b62744d88b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a23346584d)) (.fork (leaf 0x20220430841) (leaf 0xb4561234))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x14f8ee)) (leaf 0x2023045e8a1)) (.fork (leaf 0xde1ac3382f) (leaf 0xba15426845))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x14227c4e821) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1a224447889) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822c457831) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1606b9296)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d21a433849) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ba2744681d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be33c6388f)) (.fork (leaf 0x15a2744888d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x15687c)) (leaf 0x10d1c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3646a855)) (.fork (leaf 0x10f195) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 46 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 50 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x159eac556)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce18c23827) (leaf 0x5602c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ba2744d81d) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be344678c7)) (.fork (leaf 0x11e23445883) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1da2c45688d) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1528f4)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021c428831) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e6394718a3)) (.fork (leaf 0x10e1a1) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b635c69893)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e2d459893) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1656c3584)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3746a89d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c2344678cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x121812))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023c4688b1)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x63e)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1021e43b875) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1d239464869)) (.fork (leaf 0x1d22a453889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1722644b889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10615f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e2cc53897) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 48 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(finish h)⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15069928c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619c31843) (leaf 0x110a1f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021fc2f83f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x15e2b45582b) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x16bed029c)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe21bc3384f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x14227c4e899) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c234466851)) (.fork (leaf 0x11718f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822c4578a9) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x15e6b5568)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d21c434867) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1b634c6585b)) (.fork (leaf 0x13a2544681d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be33c6588f)) (.fork (leaf 0x15a2744688b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1558fa)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea35469855)) (.fork (leaf 0x1aa2d44a815) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e62dc59893) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(prev h 49 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x149862)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xee1a433847) (leaf 0x85))) (.fork (.fork (leaf 0x10a139) (leaf 0x1f23646b859)) (.fork (leaf 0x1ba2744d88d) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x19224444809) (leaf 0xba56d236))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17a2c4568a5) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x176ee65ca)) (leaf 0x1c634c61883)) (.fork (leaf 0x1021c436869) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x107145) (leaf 0x1d6394718c3)) (.fork (leaf 0x14227448821) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6354698c3)) (.fork (leaf 0x13625c49883) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1646c1580)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1c23746689d)) (.fork (leaf 0x1be2844f81f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x15e2444788b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023c4778b1)) (.fork (leaf 0x1de2bc5382f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2b9)) (leaf 0x1d236464889)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1e23a472869)) (.fork (leaf 0x1171a7) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2e45b897) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 56 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 51 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(start h 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1546a128e)) (leaf 0x1722dc4c839)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x2023fc7d8df))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b235c6a899)) (.fork (leaf 0x17627c4d88b) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba344668c5)) (.fork (leaf 0x14624c41803) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762bc5588b) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x150870)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023846f8a1)) (.fork (leaf 0x1822844f891) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x16228448889) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822c4568a9) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1616bb574)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x107169) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x19e31c4784f)) (.fork (leaf 0x15a2744680d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1622bc4782f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x15787e)) (leaf 0x1a232463889)) (.fork (leaf 0xfa1d439835) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1161a5) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1b23544a855)) (.fork (leaf 0x16e2644b893) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722d452835) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 46 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(prev h 50 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14a864)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x72064))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be3746d85b)) (.fork (leaf 0x1422744a81d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x15623c45883) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1da2f45688d) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1538f6)) (leaf 0x1ca334648c5)) (.fork (leaf 0xea1cc31853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1c629c51883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e635c69853)) (.fork (leaf 0x1aa2744a893) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1686c929a)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1b43582d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c2344678c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0xce595242))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021e42c839) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1722c454889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1be35c698c7)) (.fork (leaf 0x1b22644a889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdec14b435386a627a41b0ca1f05450d7e3328c3486bb30e457f877a86b713b4400435981da03bc15043579342269414e435587aa30d21a9cc3d13ca088c4f4435186de0dac14b434f986a0f6c1a5c08101850d161ba8373052d0d0687390f686030c04790433f86023c7a19ec3011e390cee1808f1a86730c0478c42c5858a38e219bc2c51c6d0cd61628e3486670b147194331858a38c2168c2d11c550cbe1688e2886570b44713432985a23892193c2d11c450b4e1698e0c864b0b4c705432385a63822190c2d31c0d0c6e1698e048633002c6fe42f185e236b218bc2f11b550c561788da886230bc46d342cf859e3632171c2e31af90c361718d7a85cb0b946b742cb85ca35b2163cd5f058e0b2c6a8430b858e3532184cc2f0ba50a9e61682a6824330b4090430798721e0465e877e809330d402480c2860b1e14368874c86071a7c3508c4e80c7018c02e80610d02221c61c407380e60a5a180cf1500023c5a17fc8091016203440782a3131a264462741b1836230e217dc08100f50bde61b874d19661d2a174cd851b0e02462e6809118790b4e70082af1c050b4670f8e2102631ba461c813118810b367078c7f1c210b2671d8e3d02af055c0b18c370e1e30e2162ce2d057238ba161cded1bd6370c63c8dc4801736c400582ef05e2379c1618d9d1b5a36f400582f1059e379c1618de91ba2374c6e18dc51b7236ac17b8d9a858737646c98c771b29002e17d82ff05e236bc1778da105d236441718d8305a60b1416482cd05a20b0c00590f521e6344a005c00b1a410b0e1618d2e85a30b4469c42cd859a351a164c2c91aad0b161628d6685a70b4c6ba42ff9b62370217dc2f105de0b3c6ea8dd71b8637146d88dbd1b5a367c17bcd8d1b0a31cc6c342c7858e34ec1548d3c858f0b1c69f42f19b460ad46d242ef859e0ba46c742cf85de0bc416782cb058e35846b18d5b1a9e35446a58d3f020e34f2178c2e51ae10bbe1718d7e85d30ba417282d31ae50ba61718d8085cb35a40018d6a85c735dc1558d7885a70b141678d64858b0b241628d5485930b341648d44859b0b441668d3685a30b4416990f321e23442169c00b1a3d0b461618d2c859f0b141658d52858b0b241628d4285930b341648d34859b0b3416790f121de343a167c00b1a390b361618d2a85970b141638d40858b0b241628d3285930b2416590ef21da3432165c00b1a350b261618d28858f0b1469882c7059243ac8748d088593002c68b42c785863492162c2c5058e43b48758d0a858f002c68c42c59a4e0b0e6188d22801730b468a4009801232c400542c1801232bc00542bf801232b400542bd801232ac00542bb801232940054007801232540054005800a317c00342b9800a317400342b5800a316c0034003800a316400340018002315c00142af8002315400142ab8002314c00142a98002314400142a3986630bc62542a1986230b4624429d985e30cc6234297985a30c46224295801630ac00442938016309c004429180163094004428f8016308c004428d983e002a145cc1b00150a2660a800a850f304c005428597de002a141cbe700150a065f2800a84ff2ddc005427d96ea002a13dcb73001509e65b8800a84e72db4005426396d6002a12dcaa9001508de553800a846b2a9400542339546002a118c8ef000d08b64768006845723ac003422791d2001a111c8e7000d087e4718006843b2384003421b91be001a10cc8dd000d0836455800283fb229400141fb9146000a0fcc8a1000507d644e800a83e7225c00541f18e06001a0f7c701000d076637f8006837b1bf400341b98df6001a0d7c6f9000d06b637b800683571bd400341a98de6001a0d3c6f1000d0696361800283471b04001419f8d7e000a0c6c6bb0005062e35c80028313181400341878c06001a0c2c601000d060e2ff8006830317f4003417d8bf6001a0bdc5f9000d05e62fb800682ef17d400341758be6001a0b5c5b5000505662d98002828716bc00141418b5a000a09fc5ab000504f62d480028277169c00141398b46001a09bc5a1000d04d62cf80068267167400341298b36001a093c599000d04962cb80068227165400341118b26001a087c591000d04362a08002821714f400141098a72000a083c537000504160038535000903ee0038533000903a6003853100090396003852f0009038e003852d00090366003852b0009035600185230001033e001852100010306001851f000102fe001851d000102f6001851b000102ee0018519000102d628780088167142c00440b18a120022057c4b7001102b625780088157101400440a985a20012053c2cf00090296165800481470b2400240a1852e000204fc28f000102661468000812f0a0c004408984fe002203cc27b001101de13c800880eb04ec002407382220002038c10f000101be086800080db042c000406b82120002034c0af0009019e055800480b302a4002405781460012027c0a10009013604f8004809701d4002404380e20012016c06f000900ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x13fe0f681eb052d0fae1f483eb09fb17bc34044238846310a0eecc3708f607740ca44fb82aa08ea221cc37023e09540c9439f824e04dc4934395873e288461e43198e4e1ca414e42ef88863102169c2a90a8d0b46391871d0539047e08f8395186d0b3e47b8b3f12610b364d689a905390b1659f8ab30955002e16684fb058a0b441718e1d05a6002c6d882cf1b720c641618dcc80170c6416182ef1ba237940058dfe89f70b2472342cd9cb6396427d8e49059a392a27dc2e31c320cbc19b832585923912171c32509f60c546f282e305de374a27dcdfb062a37846ec8df91bda31ec6f5431585c6373c6d882e5858e36d2171c2c7059e36ea163c31509f613f417182e509f20b1a27ec2e91b1513ee2718d9889f335642c28d5a89ef3c1c0038f0889eb3d040028f4289e33d3c47d8f5089df404c54b901489db30fc8468b532115139e85b848f21690c5e86b82c121b10bc686f800921c10bbe1678dbf05e2138c1778d9c859f0c5c27382e9059d139e2718d9a85d336141748c35011a361a272cf3311a63cd2271cd930be23652041c08300f5136e2ae8a6507dd135e2ab874e843330fc10f821915b9134e45e8930899b29c45358c4e8997123c26b44c9901a202c1b544c7845a0a8a262cb3119ea2caa261cb41165d1306305854f0a8d12fe47b8b3f165d12f62f18683030a200225bd069089e41aa25acc390ef612bc09c82a2896730fc5718ced15c9061e0bd81870d0512c64f18c3c895f30e40a081a90ef512b661c88870dce0502255cb2b19ba2cca254c4d3188512965578ab10539126e3a48c36891f138c621446f8d0a05dc234c691054501061ac8041018910ce23c847d1899107e3318c348837031c066885f008a30da207c35905420104066428b9216244414e4235846a07cc1458c4e880b107420d8296880711ec23f8c4c880330f44f48ced13d505de34281770d010fce11d8245192621421f0c9e518790ece56f8c3e874328541d08a0a8737022c0614269947228f41514215987a0a8c2dd836113d5084659f88ff165506d61088c6f042905063bb8c38808711246408442806f16fc32e40358efe32e43be4033946228ac1514031903a313a012c033186e00d40188c35006e000c01380290282310c5a383c3073600946218c3707e61c3420340258052009c0188037006a00cc61b80250282310c1cd8c3507862d1c1d9804300060aa461c8c41036a0fcc13483e10806101420083ef117230fa200c29d027e04ec40243f3986a0ecc2478433087a171c61e42239cee3a320fdc5e3100107e665d868a834728546638a0e828300cc61b8035006230d401b8003004e00a41548c43168e0f0c0d181410e1a101a0a0cc3718862d1c61a83a5073610044438a9707860ea42f781f908d2050461b8c43073603ac1114141881e201423782a3083e284c0a0829d0d9a30fa0d1c027006200cc0148035008600dc001802505520fcc61b8c43168e30d41e1840708060f841d283ef073617bc62081b5111a20140d1813f053a22e461f41f9880207ec47f8929116607e41518175142512664f68c3c88d304fc0c6829c87e730d461b8c43074a0e6c2f78c3718862d1c2008a97186a31040da8469111a03ac2e383dd187a0fcc0f184e1141a284c1be84ed09a5123e61a88f50c1e24ac32f868f06d507ee0fd820d1251122e50a8cc9142511be61a81850302196a235c527104a208a0ddc6930f3e227a0dacc39037632040da446986d623dc4954403880630da232c6cd0d89118e0ba817d0d0d117e84f82bd21411176366829c874305ec1d043c390be0f0a220c2a3117a27b221ec3bd19420ee221dcfab1f8110e681082bb204510be860842e886f230c61f443387de0a8c1b588bd125630f447a8432886b328c26a443386da0ee215fc2bf219510be15f90c8885b2404494442389ae3244267441388261a1a207c3dd081e108a213c227045a249a211cc370eaa1d8c3a4423d847a323c11c441f8432086c493441399721a22207c62b0c761a1a204c8c5187d101e61b8749035e1d1a202cc370e261b1c3a3440183061002201c1d903721d12200c40305450f861f08c36879f2a642c083dc87370e6c61a43b58c1216da1cdc3a5079e0f0c1da4223988630d41d2822303c608e2111cc37168e30d442f870907521d240d78c3515260fbc1118401073630fa201c2230456249a200c5b902820a8c1fcc8cd14250fde27084d28447060c11143f58f0e1e2c62743f39276252c49543ef925233c449342bfa18a0afc86343e1834e06a43a243dd8d02332c34143b5876a30d21e7cc3510be183432e43c7831a062c40243a594ca0e920ddc1bb18710f0e43983c183c608ea1dbc97712f2313a1dac65d1996196a1d9ca7b14ca0ef21d5c18705450ea661b874719ae1d121d3c8cf12d10e965398a7b187a0db41dd422384460a8a1d0c23105450e764b58cf112d10d4e1a98c3c87371b3414e88f3117224a21cccb470e1a0e5e5b188f716590e5636c8c3e87270994121438f986e217c38b8387986e15745a3874685b70b6c16a8296870b0a8c1b588cd12e1023e04785cf18790876505821d14210e0e61a824d00fe031a1bfc24d03c608fa0dac1b518710dde61a808b049a031a1b5c97b12ea0a8a1b4c55b12f624b21b3c66118690d8650d836086cb0f541dd836386f2)) (q (ReplayFast.packedGroup 6 0x411482c433ba06a402419d451f9fbe3fca281cfb51f9d14067da8fc889f33e347d144f7861a3dda279cf611eed13c67b08f7c89db13dc27844e79d8a3b62272cec51dbd0ff674d8eae87f73a6c75a42fb85f63a320ddc1bb1cd10d167278e68867306ec73143299c9e398a186c345061a0ca419c8f2a868b13947b1430d868a0c342d88ef0868b0cc42d78eda86630c9c2d68ec6864f0c9c2d58eb0864f0c9c2d48e9c864f0bec27c8e8e85f70b6c1988e7885b706ec1938e6485930aac009834505f506ee18d82c91ca1010600e801b008230d2017c00f001a0aa402e82db005d001e433800703750fc654b83f086831e4c0eb851e858321ac1608a7116ae2f3c60e427791221ec204ec27701390cbe1fe83fa85630ff4158409b87fa026a156c4f3055909c628182708247140409142c7858e0cba174c2c71bba0ba42768df286370b1c18d83411bbd117e22f84e689eb13d427345f5a0ca41ea2f9d06720f1177683290788bb740f482945d9a07a41422eacfff067d174e7eb8fea8ba33f547f545cf9f563f0a2e6cf831f3117167c28f988b873e147cd45b9866a3db2180cee5060116de77383008b6b3af476945b39d2a3a9a005c00b1d090cde0058e82865f377418d42c7865e0b1c6db432f9b66372a178d0cd05e10c9686690d285c70b8c736430b85c639aa005c2e3001639ba172c30b1ca50b8e2d98325066e0cbc17282e31c3516ce1858e568a4f0c2c72a42f1a1a20bc215fd0c3057d139e85884e68a3b42b4293445fa112117a27ad08708bd138e84284e289df420c271433fa0220cfa19ed00f067910e6806843909de406a21cc43920510cd6798833486673cbc199432b9e5a0caa278cf290651139619c84f109ea3c9c2728f3689eb13d47a244f189e23d4a180cef706010c8677a832086233bcc18844f79dde0c3219cc5b1067213dc776851d1df913de27b8f0a8b633b5c2d7cec30b5b3ab42d5ce990b533a2c27cce7506633984193c2c91c990c6e6f882e8859313b41648331064e384c6f7831a85930b2471f44ed9bb60d066d98dc68597352c16543179a920b2a178c34105e20c5c86e42f185e243921a0c34109da0c5c86d44ed85e2438a22fc45f213a13b4849445f88be429a271c4e3213613b484844e388be429219fc33f09de407a19fc43920590cf619e84ef20390cf621c902a86770cec2779018867710e48134335866a0cec2728f3e867713d47a6433589e23d6a199c333066a139479e433589ea3d2a199c4f11eb10cae195833309ca3cea199c4f51e910cae2788f5686530ca419584e51e710cae27a8f46865313c47aa430186020ca428e8f04865313dc7894321867e0c8428e8f02864313dc7884311867a0c4428e8f00862313dc787430d86760c3428e8efe861b13dc786430b86160cd41728e1706550c2e1648e4285d30ba4199832906423852174c2c91c810b2e18884e305d20c34165830b09f1157e2af804718691306284828b053a15ec26045a782aa141a1b7c3d106dd169615585bb0b6d168e15585c30b6d01ee155807f00f5168654b8a3f077d135e61b878909ad167e61b8b410db21d322cec2a909811196157846480bf016c61c805f16c61dda08ac2af02b604bc08a4037986a184401b43b585560ed2182c305186d09be446826e86bf30d432f8cc106bd166e11d8c89047d135626a8c428b331dec61c45978f0230e22cac4d51885133e2678c42887f10fc6204593800e227a2c8c77d1871163e3bf8c388b1b1d3c61b438d871a30f22c5c0011161162615e8b788b0f2b8461f4583800a23c2282c2c10a09031e0638c348afb197461a456b8cbe30d22b4c2b50c0d159e4f58c3c8acb279c61e40958be230c404a429980020a622b1c9e91879155600185a488170abc08a4391872230f215dc2bb0815151e15c87048a8b0aac03d40cb819630d2061c0c3186903160628c348193032461a4543855200ba0dbc1b7187111262248c40888f111c6204445888a310225cc2bd097106ce0d98c388337066c61b4195832a30da0c8c191186d065e0cb8c368333066461b4541855e1b1229fcae3187d14f65728c3e8a771d2c61b45398e8a30da29bc74d186d14d63a38c368a672b9c61f453185823072004c009184114be56e8c3e89a313446214511855616da228c0090a21112e225845118990c8e61b870d168e1d2a18acc3f16a2123c1d94047808e158c61b42e586460c546fa8df71bda37ac16182e5062a37d46f586971bd90b9661a80f51bb237746e48db105c90c5618a852f0a620c546d882e51b9636cc18884e305d20c3416584f9061635246328d4a8a630c546e28dc91b620b92297cdc31b9236c417240339fb200cc7ed4193832630da296c3d914be0ef2295ce710f1a39ca294c2a911f215fc2a344f989f23572273c4e72175149e27390b8862b0c546f142e985d23622271c4e31b2d149661e88c314ea2792041c1e101050dbe61e83d9118627b21a6cf87069a3e22041c2ab06de020a291cebf10223b02290cfd914423f6a28fc79b03b60a8c00282a08a3b3bec4468ef886ab3e1c4be8f8880930d54024451b9682131228cc5c914ea134e1b584d30545145e097887f187114561df8c9b0771144e50e8a19189d143e61a80cb18c6031a286c49d029611da285c9050aa624a2284c7130e320a72283c2510475) (q (ReplayFast.packedGroup 6 0xa8a3e8c16102c62caa3e7ca5f0cf9188614e82d10c4215e416947cd9bda03d46f547cb987e22fc498822d0a5d1f261e883c48f8730fc36a88b9076504f609e810905391f0630e86210539086e115821b14191efe61b878906471c3419147bb80ba1ee2365cc37053a142436586fa8f7300e42a14113822604d434147b18212041c34041118d0e04443404231843e08c2315cc3f054618ac45f822d12611aee2f186ba8f5b1a4c34a8c4e8f53330424c47a7854615d423747a598722d8c2c082d10c991e8e34785e30d0d014601280510a851e7624b84768f3324bc49885610f1a064a1dac5e907691e5e5b18c388f2b0584132823c8f1b2d4c61f478b96c616044b44305986e1c3418242b7856e0a623c1c22b0436283a3c0c5750ef91dfe01e85428efb17bc1ee469b8d361a64627477b98721e1437285968dfb0dac37e82a28ef330e43c286e5060d1cde1b587368eef0dac15188bf12611cd60f785968da31cd44984305986e1e143688305196e16323bac78505451dce505872b142a05ec15142e982fa05d434141d19ce2074473942c79d7e206c76041fb86d613240fd42c3858e0b0c174477184f6313a3b7c0470aba030a3b6c317008e0b2a3b5ce710f4639ca3b4d06915f241aa016c0c7005a030a0e3ce71038e39ca3b3c97b0d851d9662082ef1932111a3b1cc390b022a443268761943e1794508475fa09241723adc81f05451bd637a853a8eb32a545418c4e8eaf3a5c74f475598721b942c781d910091d4e61c86e5100607642c7474f92f61b02363c5090d8d1d3675f881f1d8109a67ec82691fb506ae40081ab0ff51d2e5a38b2a8e9312640c183e08e8f230c59f86aa894f129c61c474585da0b9c14b41e183be078414b474392da33bc4b7405580aa06ca3a0cf2308123c9239fd00307be40120c4c5e714220624400473b91862ba2363c6c70a811cc640487308e6f0a8c26988bd0e6b32dc49742cf91860b3a144c5c1053903fe0f98289189d023e04785cb018503e66f68deb01f203fc1504733894a12fa383c2a306c2233450b413b82761c1c36c83d507be0f4461e867d187d1cc64078c4e8e5f3ef4396cfd11fcd1c6e09c81250b2d1c3e07280d9024a12d2383ca91027625ec383870f049a166a387c6bd18711c1e0f18c428e0b018424846f9824e043c34143cf87aa0eec17082dd09fd04ee621813b07aa0efc1dd8a9705be0b8416e84ff0df230e43358b6306fe093433a823b187a30fc38d8b2f168230dc0a78045052e180c03d85f101c20f3a09dc7050e0e04ec54b83b90d5a0efc61e8c39099e2f84268866b16c60934247823b187e11d41b784bf0e1e0d8209dc7070e0a04ea395c8cd142a08ac4b9413b987e19d461e824d047630e43358b630e3612fc2d3816702d204ec61b471b899e2f8438787138e021c461b08a108e1f30e45b184af0dca15fc3fd85ed09491c1e382824d0b351c160f18c428e070dac15188cd12e51c0666485e70d611bfe1e883ba8dfb22fc49646fb8a6a04a429b46f9988613fc126859a8def2d441b4413b89a230fc5a88c3d118630e4247842317c21bdc2f8807b0bf20a5c1dd800107be14941b7892902760d842a98785053a1b9c18346f78df22a5c67783bf141e0f7c50d8a1f0dee24c237ccc3914220d843c286e5060d1bde49f894109690c8e19186f5999e126a379d06120e91bc61f483b8872b0e5415046efa12a129c84b46ed89ea13bc15f851d064a10bc17846eb824a04dc34146e9919e22e4557858a8dc3203415146df84ce313236ec3df07751b6e17682e709fd1b661df8c9d07751b1674f8eb28d871af467786c28d83156c36046c38aee2d8c4b746c1968e1afe4958ce912591af62bb8b6312d908c61188a12875717bc508821d07561a1a35dc80d10011ae61b582a3117e0b3a35bc5c913dd1ad62a9829c8d6720342f388008d5f2a4435746b186c20a8c4668a148d5f17bc2c086808d5b0f441df46ab876606f429946a98472321411f454d8a9a0b4a350c6e51016200a34fc1f1035a200a33fc68b198e1a1233ecb3f0cf7230c099c929026624c2220cc3d06a60d842e484408cf30d8415188bd0acd19de34785e50d0d19d662181e30ce713842684671987a230c5e883e08cdf15745a889288cdb17ac288466b8e1a1c942838c368ccf30f42e486328ccb30f45e885248cc7248448f85328cb70a7432d82d28cc32d7c004427984e609e459645b186d620642d8410382060404626465f8bc61a3c346465d8aa20b4a32dc71f0e360a7232acc3916ba1e2c2cc46518e7e1ce4259464d92d225b410d84b48c971c54388829c8c8f1cc439b83b28c83154c169441998861064620463f823618f6097840a8c7730f42e08bd10c6518d60bc81850d0d18ce61e88c30b5918b661a85c70d1e0d9a315cc3f0a6614f445f86d50545089e29e82270765181e42c871710a102460488c348c0b1c5c5a08b348bfb0b7c2fe439b986a09541cd4491807205242a144299872071424884b9085206da301cc3504aa01fc0614601882e105414b41c38322320c0c941bf837e070c15040438086310228dc7170a3517fe61b82550236064a2fec03b02ca150a2fdc61b0a210f7e1ef8a75187917e617982f5052d17de0458c3c8b630edc409836a8b5f233c2c545ad987a297c1f045ab986a032c63880c48b53) (ReplayFast.packedGroup 6 0xb46284831905a230dc61c824b0b35107e61a841f196618b23a0ceeb04b23ba2171c74105c627c473342e385c639fa4f8ce711ce6397c6468e5c84bb097462049ed8c2a19724f5c36d0dfd27a634e86a30545279e61b804704aa066a4f2c88d110208f21a5c5ef02210ace61a834b052d0a66159829893c730dc42c873e93bf186c30f829c838b07140e08c4c93b316fc28849d7941633e450649cf94aa23ec1dd49cb952e0ee24e2c1610489270e61c82d102812706440860d0d0d26fe4468800937b183442849bb986e1e143698536936b2a244d8ca97077926be045820e935723042ea459d817e16724d4c28b0e15263e1e98c4c9127093411d441f986a171c347841e8efb2a443be459d8a121672448cebf04423b022dac5b51d563ada2b5c405099d05f62b5817d0af9176e12685d983c60912141c3b3050614fa19fc33f0bb50cae19f85d886230c44195430b861639fa3a0c2e31d01176e44885da88732244827433588723f7c7fc433386661d0419a8f6e90e70ccc7b544a786663da221cc43911250cf67fe833c84bb2d9c253425984b230dc12e887318692636252898e91e700544c6484d819e23ca3dec0e310991ba647f86e88cd71c84335463f8f7a17042fd4145828a18fa1bbcc3507a20dda164c00d05911e9648287a48293016c0a442d5882a0b52463d06920d612dc463463d882218f22b1c56318790c260468308854f102415342a5881230b4152434589da0d124a7c7b7129d268e48a8913053926764618b3f1251266e54b8a85077d2666621840509a1265e7fd833c932b16040a0499382be01842a14991849e091c626498f853a0b4437387b510d9263630082b693172d1c2ae8928930b15fc32649838dce21b24b6cc370a9e1cfa436c6cf0a811e962bc886c8f1730e43c588cf0f49258e3c4859092bb2f3c2984959911a1aa24abc24d0425239e61b8c3f11ce1cfc38c84a492a3239c61f45498a920b4a4a7c5c111b1251e1f483c4927f157c29a4939918619ba255c4a50955149e29385d8829305243dc493785b60bec11181c71cb90e8e1d18521187924965308c3c923f30d4042850e92373f8c48cc8931fee10e248bc1d3189901a673881d31ce5016602c806904251dd63c4877492131f1c3e2829c920f07bc15143a39fb20e8c7ed49038042007c07c8823186923f65e5853091e7129445d858a8a3f3e1c64f8f888677147c19d48f194c2296a477c5e7103e23b64008cd50ffd23ae30985bd0f6e2362474c14f02a60a5a064c0c91869239e36b8b410765239675585231d663b22377cc351b8a1bba471cc3f0da60eca470cc390f0a1b942c748df96b62d8428948dd822206ac1d548db936626dc14e48d9936e17b428842d586e60a7c16a82b681e303c4079844b06b1235e7678eab1d6523562a182968e1715fc38588d18a9e0b4a464c2c70e9a0a8a463c4551899065661b825103292316448904c916b21745a685309167171c15148b19882125c21f48af9882125c22348ad88ae3102455c6270c4a0a72454c08b011a16b231ec15d0c79229e08f852e914b04c420548a38b7e22ec14e489f91021fea048c89f187d02360468090913b30dc240889c91431f4c00182a0913f161c6688532913b01140c9489b825e10fa44cc8d1087d225e59f862a8bef0d547c8422b926204cc11582a283b70f7c1268813019a29cc2fb41d79ce239cc0eb81db054111a634784688f9b1a14662868880eb083c03a82128f531604342476d81e203cc6264119823204ac205473f986e1b5c5a085348ddf0b0c18d87cd1bb11bb630f87150af619021c6c4e10719175661e87a90ac90c5e18b86ec8a4f1cfc2ea433b8eda1cfc19d44398e7e10e2276c6ef0a4d0c363a084ec85971bbc3a082cb061a3df2195c74106550cc637782cb06623b7a199c741066516e63a085b886171bbc18542e58dde0b920ddc2cb0dde06ea171c6ef05c513de16586ef0e8213da193c6ef05960c9a19cc2cb0dde0ce244ac2cb0dde0cc476c42fb8dde0b2c17d42db8dde0b2c16d431b8dde0b2c18d42c38dde0b2c16145b3801616ca27ac31709e9117e18b845e89c70c5c27144ef862e13ba2edc76d0bb517663b685d8867b1cfc19e433f8e7e400419f48938eda40e2448c76d2075223e3088615053921f60ad815f052d21be61a83d5005921b630587230cb9219e0b38169052d218e59b8b3d189d2136072857308dd135e61b84d70aae1e2442640c98192318406345638aca33a42b1485781460a822c6cc370b1a2136668849a907330d41ea803b018520de75f82251d8120be61a824d0a1d209e16e82e1052d20960a78506904737b434b8dea9043047c36b821687430a8c46583a0903341a43e9906a86930b2c37782db04460bec2958e5e868f0d1c1a48c4c902f2a1452d4813986a031463780c8902315b42a582d2901f0d347bd8f5d1ec9201e3fe8ce10ff51fde47988f905391fb6126859a8fd323dc597467988b23102031c0630a850cde45d83b280171bbc19b87e91cba1e5c33c800a8fd30c2c0054797838e39223b6d02f083240c2377ce0f023e384218bcc41212e1bbc3cb42cb85961db461a8561062d1cfe80290030e7e1f8653d8c348cf30b94171404f8cf230f2026c04f009a031a3efc155092b125423b47d58a56392a029c053004a150a3e9caf915ee)))) (q (q (ReplayFast.packedGroup 6 0x31840cb4ad19f262b425bdcb3f0e4e1ca45378b7a945730e44438a2a922b123c2b14913922a244c4c64b8d84ca09125c5c9d90539042e14e810b13852e1e5c38bd1187d2e2600289e8970f066c08f83b2970b23a411d4b8398162e064868b74887310e48304249849209123e6c5750f9917de56885f696ff3dec5b84b7d83c209125bdc4a5165d28ae3738a2a96f33b8419043d3a0d219e4835425787a6095a5bbce7b15812dd65968d0316512dce0f0878a86830d047394b719f222b420cac0450329177e2ef85a496df0ca41114b6d83ce07a414b4b33808e011449444d394e6134a1dac7c707692cbe5978cdf16652dae1118ea096d3088c1fe468b8bc61a2a5b3cf671ef52d767bd8fcd15cb3e445688fb894cf230c5334aab91ae001446448e59d423aac4728eb31555282676e831080fb01f42a2425784ae2822379c08d07c10c5e2ee88c50de60c5a567cacf093124ae12581e315c9134e1b584d28ab315644954b57897e30fa5a9d069155a41aa5a6c7850da614ea501ca0318712d2e4ef829d0af60b4a598c8c3167e2cc25a2c03b0a852d0e52f890114b52cee1b183b883070f5459f8bd10cca0dbc2e08a6f03052ce614e863f8bd618fa4ffc8c3167e2f441d944f7987213dc2c08a9113fd2cd626e859496631b545744b278f6a1edc14e4b21943e158a0f9c1f304b501de11c807704752c7e66a859896332a442f78686962f155c348835e89830a7415484c08a831b9c2a049bb986e1c345a089ba8d632a443584b11952e2a241dc49a9817626a2120c25f048e0902587c46906bd2c2e46184b095cf1f1c5734b07891e16523eace5d0faa30e2581c3e507920ef2436ca7b14c20eea38ec71d0dce21b2580c4ff099d16be14585ae95cf17b44ec4ae584ca09123eac3390fa92b8e1b085c708012b862bf82d295bf26342bf89c295bb267c3894adb8f8a1f1c1458909094a2b5a09fc13f05392b6653d8a61077916be45d8aaf0b5d2b5e45d85ae957b172c55e4ad594e6230c4944ad3967e23dc59a4ab583ce1e2a3eac2230faa13e254fca950011272e4cf8ab48f4f1e8c3d343b58b7e0ed24c0c9ab116524de45d83e08d1703ec07484690d1632ec3d148d79d7e088476047bd88d21ef42b98cc70d1515262b883190a920a7227bc28b09ed1e2e08d840a8ce7310c1b6867289a71afc2ac84d28e470ad415144f79872160454881770f150dc627b83708cbb2404391865c8ee32a144e547418f6e0ed212dc25b0ee11476406880b0e622604151442f8a3a10ba27cca9f1b6224da1a4ca9f1b620d2218bc8d7062d0dc61b884f885972a7c6d8874105950cc66d88a9f0661173e1b885ce88770dc421d41bb9b6206ea27bcdb1153e13da193cdb1153e0c9a19ccdb1067122566d88a9f11290bee6d88a9f05f50b6e6d882da858736c41614223953e088a2d9ca9f0b65002e54f800b1d2a3aa215fc8d7057d10be46b842e95a30dc47d34ac3953e3a4a560ca9f1d212afe1b88fa8957b29cc3384ab5921a2ad255dcb27164621420fcc1f90d0d2ae61b58742956f0d8424546e187d20ee201ec80b0dc100be01e802e956b29846058619102d2ace605861910a119de3068a910cee1e9a556c679056a1f4a0c6c18d034a0eca51acc390ae61e6c51a4587823e161c68188a695573b2c74b83fc95532d0438b8b2a954f30e42c08b630b3115b62b6854c89cb13941884aa5823e18f2551cb4114952a8624788c30a65181e44087b30c0d29962ad82a28257230c53241178256045c205451f9ee2147a46bd0bd17c242fa1b8cf9d06e23e744d38f9e86e330f41b88f9e873f3ae446b4225873e04dc679892e8443089411082a0829b1c940a68c38953f3a1c0f28e8882d705ac09f8564953b0f541dd4a7f817a15fc53f4a9b918a418254cc70d1495139e273830c921f185c487870a952737b46f586a70d4a313a546c3e9077929fe14587428ddf0df41dc431b9b620c6c3774a7d987a29cc2e584b094f30f441df4a6f91fe241414e4a67987e2cfc299431b90460c6a532cc3d14be126252ec2ab05392956046808b0ac9293e1b089f913fa0442525cb3119ee2cba451cc3d0baa228c2004a4984b220b411d41158c020452523c7270a8128fe0ae816506c528f61f183cb077913ee12581e309f5263e1e4898e8cbb15fc32e4a31986a03bc518465d8c2e197251dc3111d923b7251cc1e3047528de59f8c3e86231d04188430d8e820c32190c741064116de3a085b686031d0418044f78e8213da51ac721110a1662519c05b0a8528c661a803f0b5528be11381f1054515f661a8a730aba15f2516c60d10b62142515c0d5018230e42c089c290db2ac443647579d9a235c291875694532ac428d4a2786d6134c2ad86be8307060c4ed89d5045519e645686790541258e61c857712c528963c684b294471d546648752930b30e448789848f5739c43d58e729443233450d848a942f30e42c08885095d228633c88a0920f1bec48385369417287c0ba8a128d5f221c3574a0989be14124eec9dd13b614ba503c9dd13b60eca027c0e501f6013a358c7610d61281642a8861189d280e2bb87890b3122ce4598c3c9403001415148a1915a22824ffc5eb0d0122ce4598352935730f450d89aa93ef04c445845e18bc216924fac88d10fe0dfa4f9c70f0d85247e61a80ed123d) (q (ReplayFast.packedGroup 6 0x24a41518427163a0242052cc2b187d010e548849d1882103461082eb185a28fc23b837d06f20db461f8b410e2e17bc4408409008617f45ca8c1b08f20d8c0f3812f0c7a046456b811f1876229c5f089d71422234c1b08445183e029422d82a705621182021cc2d06f20db420482a5055a12240f181cd188210341be8c3f16821c5c2f7888113ee2f845ef8bd70b2a123c26f804311a6122c50c88ff15622abc4ef8a4f0da614bc57681ef03e206b4502880518621d42021c49d188210341758a3f08ee22c4021812f015a0d8c3828486914f30fc2ca88b1115e123c46988a70916287c3e94c3b8df2044c29d434386860b3a618c553121123fe2478c3f062a238c3668361149e1bac36088ff13bd27de620840d0bde275c50889f70bde220461f87c50f8e07f41b086d3187527de61889f69877307c2598c1d1867142c2524c318bde28444eb8881187e0d6c46e81ab0c36187c1b084a50ab61bac0fe892701aa274c6114c2f8a5a0fba4fbc9d7113e234c4fb4c2d98420bac54e8c2105d63104206842317c217bc1dc8a9713ae0fa461f8b411102102461681e318420bac4d08c41081a108c5f083b9152e0fa420484d1184a30bc30f89df1212067c44f4c2f8bde275c60c895e985b284461481e50f8a0bc40fe836118571b4c60f852e83fb156c37581110d7e07f44ef4c29942206ac1b086d90ab61bac1ec8926984f0d5c3764c23987e0ecc04886cd043e277c0888c22984b30fc18a86cd06ae1bb2611c635054530864cf8be8983f06b40f887fc80cb161403286808e5f129c397438187120e042684c1d987e274c1b086d30a5d306e240850c9833220427e4c17987e03a408286d3120e14ba60ac5d511c60d82609c15d052d30462ae8b4714de24a22fec0610bf925f631e8362868701941f4897d068507360b082650bb507260e481cd0541303e76483208443206c50082209753129c5d4472f9efe1cba0dcc1b90965303607186d51781302659f88f7165d301e4d289a102b20d5a5d9c319156212940acc881176504260ac81090949301602283d501892ffe43a880294fb33e453e45cf9f2a173a5fbc4e70a460c32106c8c3187d06560ca8c36821b0834086497f918624a2499c8c31265227661b825511390d063a68837068114764bf851c97eb0f541dd4b5788322d5a5f9c3cb07ca0efa5f8ca730aa20fba5f7c88d0d512fb647b84d297d717bc50843cd97d622ca1a8c35107992ace43f8721156500265438bdf1112002215bc2e7056d2fae45e85d496bb3d945ae48d79192000c46b4bc58bc6201235ecc390d7a15dc5e24a0f942233bc5074ab390b62aca5f4cc0b0c462d0a5f3c4ff175925be1b5896e97cb21fc3d986a097c72f4459044e58a4613924f6c57f13d92c862e48b208e93061c174856284571d24115849897bb287c2dd85628663038c198433d9fc60cf25edc8731efd1cbe7ca872e97b33f9419e496f8aee25ba350c6e510161a8235bca1f0d6d2f561b587030aee1d0a5e9c1550b6d2f3e6648804978f05443c54b7b8b8e2dea4f7c5c7143e27ba5e2c1390b212f0e36783b297831ecc01e87e4977f1c3c3a142f1891e134215fc2bf05e12ef62df83e08d43201466486a0977707bc2974bb98b46030a5dbca73157e24a42a8829c976b1e3c3c88c4e976717bc54887b116952ec62e485e70ad10fde3398ca907ed0ffe65484d0813b0fc404e83fe975f2abc4794bad84a2051c5c649f393e630e25d5c2c306512ea67bf8ba79f2a2b025d2c36d079b0f341dd4ba386f20dec5c243f786da0fda4e1cc3912160a2c4aa89c297431f043574b9f808a0f540614b3589c2022c1094a4789d22cd2364cab10f8a1b243718a46945b1ecc5164b9d8b02221c3be492b828e24aa2d4d03f0b51199606580c50b5602343324b4d8e86043c35f4a9f97be2a7a186ce971d560c32330cbdf0cc12c5e661856695cf287c509410d821a242256bc4e909ba13522d7c7270b5e0c62561c0e901b222ca55fc61115cd0d061a08e7093871b9c4e148a1a0d22284835434f85aa0d3c14b48a38ae616622dcc51311450ade1bc82b68a930a8c1b0856883d7185405d8548822b07ac00981148b6f078c44943338b6e0cca180c30106650c962db85b8857f0afc19245cf957e173a560cabf1f790c2e1858ac285c70b8c56143219dc60c82550ce7d1581268e52f8a9714ea0efa2b5c56b188518864d186208837096420d4a7f962e30d24d4cb4d186d23ce4d08ad6909b02f44d447b5817629fa3a0c78d1541013e082804e886f12043c6843707dd167605d859c890b02fc4264011802223ca210c4190841095e24282568e3b1ed438e45bd8b7a1d0255ecabd187929260f28a488b0f161c61f4225824e0892376c8f90dd9048608f8120805f054c0174b9b87a2199253cc36d14f12e2652f88168adf07a403f820e8a9b15bc2a640f99bda37ac5c480f89733047c5c84525891e149461f4b9786da0f4436c489f8bde227a049c881022101f6049807c91fb29dc47e48959282284a186c89506192e5616b83d515192e4e3d9885094bb3b2427247bd8afe2972198c0e50f790c461988310972330fc59f88c3076524be4978cf3124d184e309861705392d0e5448b42971f17942b44b7b943e159a567c22307f52b365668ace8e5f2afc397899683332dec5ba41978332) (ReplayFast.packedGroup 6 0x21540fe42a5854a30fc08682af0c7a277c08f8aaf17210a9608682af0c7a047c5378b91094a154c169857a84c7186c3e3824d177108d62a982d30af507f62f788810c0a28941318c1f0eb207c608883aa83d31a7c1d04053806e0f541be899f077500de0298c3514e6217c2ae8037187e183446188810549063e0f88bcf0d3d014e0298165933e2fa2029cc43039a31042068063187e010c15b805303c619cc56b8165031e22042f7871716a22c745868aaf15622a7c4ef816103d20dec0fe88811882103461f8b511186018c24e812f0c7a047c11a8c3f16a2230c5f089f7152108d626a8447091e161c57c8aef15ea08ac266885510a230c429a41fd852e28f415480610a8611a4484855f09aa09341f9897f09be176c296825f04ce2a5c3788c4d0d0e2f5c15e823483d331042068c3f16a2230c1b3416580a63104206837d1342108c5f081e912121bb2029c1cd06be078c620840d187e2d44461849d09220594030805308ee150c2af846909aa123c3a088e303fa2a5c1de852d06de249c4bd836083fb30fc46183150d9a22042f78c41081a2d444fb88ff0916234c0fe848889230d7c0f18c41081a30fc461849117c2108c26a8363154a0c52248cc3f16a2230c4fb8a9089132ab42244469987e059403085430abe2d444618be113ee2a5c617418f8086310420682b7187e2d44461850d031e1c145b6863d06c60d9e21183b917c22a5c4fb435f988210341be81e309a230fc4618c2486871dac3d582a28627216436b85368563097c36f42ad920e0a9e2e48bc0851b21d42894283933e2f2450e812a84ff1da45718818843f1e2429d40639886302c03141f394e624e2031c063081a3102086c2eb0bfa0d92031c1f300c6043458d82eb187e2d0461a885f0c1a29fc60d871703c619cc10f828306c609fc54885ef110230fc306885f054e0ac210fcc350c1a217c44081e30ce617bc61f8a7f08460bc45f08c15135622ec10f854f12121bc41dc428385d628fc55f85ef110230fc5a0860d10be306c38b8a91055230fc14186d30d9a0d8414e8a1111762f845838c14850730fc29a84b30abe0a9c51987a2843f30d4306885f080e253a0f9c1f3147e018c2fe836306f22db424e82eb16362c145918477172a306c086827b0bfa0de45828b6d06c620c44158c3f1186087c548427f8966047c31e8c4084f71c5c1ea8c3f04b6230c54885ef11021c5c0888c41055a18f409783670ec1096e15789df077a121454b88d3188218f4097811f1132111451286fb17c21d843e9421f8bde220408888dd08d231020f9c2eb00c60f541dd4063987e230c0318c3514e62c8c3374063987e04343748c41021a087c14685ef11022c6c189828d11020bac6018b1b17f62c8c5a3871710aa20ac0318a97150614b413d406385d612745a38a3f0bde01940f98c3f11860abc366836305061244031855f0d7e24a429d827f099907ce1bc8c3f11860d7c2f78c3f118619b42d181f307d214b449483430e72234c503848a83e7096461f88c311ba1a1c5eb825b0ca21dbc0f983d90da1096e61f88c30d7e24a412d89e10cc50d7e14e82a91022142c5b683630a5a18f409783670de10c4e548849d05d61c5c0f18a3f08ee0db45a3806506be122448482a90aa60c4a244c1e3187e230c0e688dd02222f841568595143e118c48a427b987e230c49489310ca21ce413d8283189d11a631e812f06cf2f84453435f86f212440c78b6d12f90a361758a3f187e2d1c38b8831051a277c374428d855e1b341b18061092224fc2a1421f85d62d1c08680ad0772108c54b8be1110217bc61f88c31852079442182f1022202941d5410d96360bac0868c1b06fa108c5f089a5134230fc5a08717091230d442f860d03c60bc410f88c1139a271c1b3862d08d21b4c4de421f986a183442f85ef187e02441d988e30d9a0a742a7835f0b1a253c349869504fa087c57889d7051a2fec62749bd920e14f2244c2eb07aa0eea086cb1b021907a644f819f184d04361be80ad0bde220461f88c306fa108c4d082eb168207a448488430aa6043454b83b8821b1a04086892914ea0eea0f4cbe10bde2204620835b113e06ac098837d05d6010c62080110bde220461f88c3134212745a083b9152e275c4698c23184e111417889c90d9a07a45b684b30912014c591867d1559253e61a885f161d1a263448ccd0d0522be539855d07dd115642f89bc8397072c150444f88aa113c62640438086310a378ca9707d2237232fc625129d15f62208361162d155e1ab8b38891305946094487880a11da15dc40d148d05160f3814481e703cc15d44618aae0d7c09a858c88b71ff467187fe884f082c26843b583d201ea056c2eb0de1010e62080ad06fa010c61a83b5110230fc5a082eb0c1a217c53f8409081a1c5c0f182a518360e042528a910bde0ac415643818552153c189c363154a14d2158ca1f0cbe122c4af42ad987e0a9c04884b3091e1b4c26a82a317c20872153c23105461b4c48342a590be29cc3378c110f8a2aea056c043015a267c61a8a610c1a217c53f88810bde310461f8409081a2d0421181e317c20e0417880a5130102b6056840d188102b62118c3f1682010c61a860d10be29fc2048be1110217bc0f182f1014a02b4175849d02c211dc18983ba815b30fc5a08c35081215f4539855d0b8e))) (q (ReplayFast.packedGroup 6 0x220431186868e471dac39181ca8ea7160454888870bde1a0a282c1e30fd9094e12985048c0b129430246f5919a275a1cacc3916c6280a019cc370e1a1dd437a40038066000c1ca4625986e30fc36b8b4114ce14244de461186c223344cf85a88a83310c30f861b0c1a30fc3088c41081a027461c8845109630d42a0829d119e22e43fb858b06fa19d224ac481092915062a08983023e18b2308c625186a185430884a5187d18963a98b970c4a189c2528c3e8ea730fc04e8c3916c6227c41e809d108a212c1288c41081a23ec477800d001e1f4c54281e30ea523be41e809d108a212c51182511882103461c88ef0c4a189c252489f93d6189431384a48ea7288c61c8bd501b210d45f08753113d23be47d8a7905e60db454b84ff17aa17f4359889f91de2cd224ac2d90929181e04586068ea71d4c35987028e631294569408787a2021a31dcb5916be1cc204ecc431882103404e837b0c7605142fc463b8c460274620840d0c1a30d412881550c7611ec23f81e30bb2051415d825f04ce0d8c62680390796031405583bc8d5b2f9c0a4c2f5029102766208c3f167e027461e88c3081a21140f182f111e6103444f840d03161ab244fc3b3033e108c5f0889e91e7277c55788f711e51ab62fe889e83db0b7c54e409d83da310c311836d188210340aa82510dfe2e5c17982f517ce13fc122860d04ce051404e87d283db183461a409d86f607b461a83d105920204356804d018e0254055809c9533297c4bf4a67987e1b5c5a08226949f15942ea808d018515c647485068a97152c2b882d2948f00dc4c38c36947f08e4446877c945b17bc3d84a078e2a19024fbc90b175d0ffe62183ff095127be539855d16a224ca325cc370c9614d22ecc24b0bb111a61b68468810f30d41ac80870541073e0e7893093db014414b463b82961e7227cc31b0c750d261a484f9186d196e3078a89082515e614e85790cb50c2e1858e7105c60b947258e49191639ca0b6c15702d90f661ea83d88307060c61e49d1955e2eca1d0c3a104450f3661e8a73079911862308c368f33274460e457d8afa30f2363c6d10f31124618c8490890b030436342fb85f6121213fc27f187927866818c32939b305c61b496f81c625ba4e1c1051819254e4a989c2938f267c5a1476197a22cc20f5c0bf03d50e06542876085230a441c041d783ae31020d6cb631531063e0d6818e83fb267c0fe42bb8576310a4d7cc05186926262068b568e3f1c7c4f6498785b2306a4becb9f18690fde1fb8c42929f291c621493f96f630f249ccbdd187924565908c3c91ff2f8c61e48fd8f662aca472c8811459238e56b8c4290e303ec561452589c21492095c12b187910d66218435099d207e5e7880285070a0c61e470585da1c12021c8710085088640f82209117222c54f42b7882a0ada46ec9a5157d18fe4d2863e822b003c08a48bb862216821cac3951fb122c616f8ba4914f007400c81ca8047008c00f81ca82b3056414e48998e1a130a415c0450bfd028602380c280e7028401580728387070c61b482983ca123c26844cb97c2132a14fc409053e0f840f182f08fab07945f084ce8c771f5431d41a5823e046c1d4413f834a04fa408cc4316da19ca3f0c25910be08fa3e9c5f913d51e8e18c829d14de277c320455592f615523b0ca97077d0e567ed83a307290e76466839c8eb3052c61b47578a2e102a3a5c9e90d051d0617586e08e732d8c55c46c78dc61b1a0e7ccb5125907060e081cf05ed1bb64cf8be88dbf179c4eb469f8e86041c35f466f8d0203d43464195986e12040ca466d90720a5a26bcc3710be1c2426b46638e2e1d2a328cb55187d18ee72e8c39186e39242958b6e8c5b093427081e3135d181e0f184e100e906f60f781bd05ed17f65f084ce85330a6c14c45a9950a122a1d3ca85074d168e7f28918819309544d74087810e03222afc08101910af615e8c4e885b230c59f842c85ff23d4513425b84b6261c17f450d9d3e3ae43ab44e582ae2a8a24eca9715120efa248c28b169512265338c3e8327047c12c80470e72064a242c31b09da399c5bb88e488d30f444a3444796822caa1f9ca7313dd05ee0ba817b0ac50f6653a83d104550a26367828887430c9c2724197832e30da1c0c8150b610d9e20c8b9086bf30f44d6863a86230f643f041d7881a22c20e8ca8917d5072e7388e7303ae30dc2958c3903a2072a111c31b09da399c5bb83290446239474b8eab06210c7624087de83e32f842f781f0854b29bc242829c84f716a4839426d912203e2131c1ab0e2100de175803684b71cc44c482fe846b2d444bf41fd91ea2e2203ec29716da01f20f4c881172505963118606806f00dc621415d959614d2086cc3504aa2e7a031c43b0ba1010e5a788fc806f010c61a8037187e272c031840d1881018e0f18c1b16821c5c42f806311021154620810d07d21454377838115b504363e387c5051622043be8c070af62b6a029c26d08a1010e021840d1881010e01b8c1b093a014c2fe83d50086310415b8b6d02ca04340f4815d0c7a17ac23b811f063a0e3c13141e998821c5c61f82a5172a306c24e8717187e2d442fe83d500c6123c5e48bcb05e2165451f836317c211dc157863d14de047c0fe85ef11020abc30f89df077a129454b825b144a1d8461d882903d107f611a84a504f6) (q (ReplayFast.packedGroup 6 0xedc47a86d08743277c2bc42fb85f60e82230c4611869135626a8c3c893f258c61c441d85ae127a0a8c1510839145e09785168c232f3445a4105820a1842242c0d5090917ee06c896e83d702f40f545e1934a17820f7c5e703dd17a62f487c70bf51c7e47c871e8ee72a2446d8a5a8eb3286c465848a8e471a5c06643cf8e462eb45f38379079d0c062da8b17060112fe5b184be8eaf1c84576459d9222167239ec99518711c8e01d815f05c228ca381c2c309d91a7e252851a8b3b15ec2ce45239d56148c56d416598160592323c80d14c916862f886970cb5163e1f583bc8a7314e461b4569806e1d622afcaf109990f0612583c08abb09444be4327864e2fda29bcc3507be031a299c2eb151908561ea82df0779047610a87728193032412a811d05420d6459b419793ce10dc0cb452982ea0604400409393be024a26acbd1161511c602380450a6911b65808c4288cf310c0f184d48887157c61a42818f66214c4284215954a25a20f7c5c9101a287c2b4417d986a15740be41e1a0d241ac57b88ad1ce239cc453872316a630dc3cd81b1838e30e20c9c1af03de12ca0bdc6ab0455042e59182df05e60bd423a81e105be230c175846708ea11c417a82f3160a2c4c5928b2318062fec621881116da042c2478bc905e213541b1837d175e0abc0b5817b12ea06c45fd810b17920bac16f8c0316462c4c582847118860bcc17a8b6d091e1354178837d175e0d8c157817b076e25d45f0892313a6283c2f6829d10ea179c62082151276064a10acb0516262c9459182d3096a20c4321863c836324a410a8bf10aa606c461a4215853a085414083b712f225dc5f080470bfe2814369879f0a6e2ad409887c716850a065db8c3483c30784449823b186a092c53c41b1808e17fa0c9c941142905ee5f088c312621a7c4e9829d0bda283a0b5c97b1699042e16f82eb08ce11d423882f505e62c6c5828b13164a2c8c0c982df12f60bcc17a8c4316da11c440888c308ce11d458d8b05164a2c8c5d7810b108605ec5d7897b18862db440888c317c21aac1b58361157205ac61a8ad106fa0ecc0c6829d16b60fbc1698a751276179c5f085a1141905ee267836306fa0abc355836b06c208ac0bd893912460a74169893b1129042e4618b1b160a1aac58d8b9105be0dac17a82f308e220446218b6d12f60d8455c8c3516462ebc5fd8c03118611d458d8b0516262c9408f810b17f6300c233847508da2c945918be10062179c50787ff100223b44d281310316223441d829d036216141698a071371042e267836306fa0abc205817b127208ac2998131141e248c14083b7021618f4620410b853a30e429488770215064e35f88c3039e30d40238c4316da110c1b185ff03260ecc08f87571881064e1d98647023e064c39e8b6f0b1d110e35f88c3039e30d4023893108460ecc3558b5b08860da43668be106c2268c1ab8a0f0bce1c0a5b7c63d18812d6e023855308852b460bd8a0e9373011c2214925921a26e41b6892514b5136620684d889e72dc4568851f09e5127e1ea894688a3127c2284b5789ce229c3d58aaa96ab0004433410d986a01fc0864b4b96a21bf229cc5390a752d0e0188bff076d1e2e16f8476883b10743c54963940633544b1464b986e02fc05d8b510aa6192a59dcc3716820bda59cc37d09a12cc62708b31187d2cde01f80cc96632cfc4bf8c3c80f7078403d45b18b0216c2590c3d505ae2a321c9c14707252c7661c8e5d0a562be258bc50d16f128be51784b2961f092c5c2449386221b62146c81f11060a32124c2610491123624684931899270e1578a6e89f313e41fe45178262145c0a04145882e05122e2c4e1187e27dc61e45c38b86171428f8f7e80230044620432986360ca2346c5ef0b632a44346429190b6172c5e889c2806325e44bb8291006216c2163c2c70e9a1562586c7450e0a2cea583c8cd11ee25a23bbc8f717a915661b585590eed23c64cf88f095f3399c5bb4af59312310229fc53f187d2bce20c8b2b081a3102577cc4306da12a2527cc3d093229d45274a2d987a267c24c4913922612aa310c0bf110e18845448a2c913f221c2f7889e95db2d8c5c04adb9d6e3b3256bcaed15e6313a561c4a5088d2afe7b8835516fd2aee5428712861f0c3c7ae44fd910e13f24cacb631329214643a88508e471eac39142239cbe30e461b8e4b04452ace4cf8ab31879070e2c380910a661e340e14ab9987a171c4618a73127e12c44d382f08b1f163c2cf88a4956726e433a4aa5824a25ca551c5ef15120872321c11f023614d231cc6430c72100254fc8810bde06aa541c48f130529e60f98c3694cb171c53242138426085c2478b989497211c4208b2a83a730dc5a0854f0c9507060e081c5189a074c17b491796b62cdc52546958d2a2a0c343453f8a66334c29f47518dae1d4204bc097122d088e0e3822288ab1c5c22a4995932a30e2490c923124214d2532c68f143e2e3a4c1cbe10b2912562a8899c88a72d44297444d881a1252078c0f1089a114c3b648f3853a1fdc38f4897912e30fa342c1770d0a04dc151453999b214e2139c96904e625c20c3c18705d212c2477ca91183120ae4158c3682f3200c0bc87fa917316040c3489f900a1f543fe483d87a21dba11ac553046900ce61b8a6500651fb601e836117620a8a3e9c5ef1512) (ReplayFast.packedGroup 6 0xab430f8c370dae21645e8871716821bec15384a5137903ce49580f2824b2f443d9899f14be197c09281fd101220ec115862712f2132414686e30dd103ce47b828f0c2231040798149140230dc5a888c30dae21645e88369054e0b04513838506c22d2c1ef8381008e24644d3837b06f20bd4527820509a50b063088c370dae2f4407988590b82192c4fb86c905390a3e30880f3029230dc36b88590c9602b41608b5111862f443d9899f14be197c14188090cce0bfc147880b051a1b8c3744149986e2d4436b885917a20f5416f87170df617041538149133e2a143564149932a24644d386ac81e723dc3088c410d6e02b44618b3f0736052407982f317cd0e6e52f81fd166618641cd46b7881a184435d8c370dae216446183d106da0e045e8899f14be197c35b86ac8d7703cc17a82f310211ab63258c3716a21c5c51084a5120e1cea234c2eb08d2310a308cc43188230f4206836d0ce903ce4f58c42815b310c6058c4101e602b40b58c3d006e30dc461863f13722f4444085ef05d6052c5828b23163627fc35586cf140210f430f89df06ae0a9447f83d911960ef41518a97026e1a2221ec11f07d60ee408a836282d72e5c62140ad85d62c841f480ad0a6610f41ef8c3d17a2269c4618b3f16462c6c0bd40f3988205ac54880f31882302c62189eb05ea0bcc50a40f3987a0ab45008611109220c46218bd1110217bc0a58b05186e03cc58d86d702260a9c4de4611988223dc621840d187a22043d98b3f0c22063c58d87608c232a442f78881187a1a2409b87b303f62f841c288ff134e108a09bc1370c2107ee2f78a910d7607ec1c286118df21afa156c8ef140105ae0b58c42842b1b540c7852e82d708546058b3f11ee2c4c58d82ad17a2230c085816b13d61aac4bb83610e860dac47f85c906fa1b7426a42ad855a302c61e89eb05e61ab2108c21115aa19140f742ad9882103461b88590dae2d445918b2516262c6c39f8a010df61d0c4ba861117a20ab439d4611986e184461e42a781f60a9a10acc411816265410a8a97188622c40a5837d160a30f461b8b2516362f4451088590dae1bec15389bc8c23184433948d18e521ba646d86e905391a362ba86910d191c5638a88d08f571e842a3463d9eba3dc41aa8ba885ff297c17f44d396da18f414b435f9eca2afa166d06920d61da422c80f884230a4426941cb987e0d7c61e88c317a2297c59f84a5059a05ea092cbfd0249021e3b587ab0395008655782108033008400f8019010e30d258ec72116c62dd21a8c3511429298e7b88bdb14c527b63a289ec8bef3d9c7bd85f686e30d541b84b179d82206c75f485390a6310a585cc3d06c22b6a531c355174d28064298c4284eb026c13a41cb9402072a429c1e310a518460fb883c824b298c308410f824a043c4934b0191960a8c573c18f0ec1096e5fd8c0304b528b64068bc4862f265c855831692ef078c4294935926a25145ba4023804603e243ac40d130d052e24b840d0295214e4bb8c409013297c516459390a621d440485929583106421a49ad8c9612942e0c5c115b6286c5e04977958226b4558897695b717044d2856295a322ac0fe4ac187ee30f24d6c9ad17a22e443678976935b0fdc61e497793ee26b20a5c14b12ed299e34d8686937b30fc61b871716821b5c53389bc92d330dc724876b12d113ce2798fb890ef399c43b4abd9082211c5944ab988120e32552c8cd0b050d4600b8015104e0d42550cb3f094a2caa546c14506c5014e27583ed00a5170e5ed85c28b131e842c4451f9eca147a4d6c57b0aad25765b58ace8a3f13b428f42cd987e2f444d682cd094a2f0a492c85d12b9225654289248f5322143d4480f912a41222e1cba7101e170a53ece9711591efe2ad87be8883267c22044e989d613a4626438d81160e324bfcc350a1e032c29b804712fd29e6537899c94cb1c9c59545238a463a5c2864a33891e0ffa50acc4316da0fda229c453187d194e04686530a6d28260b0879c89e33d9c2784a07911a220411c44d989d2137426c49f19512188c4e9c881069526e601b8705186d15762ae8c349347123c1ff446f8c1a11ba4cac2df17e925de240878a92df0a7c58e8e4a92d32eac5b447ff9cba1ffa28fcba70b86147c7bd4963888e30fa122c15504960912494c25910b208ea1cdcc3507a20e6a054cc3d059a1002053c0a9014d0a7e14f8b77154227c41944919952e0ef247cc265047122d606180cd0c1a1a5c0fc44c3899e30fc20c84c2823b2a1408e483d811620f2456cacf10020ff244ac91900063f8a42bc391005a215a449cdd910460ce243bcb770f2e0a4a439cb690f2e0c6a428c5e515cd1cee5a8873a862711e44c840f3862630da053c44b014e03ca421ca9113ad147628e803c9077230c52f893090033aac5b4429385262ddc55089f117551ffe3818e6715422c747258baa8b6716cc61e46d18aa612920d8c2c316d6392c29581b11c9116ce4618bd114fa2af2180c5b3060106ee38181ba8b873e5c560457990e6170a276c8731f01129e25385c286433b2c19043fd9d962822185c30b1d45002e185800a85c70b8c75143fb85c63a921a4c2e300150d161a483fa86370d241fe42c386923a8214fc31b06890a5618d84ec85270b0c1a240998132027c14f418387a2060a0e9c0bb03a50a3e149828f052a))))) (q (q (q (ReplayFast.packedGroup 6 0x22822f1c72116c61c7c39945cf893e1c4a2e1c801064117064d582a28b6b17dc7dc45b198722d8c386849e87bb0a8c2f2895907b9151e61b86d318721b943bc82f7111221e45a78b490a26283c56687ef0a8d16ae4c88261047d0f361b083cc8b1f230c5a888ae8b17298c18b413d988604f45d24569987a310c0f184e106da0ffc62045338c1a22142f2868f0b61142674b81e110322da43a684e689eb1b4c59d43719ee20dc2277d0550be9138e201848d08ed134e1f283bc899315fc0fb40318062207a1a0ceab1d6628ec1a088ac88db0a544b74037806e310a234cbdb05fd117e28484c488b3185c478444d8f82271a07bc0f7089d0d2e544834a887b14a4151430386060a8a1a4c349053d10be2f18a6687d741f4277439b987e2f44461839a866f30fc5578336851b138c14643cfa07e1d7a1cdcc3712a21b44473438d894a30fa1a2c8f70e9d0a361468344824b3dc409281ba8583121415141bb9f8a06ec3968997067e3ee4160438587a603f4463438196be222a1b7c41912c50da61da80d307050d7e50d83f885ff0d542e742c1a07e3f1482a8fcd054e265c54d85f506be0bfa001d05518822f6454d85f5051e0afc14484ef20ea41dc834906b0ed2417422c904900060b0201bc0370a090d7e82a8c4120ea41dc834906b0ed2417422c880e806f00dc61f4351910619821a4c79715f10bfe14782fe868b0a2415f40f385261e5c07943178ba21cb4293831685ff0bfc15f433595fe1afa17fc4ef05110b0e7b883550b990b067f18334855b23142f942a79fa63fa2152c3490b69002e00585b4851f42ac27a428da156117a144d0ab085d0a06046851084e70c4452283be8293052461e425b801e2dca10ac0d9054d084630c889483a702fc0e9420595b630f20fec38d187907ee05d80bd0c4107de30a871483cf06641a2415183ce0542082c0e5020907ae48881ea8377170c5314199853e0b0a0c2c24d1079042647b810905450596440860d0d1904f6170835082130dac36040f383762dda01bc037188603cc47d85b3120227aa079c03703ee310462185b306da2cfc4e582110dfe0b8416e8a14815b1aac315403781e606640fb863f030a02b45e88a01006e04244828a6f094a1b3c5c841098dda0f440a483110bde220431f87b311862cfc5e88c43133a19f4498816519f2268437784b1152e0fac3d8813d02120a2436484c715d105962f7888111862cfc1ec8a9f11862cfc1b783d913f227ec36487b1054903ce01b819903ee1bb431f818502ca02b43828c43140227ac1dd80f30bde2204376863f0f662cfc62183bd077605242c78a97134e0d8c30f816b055e155c252813716020a92079c9c306c500de056818502ca310462181fb03ee00dc60580f283f70fa438283b9028a0d8a0c2c1f70f66230c59f80ad02ca2f4462188fb030a1c9c39483570c7e1bb444084a515ce0f643828c410db205141b14185833207dc0b280ad0e0a31040fd86ed05ce23ec4618b3f17a20c441e883ad0cfa24c40a481fd101600f41ec8361045a268425887db0fba2ba4558825b030907f633e85ef11021ecc4618b3f17a2310c1ad82150c56106423641fb83ee1bb40b280ad0e0a310462186d9028a0d8a0ccc1650332188c12888810bde2a244d788530cdd066605682d7188605943828c41028a0d92056c0ad03ee00dc4fb8bd102ca18fc44085ef15220c641288b3f118623dc0cc8b2b15422d7c5ac8ab10c3e15ec0c28491050219bc42e8047019616ac28980c5011a0c4425840f393ee2b4432f8ab103f502b654885ef110207dc31f87b31402337c4fb8bd1015a2a443d98a0117f607dc4fb8bd102ca0f5402280f302ca302c1e78c4281e730640b5883113be1b3c36482551026023c4f486a7040a1f92056cb3f11ee02b40b281fd188502b660c816b02b220c409b86cf01e602b2102c63b160d07f60f18bac83f724346058b3f14ca234426241f7988630f462081e307ed05ae2f7868882cb30dc42c8b410dae1c5c37d816b17a20a9c0b289bd17a230dc5a088590dae1c5c37d89ac82d730f40b2cc4302d630dc0b28b9682d730dc0b584191682216436b87170df607dc5e882a7137907de621816b083230f41e8836d03f6310c6208c37187a0db438b89e303ee268a0fdcc3d186e2d0436b8ab9076507de0fb883c83d30c441ea8234830b277c0f4416b82d618fc61b885916821b5c38b86fb17a20a9c4fb8a010f4602b65488ab10d920a8c46088cd15d208b40568cf512d505ae6218c3d06da19d2092cf5d06bd03ce2e485e50fca061434440ad952225c201bcc410f6618445e880f3118602b444082eb188600dc59f82150c7e26e4376816b140204944ff86cf029229bc50086ed110217bc5e8812513fe1b3c21e861f13be0d5c2c583d911960ef41518a97026e1a0a0a4ca1f0b9223fc26a89a7092504964408aaf1562277c1f5858f0dde060a01bc037186e21d462040ad988218440798569006e30dc0568c43089a1034175879d0f1a11a41f488c317a21ecc47b81250a661bbc1ec836f1736220436a818f13b903ce0568611188603cc548863f110217bc5e887b318820524461814b167e23dc5008683026e07ec44087b30daa063c4e88ae883f70e140fd8699145a2f845ef8bd70262075c469897104e60edc26689248293184462180f30c7e) (q (ReplayFast.packedGroup 6 0x3a7c00b871711ba27dc017884f108e0c4c72f8329054a217c23081e31fde310424a83ff0a2a40fc24784dd09be0fa41f683e51d56092c759907d02fa370c724829f1d2e3a7c7598e5f06522d0461a859d0982129436681c11ce2089c5b488c914b905f60be82ff0ad2303a0becfaf06660b0c21d8c3d0a423f147d79055186a298c18b8a7302fa206202dcb410e2e30d442f8c43188212541bc837b10fa074c14e82af0d9a0d8c413853500b615842a141d38552074c308836286272134252825b88ca0a72017cc3f186a30f44e588dd002e310c620849503c600bc16f82bb1606092c61c865f16c61324302402f988630d461e801703c6237438b885f1882146c514802f0d3e1064145892b055207ac0e981f716ea047c3698acb158e24d44ad8961022a0d842c18363054617f436f424b85be10340f18265092e28244e2805306250536206831c805f30e432f8b1c802f30f43338c37002e30d46208c4303c6092c1c983c1029e05340188c3909f630fc24a82d7174600bc1ff899f091e2d8c61e865d0c6616fc3994017987a30fc4fb8c431882125461a88dd13960c644958c3900622d8c16b802f055e005c20b814f053a096c2bf85168ccf30d42d98c3e8c7330f41b08bd1135618e43f6402f805e0d8c37043f396c627dc56f435198060d421e4c357111e2e2a1cecb630b022a441ce42db986a208c6ec8dc306e21dac46183f300ed04f616b83c9027901de47b8076824b3a5c61c8dc3052a397c1a48e9f1bb2049416d44c193ee1302309ca61150a24343098a5a88b32a1422c4627986e21a4313445f9682117a330c3f50ea1164658f85908cbf242c488887f131a254c01840f381e611b218ec2d90639077e208812f03be2f1a315ced520d241ac57b88d709ce3aac28444699ee211a2313c71912d90d4654783508bf717ec39b44959886078c24a4619976a0c1a1d1c3a3123503564758c0b0ab203544758c0b0c32156405f87728a13397c61c8c351046142216dca7d038e0b6a232c6e708c9162656b8588892b12546214621986e1b341c7461787fe3102056c13301590f763e1898c81f7036407d83dc8c2b179c40688ec8c23047c08a45f3956229922f1c71d11d6197437445d187ee31022acc31911c9125661f8c41092a30d42e88c3d167e230c5f888f714e623744fb829d0d92156449f855506fa28ca2e8cc4107ed06be0d78bba8aab30f450f85548b57206c3ad44958b5617440a38c4107ee092c5d18155029a30d461e8a73187e230c1ff848f0be6178c24a45f3987e30e425f45e3934a2ef22e8c3c10b5512565398aaf15620a7453784948b5730fc61b8c350b5630f42c745ab98820fda1c3c837070d15a64538aaa8aab171c258431b9d2e3924755831b186e2d5c18643cd879a30f22a3c37906f621f447c421198160842284cdc31bb2049443944b78c1a12da27ac6910f9912de440868a87c715d42aa4087852a3a5c1718e49053e143474f8c3705fe303c043890303cd0f0e82a8a9a8337092c0a3819a80c3051c16b80610efd0b6e74b8e49053e3a7c61b81e705b628ec41b8e97115a28ec1c3c74d010d0bfe74b82fe8683092c1c942ff959e170a025c04b032108e60f183f6827b0f8c1de41259b86224c61a40a99d2e11b474f8e5d187230dc7258329068100c661c8c3500622e7203bc36b13dd00c60548c43187e00c427d8569186a01dc530899f020a30dc2d88c4318723104206858f03c60fdc16f813d06f60de443383c3070d01de0188c43015213ec61b85b103c630fc61c8c41057610347b88dc3052a3a5c171846d0a1a3b545bc8e9f1cba3924194852b115a2f6c18082c305fe30d42b4858f0a423fbc45882df1f5e3f145818a630ba21cb44cb833f20aa01dc62184fb1c920ca474b81e31d562da416f8b031f8a22c47d78fef057610342908ed506fa1bbc59c85fd0ee240fc1f684df153613bc0929075051a41c482e904912363f347dc85f709ce23242f786f480ef04f41bd837910ce28e411c8077049e09ac2198610870f26ec163cae3054504f661c8c370b621c342fe877110da1c4c3c28546824b12dc2d588c6815330fc6e182951d2e0b8c236850d00623b545bc83011886078c2b48e9f1cba30e461a8c41015215a40188c3f186a310c61c8b6303c6092c11d8725024a2bb46008bf9020a24344cf8a6118820fdc5d186a907fe223424789f311661b94183878f0f22144c09540a9986e392429585b116821c3419488ad027a2984576890f035a2fe460084a5156216fc1fb80a9143228741b08bb509e904f62908fc51ee22f6c16182ff0ba230dc2c78c4120fa3fbc09e8faf14c641540dd85f71d56142481f8316824b3a5c6e1846d1d3e30d42b48c4300623aac75981e3049630fc7e28c4120fa148414a82e31daa0c042868b7905863fbc1fb8ba31f5e10ec2e88125188600c40f180eb0d51049628a83b9077e23ec1888b3f058e28ec0924031986a15a461f8387006230e2240c8f7163900c646e887f14e61c7c5b1872113ee0b3c398890911e62fec60186e700610e1e61c8481187e30d42b488dd13ee30dc384885f070e1b344794481988630d42b489cb04ae178c16f8481187231042068b9d0be60aec0aa8b0304921846246878a8be7078c62145e3986a30e461f856911ba178a2f2ce9703c22da452e874d106e) (ReplayFast.packedGroup 6 0xf04621402f887217d40dd802f057d001e61f8c3500ee30dc61e80070c12010a003cc35002e01dc61b8003187a001a021c9f703cd001e0218b410bde0e044fb8a9109ea079c4d289d91442021c3fa8bd70fd61a543be8b190f4e1eb4003896712921622043ca910bde019450886b110f61f9c3f98a190a261b4c56b87aa80ef01dc61c81470bde310c1e080031886310424a8c350c1a0182032c5ef0efa257c4214061987201840a2836303c60ffc26e8257028e128c4408515027a176454b83e704be0ac403281c5068e120c25c81b7085210c42674077986a30f430789c6807b1cb44cb82ca805f0a241e7828e8007310c017836d000631042068674805f005c61a8b9d1882000c61c8c3d1886103400b8495186a052c61b81610b3a30fc0f189f7005e172c36b886900ee2c9c5e886470fca00f41be85bd010d00f654885ef0bfa0ffc37a8207007a090c4468780805f000c61c8c4303c60584503802e810f1294312402f987a310400184951872310c0a58c37186a30fc2908faf1f8a005c11e8063207e103416f8a0902fa3fbc29388231bb2370c74b8087152217bc0f1829501e60fec72481991cbe3dc482a877d0f023aac2848321037a260c2fe848f06fa0d7c4648a5d14c61cb44cb8a9b0bea00bc4fb859d11ba242433b84a5090a1302017ced506360b6c5b38501067600bc2d18fcd09e62b941878f86837b30d461e85ef108624ec4a589ee82fb2a4461b8651187a30d43078105121a29844cf84f511e205f45928b1b0da606f45124003986a005c5ce800285f7177439681bb132e0afc165ca9b058f0a3414442a79f9a0a9c4cb8a9b09de06ec15f8289051a0a3c45083a30ebd0b0617d83271ece0b2a14fc295069211b2148c7ff0e0621da147d07707d50a3683a83ea84f73d9c27641bba0fa0a3a0ccc199073d02860508c3482c72fe40b141b190fe2fba0cdc19b186d0596206836e81ab21cc27c400998020022029c4a100a5021e0798e5f067206c406a8c38800730fc6208c43000630d40f183f70b6501de30688ef0af617bc440869506a230f431f87b302ca216c2e58a9113ee2f4414885570ab219dc1b086cf17f6233446089ab0fca12c41be851d0c7629ec4e789728007310c0018c4103c60fda001c017047a30fc6e18dd9186a208c61e8faf13ee10ec001812504463b542ce84b711ba0a743648076800730d400b8003187a30fc7d78fef1b860a546ec882301e60fec72f833903620e7c61c905503763b540b284b7010e298c13d41bb986a005c0018c3d187e14847d78fef1b860a546ec882301e60fec72f833903620e7c83e8f7120aa2de453185d31f8a06ec2fb827b051a40fc18b423d9d2e370c14a8dd9186a208c07983fb1cbe0ce40d8839f18720a9411e824b1daa059425b8086851b30fc74b8017188241a483584570c5509ee7e2852120fa059425b8819207e0c5a125c333058508f618082c2810f0bfc45381c71556021a001cc3f1886078c00183f71881079e2ce84a508bd0356567879703cd000e0018c35187a29844868c391886035412580308007310c00b8c350c1e2a2c61e8faf09ea370c14a8dd9104603cc1fd8e5f067206c41cf8c3920fa3dc474b823d18163b540928b7906020b0c53184690a42174c1258c371c923f140ff872d162e1dac755831b06e217dc7dd85030a020cf419f80028497051c1e0423d986a183c545890d11e230f2004cb6100110476542872b023a0a8c4678b270c29085627083fe83a71384587837507fd058e5348b3d0a61005e00b8c431882078c1fb403191d630f44cf8a61186e21a42e58bd10c4e2d0401889ab094a21c4593829d0d960b02018cc3d17a224da017d0552096417483b827b0519000e81f8002802f30fc61a801702c616c40178c4303c630e45b181d30e1a2d046208215186a005c0b185b1005e310c0f18c3916c6074c0ff849506fa14541f485b30061085611e837906f62c3c10a803110d218e439f423d986a07fc61c8c3d092a14541ff8a9707d2123c389803113022f7c5eb88690c7229dc5368660842b30d461c8c3d092a0fa416b8ad9130205f45e48bcb14422a3c540896507ea16420ffcc3d14c204144cf817c83a730e438686d311c21e1444686a9167505f61638c3c82c700bc62181e3187a0d047248dc302c612542a38515188241547d78ed51f8a14843ca907d053e0a541fd859b1fde0fa41f68247049e0f944638f7103c60ffc81f820703fe3aac2918e9706aa3afc5bc8e9f06021734759843b1476162a0b1c17d005e099461a8017188608f40b181e30fc20d046008bf9187a267c61a8a611682310c0f18c410a8e29641ff8461091e260436981bd080e2cec29e854f0f3e1e8455885b882fb00bc1328c35187a005c621823d02c6078c2cd8247049e370c14a83411c920a7c1fd879520fa27dc2908fc516823b547d7905518821254262854708322ac41ff8423207e081c0ff8eab0a4613ac74b8ebf16f23a7c1808eb3147615e421d805b1fde14541f483e514c6231c18b405b921a184c22c88da805f30fc0178c35187a237400b871713ee213c4238313187200bc423884f1886078c61e89f7002e2d0461a88dd0e2e217c620892b08c2016c1ff817d091e172c36b896d042a1f942528a2e82fb370c14a8c43186a30f44e5892b1c920a7c1fd8e970a1a))) (q (ReplayFast.packedGroup 6 0x30f44fb8125023a23dc01b8c3911fe04ec03480fa82fb00dc2d98c39187a230c247803304a21d4c2c08a9101f6061c34e820b0a6d053e61e8c3916c6230c5e8898d0f6a15fc4ba836b0b321fb4359821f03ea2f7c5eb8a71076d052e51d802e824b310c446837e823b0474528803711ee30e45b1814b16ea30fa08ecc43006e30e45b18af5029e00dc47b8a8503a630e45b1811d029e00dc0be88f7150a074c6218c3916c600cc12881e510521f542838825047e054c09287d5150a30e45b18001164e26146208239044d049614b81a3187a049448a8a5f0dca26144038b270be222dc3798544823b04745f08422834700dc61c83d10592034461f85e30885047661c86a1150a185408e414b8066052c621414f988622341bf40fb91ee30e45b184af0e7101961b089fd022500ce61b8033006e30e43c28065168e0c142a980fb0dca202c443881e81f730fc3db87d7164e12943e14065986e2d1c1914033840a30f401b8c39186e2d1c07d8361029e310c0328c3f0e3a1b5c0a488c317a22e44019852f1616129410c8aeb15e208b4537839b0aa607a449988650db213341be8bdf0345053e1028c3d006e30e461b870d133e053c61f42158c3a296448942059886310411c41ef83f626dc4d9898d187d019662181e3006e30e461b8b630e1a127c0f78c3d06c201944948205187d081e08283d5153a0ef41be8a971441081661e8c370e1a1c745e889f70e7e081435a41ef9886078c6208c4306da08520becc3916c628ac08b406591ee30fc621817d186e00dc36b8bd100ca0df461c870d16c6127c1b088870b0217bc54886b10e7a195432683f917be2f5c3f887f903de1724103886b0fc9019601b8c39186e2d8c0328c4302fa06f461b8b41006e30e43868b63093e221c2c08a91160e19343f6864713d209344bf81e3084d00be7d78b7906660b0c0318a630e5a265c19f8b6909ce40fc017417d9886310411c8c3c80cb00dc61c8c370e1a2d8c0b48167093e310c1b188f708ea11cc03281691886059c23a8365006e30e461b870d16c6127c1b184730476059c0b48c4306c631040be423b987a07040f185fc80cb2d1c11d8037187230dc3868b63093e0d8c032817d1881019661e80650996070211dc9eb077630f4188851906c2135461f42278c2a20a448a421f987a172450f84b0843b011c1b08a4e822f1abc5d0858114ae0e9a07fcc3718721d4c44385810bde2a4408b8655141e1c1c10e8a19143a1e2437c849f16ca081c07f82870935081e34d830283cf023432780a0829f1b5c61e8b5114be230c09e857c823b261408e408185aa011412883db029e054c474834f01020b242d080cc83a730e45b189f319aa1af20e2c0810592034406641c1950a2b72074cc390f12228a00bc417002d01965a380fb024900be7d78b7914c630f403282a701d20364134802e824b049461e41bd8832226461f41b79756021a09ec13d186d066662181e302fa0dcc0e940438a3e010a0becc4309c2078c1ff40438e5a265c54d85f503760afc144828d051e07843af891b16d2010a0a5c1e30b4d04f62ad821e824b297c2204061864e018208bcc39110e1de207dc7bf186d03ce0f1823a80470ce401140d59bb239245d58969004737645b4802301a9010e273804280170c2c005408792ba20041fe4077891e1552017cf7104960d540174035806a30e2034c57f164d01967b885b480c3246c021c4f109e63f32018c0e901f5005e0a781168007310c6208239186a005c0018b9c800f12940184003988201846218007081a30f4001849503c6238c16c8c39148e05845048043048211f423c813d1899018661a8017173a31046218239002e001c24a80031882310c2068c39130e0b645048c3f02f9001e6208c430472001a021c26709d60f9c22840319212096a003cc35002e001c5ce402f80c600ba003cc3f1872310c021806103c6001c018859b04b2093c1238003092a30d409e860b0c1212946658c3d186e310c0f182d70bde2d0461c8c4113ee130416882af0d9a0bdc29a86fb0966064c31485610c5e09f41b0899308020d8c37783ff07ce123c26e81c1089e089c1518549103a205457d87af04ee2bf2018cc43187a000c0218c371c9214847e280611daa078c0038c4100ca40fc20a8c390b36091c034837b006101a661e801704b229fc7f78dc3052a30d44118dd901e60fec0cc82a516f20ccc24a82d71cbe30e47d7834d1886415462083ff10da145436c84dd040e107c1f3898f024a20640348579061a018c13d8527174e0bea032c043186e310c0f1806506f60de40184065986a30f42f780030bfa210c49e894d13dd00c60308c3910fa30f400b8c35008630dc62181e3000628fc4aa894913dd001e61e85211f8a3ebc6e18295186a005c4118dd901e60fec0218e4903320a940308ed516f20ccc01881250af2018c74b860f186e298420f800714a229340018e5f092a0d3482a810509ea23241a1903f04fe0c3413d8ba70e5a0cac2ee81bb057e0a241468a9b067a3f345728eab058101860038c35002e000c61e8c0300c9010e61c8c4300ee125461a8c431872001c02185ef00063104306806080ef051c1e0402f84f62e9c3968997067e2d9c5728fcd123600ba032c60d0bde220434a88dd03f20194477869317ae25544b3886313a22cba021cc0b028e) (q (ReplayFast.packedGroup 6 0x30e42db836d187a0df40bd877902922a0c115417b987230dc55a811b0262145c4f38307128224ec3c98ab6829f035c2ed8265187222341b68c3d06fa078c1f4866b16c614b40a782cf187d053e4ba8943127a25242458a1f0969049632780ca81f7079c491840081af078c2db85db04ca00a462083ad11f60dec007860102320abc61c888d06da30f41be824d01ae0bac16b866b16c630fc4fb8b1d00be230c59f8909053a213c00b85ed0a2225ec0f386be81af16dc2ed826518721c841b68c3d187e0df42db802918820dec007860111f60eb402e82df1186176c1328c39111a035c2bb897b0dee1d0c61b8aff02a21afc0988129060d035e1bd802918820db461f837d0b6e23ec2ed826518722d8c035cc3d1186003c30081e302320abc2ed826518722234126805f13ee005e14e89090bda1d5400b405f83c615fc28b8ab5081630dc08f86411066192a00bcc3d06c217b45078983091e126449c801680bb00240f18119055e176c1328c39111a093458e866b16c627cc4fb8847109e20d4511836100ba283c4c1805f026201ac28b881f0afe0a741e48281005a088410b405f93ee0abc55a840b186e047c1048b410752028426483c880bb0abc2f385ed05460a74002857f15c20d6428b8047156a204c2648c368053310447b83630552176c1328c39111a16dc1bd837d06da078c126805d0e8a17e40148b630cd61d9c02f8a23157a1f1c1c6405f931230f41b080e7054622f4527848f1306283c2f68733187d01760928c370bb60d8c06b8b4704ca30e40f1866b11ee0aa444685b706da30f41bd837d06f22d8c24f877913120d840a78c390cd61de45b1849f05520db461e837d0b0a017402f80fb02921b9c4c1848f0b8a24e414e414f91aa011c35f836b0bce283c4c1848f0b8a30fc49c800681cf179c5078983091e30fc49c873281af16dc1ea803b168a035c073881304220ef2092c5db04ca30e40f1866b06c623dc446836d187a0df43dd87b90072161406b8b63095e27cc1b08c3d049a076c07d8125011a171c065414986c21c4c5078a9719de179c29685fa827721f45c64125987a08342b3411d82ce003c0098486802b0a4c61c8e5d0a5606da006c01511020032083c377187903d617a82f308ea2df2079cc3d14be023a076cc41092e104444d40879bb23a5c0438a3b06722c5c13640ad9d2e303c1c385c2811f30fc461817a809730dc12a803f0096204a03dc08501da031a034c3d1018d0036126800d00f601fc2f888b4807b30f41e881fc806f00f415f4033987230dc3848e491cba0ca46e28a1709ae14cc2e040198bba1cb40dd899705960afa00bcc3d06c20a8c2b1800506b2194a004cc411886005c1b68c3d00121bb401b8c3917ca0df40348033187e2f44079808f029a2e5400c408f80660944621801706fa0db401b8c3900122f9461e8c3f17a22cfc46188ff01e618fc047853f0e3a29bc07a83b3023e25441bc837b11d2049439080ad14e2041c0238039125a13fc1b18601114a1c6a083c0e50b6630f44618b3f17a230e43328a4f170e27a451a879b0b26237a07acc3d06c20a8c2b18a4f045a079c02286be811f30f4461872115622abc2528a6f13be0e842b6821c8033310c00b836d187a230c59f80090c7e0df4092803304a200dc61c8045011e293c3388361123a0064427861f095500662b98331023a19fa00bc06900321b641ea8017187a30fc59f8bd1092600dc61c800902922f9438e80f306ae33e448284d50cf60a8c3f187ca8033002400b8c3d024a00dc61c8721020e00ca00bcc4100d2310c5cb8901001200dc61c88fd0f66302c1e887210066094461f8b3f0e3a2bcc07a8a4114a604ec36d82ed05ce10d45f08be511b607bc30a854d003228c41518005117e0a845998017056504ee0348c43172e0f4401b8c39128e07ba07ac069187e310407a82ed05ce285207ac06918862e5c4808009181600dc61c8721167e2bcc1e881250f92251c54b89f117ca188c1d580f50bf9049601b8c3910fe002208ec6a3135d02063d88a788013310c0f1811d188600cc1288ba3024a310c0198251174608fc28385a7023a30fc5e88069006e30e41e88b9714be24044618b3f166631041ff838b0712030c15b88eb0ae207140fd80810011049661f8bd1006e30e42f78c41024a1b5440586e506ce227a092c069006600dc61c866b0362041c36c83d5187e05242498b3f11861c745e88c4301e6269467c8a6f096219f405682a308321f2c26787d90fba0d6a083cc3f0b662cfc4618bd104a200dc61c899f14be24043198b33011a023c2ae83d91532072c36a86e5020e1cd4297411d806630f40cc8c4081eb078c6214081987e2cfc25283dc8013310c1b68c3f134600dc61c8033036219ac59f8069172e240400483d103f607bc040849d042a07c41a583ab086a2b045eb82c5122e29145fc842f112d03ce01b8c390e3a060a034c037187201a45f288f7006e30e4034872116c603cc3d9887f13e630fc61e89f717a22c2c0a740f3988608e46204069806e30e4019825100d21c940798c4280d3310c019806906f60de40f1857080d3310c01b8c3916c62bd462181e3187e1344247803304a219d40928c3d11ee00dc61c876716c61c742d988c302fa01a44d2835707e61ed42bf86e512ea03ec3f6821f01ea082c29b40698cea) (ReplayFast.packedGroup 6 0x310410483fe80671c9438485b6805329cc29b401f87aa093409d882705322a7415089cb0081006e07880c6802f230c5a383af120222a43b78a98801f2404079400786f20dec007886711d230dc0038b4702ae21f461c836d187a0df40f1824d16c60d143f488f7083227d44708361002e039c2f3857f0aa6283c32a859913062f7c5eb8787099a2cc200bcc3d068a0d8447b8b4702120dac46688bd0d7e160c0238a4f158a30fa003c3d5001e0dec003807308320de44748c3710ce30fc5a0887d187206b41de8a9716c606f40ab84c506da30f41be89f511c2127c10383610e260a8c245894b02821b9c3fc813305160dfc42785e0800f31041ea800f06f20dec4748c3702ae21f461c886706da30f41be824d0052001c00d837f111a30fc5a0801f091e2d8c0d6890d15da041424f8779002e29640ff8353054602842dd8ae10949007e00d837f111a001c007837906f623a461b815710fa0db461e837d03c6260c02e401b800e0de41bd800f10ce302c43e8c39187e1d5a003c02900123a5c1bc837b001e21f472e830b11d239241728c39186e14ac57c850d0016219c1b68c3d0a423f147d7837d03c609347f78b2116c6001c15c801b003e224403a8c3f07a6123c81f80a700662574056824b00c6149c755905516d2177452e81bb14c600da053c37906f6003c4748c3710ce055c43e8c3916422d8c24f8fef07aa002474b8e5d1c9214ac1b68c3d0a423f141be824d1daa3aac82a83cd0231001e014837906f6003c43e8c3910ce2c845b18fef07aa23a461b81570a563974724836d187a14847e2837d0012078c1268e97014e0524053802906f20dec007887d10ce23a40ab836d187e0f5461c8c37187a09344fb80d7000d052676a837f111a3aac50188e1026623ec41382af00da083c61f848f0b8a0a7482a81190e1626ac31b88b282670f5409940d796c6244406b884f16e9035e488857f0992028416940a786f20dec007887d1872219c5b188e9186e055c1b68c3d029200a41bc837b001e21f461c886716422d8c7f783d511d230dc0ab852b1cba39241b68c3d0a423f141be800903c6093474b814b00520de41bd800f10fa30e44338b6307aa23a461b815706da30f41be824d01ae002412681e306f20dec1b68c3d001e00a405384bb09be21f461c8b6307aa23a461b815706fa2a5c1f68c3f1682053c46e8c3c829f19b441780a100e203c44d482ef11a6127c55b40d7877a30fc47d8b75107e211c42788350bda280c2f089d913760a8c48f80d682973b541bf888d1d56280c47085ed06c2283c4c19055091e30fc5a08119135622cc2ea86590cae05720a4c149187e146c44c883f108e213c41a88fb140617844dd8207054505261bc837b001e21f461c886716c60f544748c3706fe30fc44c88fb026703ac1de411985ca2be4362830b0a1a002c6e2802d06522aac0a540d7800a103a053c20f00da23743364029811a0de41bd800f10fa23a461c8c3702ae0db461e837d03c600a447d82d716c6029c1bd802905ae209c15788fb001e0de41bd887d10ce0234474815706da0df45488c3916c630dc61e8c3f13ee2dd4423883f17f6213c6018835140626ec1b0840114421c0438982a30b4a2f5c14e857f0f6a166411983f4814f0dfc4468a030ef20d840538983091e158a053cc3d18722d8c3b1402986f20dec007887d11d230dc0ab836d06fa029c1bf8029091e30e45b1808d187a21fc3bc849f06c2158a014c37906f6003c43e8c3910ce078c4748c3707aa029c1bf802916c62a5c0ab836d187a0df42ca8be110fe1de42e74029811a30e443f815706da0df40148b41187d029e007837906f623a461b815710ce21f41b6837d03c62234075808d07aa00a45a08c3e80bb30e45b18779093e2aea014cc39187a0ef45b18779093e005c0e08a8306a5005e5228a431659003e014837b001e3104300805d156a30dc0f1840b0bb6099461c85b7002e1c841ea80d7023209ac130888d06da30f41be824d16c6081c3bc849f05460d8415a85e7141e2f844c184df0412103c05382ef11a6122c2d489b0823b0f54126811c814f112c1f280a6823b106c23880cc80bb005c1ea80d706f600a40078c410c02176c13582610b6e0db461e81e3023a04c42ed8265187216dc00b872107aa035c446805d152e0ef4542405d80ba0c1a08ecc371056011412b8483129e1db462688131606272a02ec37b0052003c62086010bb6099461c85b7002e1c841ea80d7055e09ac130836d187a0df40f187890f0a0d842458b63040e1c4c46785170eea260c2bf895f1296253c26f829d121230fc2ef805d1156134c24684330239005e51b824d06da30f40148c4106f6003c30081490bb6099461c80d716c6053c44685b706fa078c0998a7514e614b45388a6b152e036c0638017091e082452a840b143e2874098866b06a218643bb401786da30f40148c4106f6003c3008149026629d453985db01ae14b406d8813008e0df454b8a2104ca30e444685b703c6260c00b811f0236069429c8c37149206243ba401783c60dec014800f188218041b68c3d0292176c1328c3916c616dc1be840b187e1c8408c82af04ca30e44468c3d049a145c2bf857513ee005a0a4c8c3187d04ce2ed8265187200a462080d716c6053c44685b703c623dc390813312620fbc1bd800f0c02)))) (q (q (ReplayFast.packedGroup 6 0x152c4848ac30bda23644ea8a0e8053302c3e885f308322abc4558ab3102d007647b8007187e00cc005801d03c600a413285db02b614144958c370e2e30fc5a0800b000e09341a289f7153a145441382ab00fe0ed4069850f023a07ac22e4029987219ac3618b630e1e017c5ba401f987a00f4270862d07a2022c30384090722047c02c80a30192103c1ac8c3706ee2d0447b898b071e073c32c85b702ae248200ec41d092619f200dc033000e30fc005801b083a23dc0f18c390cd62bb45b1857700be2efa00dc8f70f9d002e019903f187e001c00481e3049a3a5c01b8c391cbe141449582650616002c61b8e490bb62d0438b815b00363d7447b88c303e6371414f83290a1a0c9402d8c41000e002401b8c390a0a00cc6058bf31fde20d400d8f5d1d2e397c005830b125630dc61f88f703e6371414f850d064a392419488c304ca176c0af815b0e2e2d0481f81e3049a0ffc0298239091e137c7d789cd04d2007c61f88c316820aac03f83b5005208ac4f08235003a2e4200fc601099e3f1475586c5015a007c253806320aa149c2ee81bb057e0a241468a9b132e1cb402a863c80b7008433185f30832310482a867309a2133c1788fc500a63ebc26f8eab0a421b1405684a700c6016c41d8a99156622ac52f8283025622a413c876f07b2296c11b89cd150e281202dcc3904ca3fbc5f98527003e17740dd82bf05120a3454d89970e5a18f424986e113c20aac3a240558e8a1b8200fcc3920d241ac40c88c716a610c42158457056a072402a401d8d9a0d5a00dc037187209942ed815f02b614144958c370e2e30fc5a0800703c609341ea8c41003604c4096801f00be302c42383bf153a207c16e882700fa01fc1da840f01a6007408e82211041007e019800700ba310401b8c39003604b413285db033a04c461f892b186e2d04282871703c60ffc26e84df00a609741ea815b133623dc0af824d02ca133c2fe8431003e0b74413807d055601fc1da8ac3081e17c4002845b13ae16ac4ad882103ee0474061876d05fa0be425c401f8066001c47b8505125630dc38b8165187e28a413285db02b627dc1ea81e3049a0f145fa805b00f60da400f401b800e30fc0198037187224ac61b85050e2e078c02e8c4107fe137426f805304ba0f5413285db02b6266c4fb88f7049a006c1ea8c3904ca176c0ad8505125630dc38b8c3f1682001c0f1824d181620d45f983bf153a209c03f83b501be034c0d980cd023a011c41080970b19006e5148165099e2f8403487171882059412e82ab00fe0ed456185f113ae234c4ad844503ee006a034c82717ea016c0e0807b0572007a02ec00707aa00dc61c82650bb6056c4cd8c3f006624ac61b8b410a0a1c5c47b81e3049a2dd45c184c300be211c1df8a9d18822f84413807f076a17c4069835b0dea04742d58820806f017401b405f911a20fc1bf405d8066078c3358c3f000e2cfc4618c4107fe123c4fa86e5072e06bc1838505125620d44dd404194be124a014c27301a600a201bc361187e230c01981e30cd6001c47b8c41006e0ffc2478809167e010420c8ab1099e2f845b1839700ba22ec24982730e260d5c3da892315c2213c075837e80bb00cc61f8b3f03c619ac1b0800711ee31041ff848f0082230c01b8397083227d42678be1156209342588499011a0d5c2bf805d0e721554294897f108e03741bf405d86c2107435c82cf02ea250c49e8a0c808330fc01981e30cd612fa01bc1e307ed00ce034805f187e00dc461805d00822d4400481cd187200cc00381e3049a163c03583b907762a5c1ef83ef008e156c2a98073091e0ffc6204073987e230c5a88c39188210342678be113ea1de43898361134a0d5c25886e70d9a063404683070a5e05e440180cb0f0e0c2414280ef0bae0884235406b80be30fc01b804116a2073461c8033000e078c52f88f50cf6310420684cf17c227d43bc81c080d3017c02e8037187e01045a889eb030a23d454c405f80ba00dc61f804116a2001c004824d187a00f427083d10116181c4f584090722136c051835900d101760208007006e23ec61f8b51049a310402e823900fe0ed461e858f12fe034407a405d839a30e40208033000e0bcc4fa877905ea23ec01b8c3f16a2078c2fc840513320abc408848f187a230c02e81e3000e0bd417988671882073461c8041006627d43bc856b17c210144088c3d187e23ec01b88c30dee16dc2fc82af11761c4c1ab8b6300bd0176115823506ad010662081e3186e091413581550492001c206804117e61364201806b091a11dc17982f511f6001c61b804117e610340f1824504d622340aa8249039a30e461f824d09a2133c15d823909be13a42018c3d118619ac59f89f716c6042c5698ab100ba0f7c59985ff03ba0a5c3de859880d7137c1eb825280bb001c020874103c605542068245039a30e43358c3f047230f40858b6315a62ac447d876717a60efc07083b50bf201ac02f8356808310340f18037187e001c126804107622acc2688239091e30f43198a5f03ce10b2020c1e3000e09141358155049201741e5804080bb078c122826b02aa092400383c507ca010620684d10576137c2714037800e078c12683d505be0f1401b81e3000e073461c8c41081a17f44ca8ab313ea1c3411c805d187900de61b8155048a011444e80db019a) (q (ReplayFast.packedGroup 6 0x1f045f0899f09ee17bc0e88011069602640f88c1f0f3100be0058b41035900ae014800307aa002c00485051cba16dc76a824d1d2e001c6ec82d700560b7401b8c371c9200545d580330036002c001800903c6141461c866b000e0dfc4468aa70e7a06a41ca82690a562d8c75f80251d2e376438182e30ffe143476a82a5055e30fc82a8fc51d56045c7f7802e8067209c0b683b502e6013404d80948053000c1ea8025001600240f18505187219ac1bf85b71daa006c1268e97000e30fc01488fb05ae0b7401b888d154e1cf40d48c3916c6397461b8e490a560e5444c82691882415455883ff1f8a3aac10181171fde0462014c0030a0a30e461f83d5001600a461b8c4116820dfc1e280b500f2078c33585b7049a001c1ff8203018e028441c89a90072004c019816c8073000c1ea83c503c60dfc54b83bb111a141461c801b000e18042678be1133e2a8c2f789e90b021a0a01bc0450c0623a2019c26f04e205c2014c00303c609344be820307fe3102012cc4103c60fda00dc00b000600240f1824d187a0db4270862d07a2022c303803d023e0e4402c80a3054200b400d80cd007e00941c785b70a0a01b40b6816f0246048200dc0030012093461e860703c613841b683d101160e4402c803d01460a8407e802d000e1a5c00d8419013e30fc01487d3000e000c61e83d100120934045860703c613841b6839100b200f405182a1005a183c316811f001616dc282837f18722234335865b0cfe17c404188e9186e2cec3ae84e48053000c0048c3d06da00f4316809f00de0f4427081e30016001c5cb83bf15de32a4058842107e20cbc212401b987a078c339400b800600240f1824d0036002c61e836d09c20f4459a808b0c0e0ddc01e806710ad002e01b8039000e078c0058029006630e454885810bde310420685fd035612f437a82a2807300dc0038a91006600a4005800303c60db41bc837d06f6219c2db80390bde28841318983091e2a4461c858100a61d24151405398722d8c3358a16807310346204037800e000c0198c390b0200a400581e30d5e3104422840d0b6e2f4c0b3816902ae30dc1b1877b0bfa0d8461f82f10bde2a440e086f5054619cc17488c3096229d423a83ba806700a4005800303c609340038505138a17bc5488c41081a30fc019837d167226944d085fd0dea23dc461803710821f140ac40378bde26fc3fd8a9f054618d404e89df186e1b340cf8314806730fc0018009000e310424b840d152217bc12681e302c200a40058a210066001c0018c3f0a0a2114477857b13ee2422019c26317c217f44c1837b091e00cc46989fb089203b40eb83630bf204c40288805155a16ac461858714aa085a019cc41081a2a442f782631306123c510850510a2284c15186c9031e27dc2f7850513be23bc2bd829d0a220a044ed8587042e2cfc2d5852f034e2012014c0030052141400580070bde00cc00380030052141404e89d3152100ce2ba8a9111de044c425801d187d00a600181e3187219ac0038c390ae6002c5488033187200a461b87890016001c2b9835d006e165c001801b01c603940748a910cd2049c4f48c3b09360ddc0c58833187a16dc0b3816906c600e41ea81ed07062d543e04039962a04da01bcc39152215cc00384fd187100ce2f7868280532a440038c390ae60394071800b003600dc029859906ba31040a68b1500aa00dc0058c390ae6014c620814d05d610343ef847f08f6000c2cb813102a2166412e8bd302aa00a400d824d0a82188c61e8a3d006629d4296849306c61ee401c832d018a10fc04484e880ab19fc342812713d21afc08340539522001c61c857300062f4c09a816a806f000c5e981551522001c61c857301b2002c029878902521e6c09c8135022606543d48541028630f401b87f716c612b2029c00b154d00de19a864c806730e42b9800b187e2cfc33e88c3162a1c3c2cc8129124d00a661c800b0006078c1bf85db048a055c61b80e90bde2a4461b8789000e002c08886f910662bfc24d401d82221be4419858c8017000c0f1824d111a002c4e28c388037006c003857501ca038c548801d02c22e7461c401d8006001c2db89e508dd006e61f8003000e007461c850502c218344f2801b187a016c00d8c3d00060024003824d003a30e40b081e3138a23ec17a82df03e629cc61b8055005200cc01b822f0342026c0a885f900fe0ed410b8057012900ce47d801b187a0b7c0f98c37118629cc0018009003a30e400385050c1a09340b089e50d16078c4e2825f00521b1c1b58975057200dc0d081510bf201fc1da80530065016e02e837d00b630dc42f8a910d16288458c8717054619145a0840680b70e9402d405d987a000c282805d10da016a02ecc370b1e272c0f6405b8006001c0b089e50a0a183458c8c410c8a103421b8a0880ab0d8c0ef8c4080a7015c10b4037832e30da019c07f0ade085c26e85ab045100a616f801b0006001c00e8c3911f630f40f98c3702c2141430689e514e6046c2fc83b50be207e4322899c8037006c620401f8e8e123c2ca8be10bde1b9460f81b90ff900760038b9c8037078c1fb400b911a22141bf40078006002412681e3000e30fc00f801d1882002c0198c3f000e078c47b801b0a0a24ac1328c0b186e176c38b8aa914522d040b28aaf0052133c4558cfb17c2) (ReplayFast.packedGroup 6 0x30e46208003028a00044408115023e17bc5488c3f186e2d0438b8c3b02b6176c13381e30036105c4a7824d055e0f5422a826317be2f5c4c1848f09be082419b80c3023a277c238868710c2215435382bd020500ae1268723018500a603f83d5049a011408680cd0d2e2702013c01b00060df44cf8357153a0abc41340258bde024c4848262803f1c14546401580020054003884f0d5d005e088823108c60a8a00ac001001630fc2404011826e044c37c83e2801f30fc3a3848f0c2d000661f800303c6001c2828001001630e4335837f111a2cfc00783310c12182c25284be801f001c00181e3003614141bf888d0002003c61b824d174600540128c390cd600444cf801708320bc4267898117c207442f786e50cb61ff4324869303b2058c46f8034802f000c0f185050022310400d800706fe2234000800f186e09345d18015004a267c1ff848f0e8e2602008c00300120dfc0078c37049a078c5d180070a0a223400080110db20f5400d80b918721e9400b8213004a2a4446180150b6e054c00f8003000e14140008c390c6219142f78412803f2b5449388fb077202d401383b51882007c03b83fe803f223462083ff0c02123c00f84c70911009e03c8057012a09d4137401788322ac425284d106ae16fc29240119522004200aca7514c222ec36c8011987219ac5b1858111ee00c4326400f8006001c282800b06fe2234000800f187216745b1858115221a042f584a511ee2262007c00303c6002c0008505187219ac304860b094a12fa000c0250006001c282800b03c630e4335837f111a006c000837906f615c461b8c3f001e0e54369836106fa30e433588c30da630e45538581152212fc5648ac70e921dd41b58aa4801f001c001800b00360024282837f111a078c61c866b00020df41bc837b0ae230fc74b824d1daa00946e28015152200442db84bf1872223400b8be1001d005e20c8c37168204f44618467091e080c229804910de19b44d4853b155a01c41b0876505de0e742b288d314161dd200ad03f186e2d047d78fc50a42376438182e30ffe14345bc83011c9200542bc806306fa30e43358e5d1eba005c28f872d0656415462084bf08322abc558859517c2009c7f78997005d009e2f78c37151211340148b0911c10046005800106f2000c00481e306f615c461b8c3f004a006c76a8e97000e37642828e491b8a0dfc44685b7049a00cc003800300121414000837903c60dec2b88c39186e006c1be80250cd60dfc446824d0056000c1ea800103c6006c1be8505187219ac1bf888d0b6e0934003806d06c6009c0628010805706d410b848f011a00ac5488c39154e1e14032856280570df461c866b00561ac41ca4033802e06d44ab806d06c6009c04688c318720df433580330622159c0278a1f0eea2a9a019cc3906fa19ac0628010802f3ebc7e285210e060b8c3ff850d16f20c0400a857900c640fc7ae851f0e5a0cac1be8e5d091e005c7f7899718824154017402b98721e14553402998761c42008cc390e7a2a9c2c08a91035217bc1af874a801f17bc61b8c3907322a4407f88b9141d000661f8001004a000c0f18505187219ac1bf888d0036001c59f88c30022297c480867d18820ffc247800f1202297c20c8af314a2023a007c4cf17c207ec2f78a89133e003c2d6803704c5004600180091fde00047ae8dc5004a3ebc00585051872001c6ec87ff1cba3b5400d8e97006614ac00880871d561b12008c007000600240f1800b00363b54282837f187219ac0128faf1b8a00047ae8fef1bb240fc74b870305c61ffc2868b790602129c2908fc500c6149c72e851f0e5a265c6208029099e02cc01583391bda37ac48182cd02020ab41e18010805700e4001800906fe001c0f1800b00363b542828c390cd600947d78dc500023d747f78dd9049a00ac2db8033207e3a5c38182e30ffe14345bc8301094e14847e280630a4e147c396899718820ffc01484cf016605fc75f88370e9a01e410188a101960ab40089055153500e60018009000e002c00d8ed50a0a00947d780011eba3fbc6ec903f1d2e1c0c17187ff0a1a2de418084a70a423f1403185271d5641540214037955e04fa019ce971c9602a481f8dd90e060b8c3ff850d16f20c0425385211f8a018c2938e5d0a3e1cb44cb8c4120aa00be54d84ef03760afc144828d051e078416680610ebd00ae0008c37207e00947d78f5d1daa000c0048e97000e376438182e30a0a1ffc2868b791c92005472e8bab1fde006c0058b3f0602129c0f18c390cd60dfc1268fc50a42018c2938c4100523aac47b84cf01660ffc28f872d132e41540218a9b1d7e20dc2778079040600444bf4029883212fa000c00303c60dfc2db824d07aa00ac1e280b5005220944be80450c06054c4d78257006e30fc0008089015600bc1ff8c40805330fc001800907aa00ac1dd8c410052078c2db824d0066105c0368217011a006c0f182f1004a267c3194033800614141ea802b0776002c620800706fe0f1401281e30b6e006c1268033011a267c1ff848f0c6500ce05a80c7107202240b6817104e209ba017c085008a13741048c4d0906064402581d5015e0a8414d831e802313440dd84df057e0e141634001811a000c2828c3907aa0eec6208b41078a2a5c1bf888d0036078c0038601052e00040178ab1099e))) (q (ReplayFast.packedGroup 6 0x3d741928b3f0a423f146209055082e180401484a700c6149c01580250e5a265c013402b906e1d3445085dd03760afc144828d1536265c396863d0e0a27b461b8345155500a674b8dd905221b1438182e30a1a303c19088910e9a03e40118dc517d9009e1b68a9b09de06ec15f8289051a23dc4618b3f133a19f4498836116a603ec1d68050804b376414886c511863d7431e851f0e0a297461b80d51b8a23743108c108043000c0048e97000e376400a8e5f052230e40078eab0d8a002c000801b187e00343768fef0e060b8c28685211f8a2c5c3b48c0f1882415481f8016803f40fc00d8c3f0006002474b80071bb2005472f8291001e3aac362800d167e1c0c171850d004e007c607832111221d3407c80231b8a2fb200fc0070016006c0008c3f001a0014007836d0006002400a81e3003e123c4c1802720aa3ebc44086ed1fde3a5c6ec870305c6397c148850d054a3d7419285211f8a129c0318527005220dc3a688a10bba06ec15f8289051a2a6c4cb872d0042030405d80cf15220092014c01b0002002c003800d0dda3fbc290800f06da3ebc7e28f5d0006002474b8dd90e060b8c00a8e5f052214341528325094e018c29381e3003e123c4c18027187e17bc4408005167e415401480030012078c00f848f13063a5c0038dd9002a397c148824d1872003c1bd8eab0d8a0db47d785ef00022204002801b001a1bb47ae863d0a3e2974010861b0f8e237414086f11b8a083c06a811b161900a63968997153613bc0dd82bf05120a348358ac511ee292c01540239bb2008a010c00d001e0db47d78f5d0a3e000400d8c3f03c6007c2478595130617bc4408005005e006c61f801f17922f2c00080071102001400688c300162cfc00a8003001237644208847108a1f1401081f114de29e44848a95126209e42a98551152600a2017c8f70057230c59f867d12620d843c1843d0acd00a66e28222804f000c0048e97000e376400a8e5f052230e475586c50016000400d8c3f001a1bb47f7870305c614342908fc5162e1da46078c4120aa005a00fc00300123a5c0038dd9002a397c1488c39001e3aac362800b0002006c61f800d0dda3fbc38182e30a1a14847e2801f162e1da46209055207e303c00b401f803630fc00688c3000a003c1b68b3f045623da00bcb1705221b141b68faf0e060b8c28682a51eba0c9425380630a4e17740dd82bf05120a3454d89970e5a18f428f8a5d003e25a2007c00b0002006c61f80070bde2204002800d0dda3fbc00180091d2e376438182e3002a397c148850d054a3d7419288c3167e30e42908fc503c600a40068c3f167e006c461850b0002001c2f78881000a078c01380c1019e003c20c86730bfa0bc40528025045623ec588400f800a17bc00080270f8e186c140801b000600240f1824d0426003c10083ff1881003e001800903c6006c0008c3f001a003c00280070bde009c3e3861b050217a444088c3167e0934316820f091e08ac04888fb1622005a014cc371c96051c0e38bab1d56176c5b4895d04ce097c19084a7207e00a420c8aaf156219cc17884d1188241544ef8faf07c2137c031852700563ebc7ae851f14ba2c5c47b822a80571cb44cb8a9b09de06ec15f8289051a41ac3b488c7002e0f2c24e4029967e174447b8c411466023a013c00d187e2cfc00d88c3000a078c4f0800f0056123c270831504561b3453740058bde2a4400080071102002c00d89a1134a0c641be8c3f11862cfc37680151872000c1268029000a29d44e481db077623ec1a889d102b2302426286c916b2213c0e1868713d21a942af4005805200040038881003633e44d2837d187e00344618b3f002a30e4001800903c60934017803106ae1294015848f07661b2427084b1000a006c4d28c3f094a0d5c67c88c3167e12c41d98181078d001608f86cd011a0a8c61b819b042600140138067037d009e4618b3f049a12940158027091e080c4938125096100c605e8080805f0894087816a80570ffc62040298002001c440801b134226941be8c3f001a230c0058b3f0dda000c00481e3049a011c00988fb120a29bc1dd84a5062202dc49782130dd6009c2d58c4107fe123c1e383b2804f086c1168be10952123c244401391022cfc35f86eb0922274436485f318121bf4427894502ed003661f80010036002c001800707aa2a442f7802b00260df44cf89a513420d5c01383bb094a0c64014800d11f630dc59f802f088d004e0158c3f0002002c009884f1096186c2528b3f0989004e0158001187e006c4fb89090026001c2f7888100062a4400a8c3903c6274c60c858500620d8c019800b187e006c4fb802b0026310400385ef00062a441ea800106c6180447b82ab005200342d7829d186e2cfc01785f2806717f4131403185c200ec0af8542805f1b3441a84708057000400385ef11022a4405e80bb017e1ec42484013800e17bc000888115220abc00980bb017e1ec42484013987e005461c8c410006051461b8b4100021c5c08a811f0026001c2f7888115220f5400d8027005620b442289090c86167c2388687155e1d643228813032627a2015c02f000e005461c8c41000605140008881022a047c2f78a91187e30dc5a087171876105c00983d50036078c41a8847109e190c23886870f6200ac01382091306098a017c007002a) (q (ReplayFast.packedGroup 4 0x29d45398005055601fc1bd80a111760eec47d89f70025001662080051d56000c0048e97000e376438182e3002a397c148850d162e1b14607800b0002006c61f82391f5e1da4006800f14e637143768fef1eba30e42908fc5207e415400b80410041001600d800d001e29cc6e28a750016000461f80070dda3fbc4618b3f1eba005472f8c390a423f14001800903c6093474b8dd9188208e47d79055000a2f8481f8eab003e00441bc84150bf9004643e85db04ce097c0108011082e04540978983023e08243b2848f09be14bc29b802d01ee19e2008c87d0dda3fbc2908f5d00123a5c6ec870305c60a4428682a5064a129c03185270bde220414b802b052e21f40048e971bb21c0c17182910a1a0a9419284a700c6149c362874513da1c144da8c3701aa1c5c52e801d0a3e2d4c00c4005800e17bc0008881000a30fc0068b3f00360042010cf7106aa008200ec1130039004654888f700221ac2010c72f1d2e1c0c17182910a1a0a9419285cd00c6149c3628a9b09de06ec15f8289051a0a3c166875f0672246c2f28b5c803f376414886c50e060b8c2868c0f0642224407c8022801f40fc010801f003630fc0018009049a005461c800f06f60de4755887d06da3ebc0058001000e001400686ed1fde3a5c6ec870305c6397c148850d054a) (ReplayFast.packedGroup 0 0x310c00d80010016001c00686ed187e000c12685ef001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408400080a000008000008000000004000010084000000860000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408400080a000008000008000000004000010084000000860000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400080a000008000008000000004000010084000000860000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 54, 59, 86, 91, 100, 122, 159, 183, 205, 207, 215, 230, 235, 242] 0x408400080a000008000008000000004000010084000000860000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
