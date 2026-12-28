import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc21742d855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a626c49883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61d439863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb214424809) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0x102139) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce39471863)) (.fork (leaf 0xf61cc3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c31823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1121ef)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1d42a835) (leaf 0x133836))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635469893)) (.fork (leaf 0x10a16d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x19623c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x104159) (leaf 0xb9d6c236)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2d84f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61ac3182b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x20220430841) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb1d5c2b6)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e634c59873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x106a0b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5602c)) (.fork (leaf 0x1d22a452889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c728c9)) (.fork (leaf 0x14224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfa1742d81d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2644b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61dc39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2c45782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x14e29451883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c456831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e460881)) (.fork (leaf 0x1111a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce31c53867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x11d88a)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842f859) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x112a23)) (.fork (leaf 0x1ca2b452825) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021e43a859) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12f82e))) (.fork (.fork (leaf 0x109147) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2c45682d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1f23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc658523e)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1742d855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be35c698c7)) (.fork (leaf 0xee1cc31833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19a3144684d)) (.fork (leaf 0x10a169) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844f821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d639471863)) (.fork (leaf 0x10817b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1c61cc33863) (leaf 0x12589a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4d88f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbcd722e2)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c631c61883)) (.fork (leaf 0x1be17c2d84f) (leaf 0x123816))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11a804)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e43b875) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235462895)) (.fork (leaf 0x1021c436851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x6a054)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16224446889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x2023045f8bd)) (.fork (leaf 0xba1542681d) (leaf 0x122814))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61ec39853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc5382f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c62cc51883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043e861) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de3ac738e3)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a232463889)) (.fork (leaf 0xde1a433863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc35863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x103145) (leaf 0x85)) (.fork (leaf 0x1722a453889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc0d7a2f2)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca354628c3)) (.fork (leaf 0x10218428821) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de3ac738af)) (.fork (leaf 0x17627c4d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1922a444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb7d68236)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x109151) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f45688d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16625449883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc21742d81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61dc39833) (leaf 0x130830))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a32c4684d)) (.fork (leaf 0x102169) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x102a03) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da394668c5)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ca35462845)) (.fork (leaf 0xe619c31843) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be36c4d85b)) (.fork (leaf 0x102175) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xba15426845)) (.fork (leaf 0x1622bc48831) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239c53867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbbd702de)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19631c61883)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644b889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12a824))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb2d5e2ba)) (leaf 0x1ee2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x10a177) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x108a0f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5b036)) (.fork (leaf 0x1d22c454889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c72869)) (.fork (leaf 0x1a224447889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc357f2fc)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742a81d) (leaf 0xced96242))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5388f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c629451883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d639c71863)) (.fork (leaf 0x2022043f861) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac728e3)) (leaf 0x17a2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1181c7)) (.fork (leaf 0x107163) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x20238440861)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x20238460881)) (.fork (leaf 0x15229c52889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xbfd782ee)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842c851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0x12b826))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15226444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x17e2dc578a7)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1d439853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b45288d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239454869)) (.fork (leaf 0x12e25449883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc758723e)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfa1742d84d) (leaf 0x121892))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc5382f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61b435863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc3d877) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1b235c6a8d3)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae31c61847)) (.fork (leaf 0xe61ac31823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4b88f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc39867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b454831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023f478881)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c63867)) (.fork (leaf 0x19a2344580d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbdd742e6)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3946686d)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1a233448851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb4d62234)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e43b839) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021c434831) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x79072)) (.fork (leaf 0x1622b45288d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11f80e)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe618c29833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043c861) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1d232463889)) (.fork (leaf 0xde1a433827) (leaf 0x12689c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e638c69873)) (.fork (leaf 0x1be27c4d88f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459893) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x109145) (leaf 0x87)) (.fork (leaf 0x1622a452889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x13c848))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11e80c)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17627c4d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469893)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13623445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb8d6a236)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da344668cb)) (.fork (leaf 0x1d21e434867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2ec5a8b3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec3a873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12620c09803)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16625c49883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x120810)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21742d84d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12222408809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3346584d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba354668c5)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ca33462845)) (.fork (leaf 0x1c61ac33863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be36c6585b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457891) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c698c3)) (.fork (leaf 0x10c16d) (leaf 0x12c828))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c63867)) (.fork (leaf 0x19626c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x109159) (leaf 0xba56d236)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13225c4a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d2394718a5)) (.fork (leaf 0x12622c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be27c4d81f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x108177) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3345688d)) (.fork (leaf 0x1762d459893) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x5702e)) (.fork (leaf 0x1722c454889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x16224447889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc357f23c)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ba1742d81d) (leaf 0xce595242))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16629451883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d639c718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13783e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x10d1c7)) (.fork (leaf 0x101163) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be2844f88f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e22c456891) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023c460881)) (.fork (leaf 0x1171a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xbf57723a)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f821) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d439855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb6565234)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3945a8a5)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61dc3a873) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2c45688d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1d239464869)) (.fork (leaf 0x340580a012223846010) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc6d8623e)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5789f)) (.fork (leaf 0xba16c2a81d) (leaf 0x121812))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa25449815) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61dc39863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844f821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1e6394718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac668cb)) (leaf 0x1722d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227c4d81f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f47c881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbd5732e4)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x123896))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7e0dc17827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4561234)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be27c4781f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43b859) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62d459893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c434851) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x73066)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b9)) (.fork (leaf 0xfa1742a81d) (leaf 0x122894))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61ec39833) (leaf 0x131832))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043e841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ee3cc738e3)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b232463889)) (.fork (leaf 0xd219c31847) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e638c698b3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xde19c2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x105145) (leaf 0x7)) (.fork (leaf 0x1d22a453889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e23c4580f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc157b2f4)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x124898))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc2a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3a473867)) (.fork (leaf 0x11e23445883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba344668cb)) (.fork (leaf 0xf21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61d439833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11620c05803)) (.fork (leaf 0x17a2b44682d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a625449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc8589310)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xba16c2a84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc31853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x15222414809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3446688d)) (.fork (leaf 0x104169) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d6394718a3)) (.fork (leaf 0x104a07) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3946a8c5)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ae324638c3)) (.fork (leaf 0xe619c31823) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4d897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc39867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c457831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2bc53827) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c718c7)) (.fork (leaf 0x15a2444688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xbc5712e0)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a631c61883)) (.fork (leaf 0xbe16c2781f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7a0d416825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb355f2bc)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10c177) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762d459833) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c436869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6704e)) (.fork (leaf 0x1d22e454889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14224446889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x118a2f)) (.fork (leaf 0xc21742681d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf61cc29833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x15e29c4782f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1ac3182b) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043f841) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc728e3)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19231c62889)) (.fork (leaf 0x10a163) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1be2844f81f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c456831) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba35469895)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x102145) (leaf 0x5)) (.fork (leaf 0x1622a453889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc05792f0)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842c821) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439855) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3985b) (leaf 0x114621440))) (.fork (.fork (leaf 0x104151) (leaf 0x1de39c578a7)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2b45282d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3b47586b)) (.fork (leaf 0x13625449883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc758730c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee35c63897)) (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da3344684d)) (.fork (leaf 0xda1ac3182b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10e1a1) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x101153) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c63847)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17e2844f897) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c456891) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c69853)) (.fork (leaf 0xde1ac3384f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023e478881)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11d80a)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c634c61883)) (.fork (leaf 0x10aa13) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc568a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13224444809) (leaf 0x139842))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb5563234)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021e43a869) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762dc59893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c428831) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x104147) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b45282d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a228448889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742681d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x20220438861) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b232462889)) (.fork (leaf 0xee1a433847) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e638c59873)) (.fork (leaf 0x13e26c4781f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3546685d)) (.fork (leaf 0x104177) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea35469855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10c145) (leaf 0x4e01c)) (.fork (leaf 0x1722a452889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11e88c)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c31843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21d42a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c457891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x10616d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee3a473867)) (.fork (leaf 0x19623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb956b236)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec5b8b3)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b235c69897)) (.fork (leaf 0xea1cc31853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a625c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x120890)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe1c1c482ee89d7249417a44e98d82266434d44e795c61cac5bb872489c3043408782f289b322c445a82f089872b9412c8b2f04a913061bf837b05dd12fe04580e888070c4420144bd870a0e0c17744a586b60d84179449f9ec23dc21c7c38f1b7512761c78db889330e3c6db4495871e36d2245c38f1b6508261048cce8913082466644878412332a242c2091991120e1048cc682cb0594660445d82ca32fa22bc165197911560b28cba88a7059465c4327864e328a228c3271941113e1938c9e88730c9c64e4437864e326a21ac3cb188510ce1e58c4088630f2c61f442d879630f2214c20718410e7e1cf8c10882f0e7c60743af875e300a1e6c3af18010d1e5f983cd068e2f92206c3cd17c10b4e56b82d2828b2b5c0a2404395ae010a201c40707e9010656f804101d10f8e35d872887b31a0c3428af887a320f44f089ac879f20f44f088688787373c4278dd0871f36bc0008db0871b0704571434b8116021219ac99b133a0bc2197c1a90e0d0c9e64b82fb1931059665a8cb702c305843648ae502ca2baa0b0cae302c22b92189cca51652329a104ccc305fe331207ac0f518d9002e0058c7d18da0c4c0058377079631f41048c33188631540058c7f18ba319a189cc4716463122104cc6d18522c6c615400b879e08241e58c4506ee30dc1e18c27073e305c1978327066a0d2c1c6831300163dbc7b68ba68017002c5da431386262f0a1c6c38d17990d2e1a58bda866b0cd45f54327864e2fea197c38f181108261e58377040e0e7c1d78c5918b631246218c33186a30ac6118c1118060f441a3832f17c62f945ef8bd304122f421e8cbf30cb22fba1e7cc5d18d50f361e68bcf05ee2f421e6c32f17a50f2e61c82fd18750dde10383c31849081e1e583cd06ee0d1c1978bf517ee2fbc5f18be517be2f4c1038bd0879b0ebc60243cb873e304a1e1c3c3075e0e3c60343c3873e30521d7cbfd00062ffa1cfcc0b05f230321c7c32706ee2fe2193c335064e2fa219ac34b066a2f621a5c38d06962f2a1c6c38d071e3db47b58ba4871f002c5d9438d86262f021bbc327068e2f9a193c335064e2f5a19ac34b066a2f221a5c34b06ee3dac7b48ba286ef002c5d8434b86262efa1a3c327065e2f52193c335064e2f1a19ac335068e3da47b38ba0868f002c5d7433586262ef2197c327178a0cbc19a8f651ec62e7219ac00b17550cbe1898bb8864f0c9c1978f671eca2e7a197c00b17590c9e5dd831395b62eda005cad7175100260048b6100150c360048b5f00150c160048b5d00150c0e0048b5b00150c060048b550015001e0048b43001500160028b09000d0bfe0028b07000d0bf60028b05000d000e0028b03000d00060008b0100050bee0008aff00050be60008afd00050bde0008afb00050bd656e8ad915e90bce56d8ad715e50bc656c8add15e10bbe56b8adb15dd0bb6561800a85d32afc00542dd956e002a16dca4700150b5e522800a85ab290c00542d192e6002a167c97100150b364b7800a8587219c00342bf90ca001a15ec85d000d0aee42d80068573216400342b79056000a159c82500050ac64118002855f207400542ad9032002a155c6e5000d0a96370800685431b74003429f8db6001a14bc6d7000d0a3634b800285071a4c00142818d22000a13fc633000d09f6318800684e718ac003426d8c52001a135c625000d096e3118006849b1804001424b8bfa000a123c5fb000509162fa8002848317c4003423f8bde001a11ec5ed000d08ee2f58006847317a4003421f8bca001a10ec5e3000d086e2f08006842f177c00342138b86000a108c5c1000508362df8002841316f400142078b76000a102c0070b7200120f9c0070b6e00120f8c0070b6a00120dfc0070b6600120dec0070b6200120ddc0070b5e00120dac0030b5a00020d5c0030b5600020c7c0030b5200020bcc0030b4e00020bbc0030b4a00020bac0030b4600020b9c0090b42002a0b8c0090b3e002a0b7c0090b3a002a0b6c0090b2a002a0b5c58f001105a62b9800882cf15c400441638ade00220a7c4ef001104de2768008826b13ac004413388720022098c435001104be2198008825b10c4004412b860a0012085c30300090416180800482070bfc002410185fa001207cc2fb000903de17c800481cb0bdc00240e385ea0012070c2f30009037e15f800081bb0af400040d585760002069c2b90001030615b8000817f0ab400440bd8556002205dc179000902e60bb8004816f05d400240b582e60012059c171000902c60b78004815f05b400240ad82d60012055c169000902a60b38004814f04bc00040a5825a0002051c0c10009028605f8004813302f4002408381760012040c0b9000901fe05b800480fb02d4002407b8166001203cc0b1000901de057800480e7020c000407180fe0002037c07d000101b603d800080d701e4000406980ee0002033c07300090196038800480c701bc002406180da001202fc06b00090176034800480b7019c002405180ca0012016c063000900ae0308004805300b4000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc342c546dd81da2b7a160c00105811b6e17d813888770c0421d46d985fe1ba236bc2f90109039e0738ade81e303c456f40e981d22b7a075c0eb15bd03be0778ade805f0bdc01741c7838e2b8a36ac46715d511be2378aea88db11b4575446b88d62baa0bdc2ff02f51b4e18184f08387070c57141b7836e2b82366c1b115c101d60018074835b06b4570469b82c22b7436642b585f61a6a129c25315c9095612a8ae484a309445724007800e0ad212bc25715c90d3e1a78ae68d9f1c0c57046cb8e0a2b82364c6ff15c11b1e1868ac086af0d5c573434d869a2b9a362ca6715d91b0e5358aec8d7f002456346bd94c62bb235cca6d15d91a4e5348aec8c0b299457645278a4e2bb22e8c2f90c0911e60048592889f11cc23c8af688632b8439a8a250e050ebe515853d135100fe01f85d115c1032e22780cb191632346418c8118ba2b7c08a8c6d18e231841d78c4701a23122065c43118da1a4c56f8c5d18c20ebc62380cb18911ad673985c11ce906be0d78ae08d630c6419082ee8d53104c4a983f68d472b8c0c3815907191a8668287371a0d0f8e571872f07c51a6651c869794162e2c50146538ca62fc2218c43118e918d631a8f348d2b18d47994693886231da318c631183907160e28c2c8d2328c4505468f9e1e3c4434784dd15d51a3e7878a3b1e210d8e71083631c45070617c837f03811a3673989271ce91a16260840b07f51a0e571880b0bae1caa336cd951022364a335cd671a96350a1f9c3f3163e0ff2333cadf01d22c74073466190161f8a32fc6410fc519763fa87e489af135c573465982be11b232bc0a7014a0e3232ac4ed0a6107260e48ae28c8f29ec53a8af88b8b248c48f8af889ff13fc576459795be03c458680ec88d32b9412e82568803100421083fc886713540c084ac885321cc1e5c5cb11250dde2cb8aec86a7050c2f2432795c2050c14481ae86270d4c573420988d22baa103c2f70b89050e0a186b115c1059645e88b905e103d650c89891409035e71083731c45002e1898655041205941cf8cb3064e10cc214800b040e0ddc1e58c93190232546238c5d01ea311c6408c1901ae2b7a07acc21186a03d46248c830c8e30aa07acc431862310462b8c6701ea31e2214c42918a23174632443398ba10cc6338c7b0016325232accd119b50c4e6778ced0caa33741898cde8cab0e7c657845d091211466688cd8873f114432a843118f60e7c2198c688cab32442188c7518da323c6418b25190110c61cf8c5d18c90ebe1a38c4c873f0d1c2148c52868f10c432a8657073e0ebc32983468caf18c460f4655838a30ba329cae70ca62fbc2ee8bec8ca72b8c5f7805917d9193e6d080071b4519366ee80051bbd192e5738deb063e37b2324cea312da3a9231bcf07145a3c1231acf310a7a3cba319cf51061a3d4a21acf5900123d6a219c42918ae10d40e28377186510a621986330c6210a2319c1c5186118c660c8adf012e306a1e1cae71ba2373c1e182eb15d5093e1278ae4838b30a43108c2a8383023404240ab95c6070405581c48c5f0bf4179462d92ba256c57c462b94322822314cee908ee3baa313c9ad170e26ba136c26d04fe19c20f7c1ef15ed18965768a63171e29aa12cc25915c9188e0518083044914ae2958aec8c3f190430ec80b0cdd18665768a9d131e298a30bc985130e0bc2309c70115c11846029834c8a7b2a0429e8aec8c1f07d40fb82ee8c1729f44bd8a6c8c0f12bc2598af68c072c5c114460184be050411545ff8a7e098c11342e983ee0212168c25f03ea04f411542af85a20abc1748af88bfb113422582ee8bf712c425a8af68bf32b9c4b683568bef228c45682f484d719cc135866e8beb097c12b45f3849e095405685f184c20bca2f7c7fd15be10642f6c09501d117ae14887e48bd33ba44f28eea8bcf28644368a048bcb089458982288bc71c8457145e18ea61d3c57c45df95c62b9c2cf84d50aea0d340e080e301560bca2eac7790fc900c60188ade8b8721ac17845c1926a24bc17a45bf90da266c50245bd8d5626ca2ddcb2b038d16e62b68a628b6f264c4c882f08b6b21b4449435186a22b9a2d9cd0b1a4116c66ab82651ab116be48d8b691229091e30d82470a2d09ce352869a84b7096c13986748b5b3c641818f1a8b5725a428b45a987ee2d3c1f945a79c8a396a2d2ceaf06023ac22cecf3b0b39168e21e85248b432d44296459f95ce13541a845718ae23d122cec5711e85166e4ef89dd15f1166654c8a9315f1165e2978b3d0a4916462c886748b2b23442b7459196ca19da150cae10e020a8437f458f95ce133c1a9458d8d560bd22c4cae709aa0d4a2c2c53b03f214aa2c1c7610d3515ee29d852a8aeb2b8c26a85108ae724c457c45719e7e0c147a0456f8ef61de4178456d919a15b2126c24d05e115b646582f08397072c571456b909e2baa2b4c6ff15c1159e54a8a9b15f1159648c8b911225158e4208a7d1351157e40587e68abb2b9c1aa8b4706a10d561aa8ae68ab714a4576455595c6057c268838c8aa7244415d89168a8b0bec3b486a30d35150e0af84648a432bb43b48a8314c9147642589108a2f24645c489168a230714571450d932e26641784509953a2bb2282c43d09ff154429244fb92c2259c57c44f58aaa2b92275c92109d513ce4aa894f15f113be20783f509db) (ReplayFast.packedGroup 6 0x172c17847ff93520a944d845c98b92081a33cc67916d219ca11dc841112608ec44d47ef943225e43ea47ed8a76149a2e8c61b0ba1131e26384ac8ddb175c376823d0ce51f7642086af075d1f563d487b48fa71fd43f647d1819a033c17747cf8fea1fba3e6c253165609523e5c0cd0f93033c3c647c7840e0bc23e2c7bd0add1f0e092812315ed1f0653e8aed0a7a07e429547bf95f2166c51189ac8f7b172c10347bb806617b2224c99f15da11244ca8aea8f73056c36d479595be03343ca47b7827e05f436d47b5936226bc41e86ad05e91ece4be897f05e11ec641b86e48f5f1fd43f747ad80be018c07747ab85de183c09c47a993c2278c17a4443888610f453f86048f4f2b8c3cf85548b7720443f4403b95c2074c01d81b08a232b8c2dd85108f4b14ec29e86048f47286c50747a18622033c3c145ed95be0a242f6479f852a0a6c57b479d90061fcc3f3479b8066033c0bf802e8f2f2bb429d81ff0a5516162c28aec8403080c10082ee8f2b2b7c144808901d11e4e40887e28f23200c3f887e88f1f056436d478d888e111417741ad835a2cc40d7478b839e074c179478981120ba23c3cae1051204fc0d7478595da29f44c186048f0700d40c4802e8f0318e42e8432386460c94177477d9316263417847778fea1faa3bac6450fc51dce04886dc8e433b2476f47079d923b6a24acebf1d361252382ce771d111c0e7278e688e03393c73146ff9c4e38f237dc3c31c211bce6fe8e108c9f37f470b464b8c9e192a378cd5d1ae11bbe6ae8d768da3160c6a3466d9a62351a32ecd311a9915862b08d20886f10dc67e465399c633f2326c43719ed18de6718cf68c6b18d43908e788c6b122c3838e648917122c3828e50891711543818e3e88ab105c3368e28882f0f0c3268e1287870f0c20b8455091637121e1c3c31bfd105e31a84170e02362231ac6330dfe35ca319c5870df6357a2c3c5830de635222c1c5830de234ca2c1c5610dde348a2b0c4830ca63432241c437090633e21a5c2f9002612f41a5443788a610dc67244e583021974570442f901618f43f143cd92fe0bec36086a70b0509ce17d898d0ef209ca154cab10da10536154814c86f310bc1bc4047885e011a0a4c4e50291051e2b081468783161c1e041298b0e04a21a3c34718e20f3431b8c8888a70d1c229863318e516b62d686348e471c8c31a47278b5a1c9a3b8c7230e4d1dbe7738ef68edb3b9477b475f9dce3bd23aecee51de91d6e7628ed48eb33b1476947579d2612723a9ce711d091d467378e848e9f39c474147479cde3a0a3a1ce451cb91d0670e8e328e7f387c71a473b890e38221c7cd7d071d1ce66bf838e8e6b354c6b447319aaa35aa396cd291a79002e0058d188e57002c68b43478e560d1c627472b9896318a21acf49086912267a3843488bb3d247a644519e8e3d32065c0cb1a0110360658cfe8017032c0058d02873f103467340cb8e561144244845d01960e7c658472b881a33aa394c40d19d110d67a584348ae33cf42b846359e5a18d2393cf2b0c691a5679486948e4b3c9c34a45ad9e0616b2391cf010b5918c677f86308c933bf4318460b9df6182a24ecea10939126674f84988b4b3a742d286491d5116962d28eb48e433984383ce4d0e0b38ec381ce250cdb383c326c3c31bf5121e6e68486890b372c24244579b8e115a325cdc308a90f0e245864b0c9a37041e18dd28c9b19346f0464b8c9637ba1c7cd91071d10e66c78438885b362c216464f9b0e105a245c7010916193c6c2866d1b2d193e3278da48e0335bc37fcd5b0df73514379cd2f0de3347c377cd090ca733d4241c43719c1114e64383cc886f18dc329848308a632a464284368ca73344669463798de18ce6258c5e838b2f7c0e2449f97ba071221ac49f086a18cc7ab4435886a3d7a24fc49f0c6e18cc7aa4637886a3d722d6c5ad1e2e18dc78645ad8b5a3c82318c6311e2a18dc78546318b5a3c7a305c60b1e2618dc784460b8b5a3c7224ec49d0c923ab224ec5a51d71126624c86491d5512662d28eb6892b12543248ea6892b16947594487890e12541e18dda892b19346f444878c9637da242c485090e0f0c6ec44878c9a379a242c64b1be9115e22b84850786375a242c64d1bc9115e3258df288ab115422b83c31ba9115e3268de288ab192c6f8438f871e11543368d9e88ab193c6d64439893a10e43368d9c8873193c6d5442d893210b43368d9a885b193c6d44417892a105c3368d98882f193c6d3440d881a121c0658cad08ad10366688cd6879b0f342428455087232aa1e6ccd119a9071621681c50c62105c1e6840d0ca5180e01f8ade8887110c4c08aea8be717cc572413985f6061c0ac8138861b0c34560408585f2022404240c59016197a04fc2f9018a027c04245f584be050430186008b270bec13942e985f20ba2296c60b15d9141657281530be900260048ac689e32a745758aa30a862b92151c81105450f3e00283ce89d32bb453f898b14c9134e17d84e889931414576447389920c0c239836709e106ce2698009084a15fc2c941b195c206c459381b28a532bb42968b530a51030e17e80c28ddb1c9457146eb8e562b8a292c52515d914be2978aec88cb119457546e98e522b8a373c70715c11b9600088308dc7276c57546e193aa2baa182c30515751b7e4ec8aea8b17))) (q (q (ReplayFast.packedGroup 6 0xbca40acd4b1ac1114e56f8c5d08a506e601b81d30371002640a8008909b138442645f184be17c253ac37d0a7614c2539c46501ee11b2535cadf08162b7c06787ba94d31aac4d44a6795da15440fc85288707230c46382f0860f0e0c1638307113d299653f893c94c70bc42b786430fc504460888113089e1382526caeb12f61ea436f452d953a14b2525c2e70b1d29261638338948f11f457b4a45827e06e23ebc2910abd15ae6ab87d71ab10bae175856a9487018403280e6947710ac76741af95c2060c0d74a278fee289c3634a35968a0ea2517c8d50f522bac0ae8208944b2bac268846494472bac268846c88ff11fc4f28aea9443191432182f08f73061c3dc4a1d8286269a50bc3ad162a0e9a371caeb0dc62ddc3704a0195ce2b8c02784d506a2019c2ba49fd94fa25ec4f44097812e2b7a0d7cae1096e06ba4f7c8d500060bca4f6c765150629ba4f4c9ab16e226c20d7c03d035d279e0ad846493b7212c37249d79316275a129cae504ae2c6412949d9827e0a2411149d790d61ec24eac291044515a601f856893a7017c01581c68ffb1ff4073803915bd274614c8ae491730bc43be88b8939f0a641c647f992f62a74537440392f6273a075cadf0fea1fe4570803701d50ade04983a8849b1604201421384260adc12649cf953a15b453749cb88160e04409463b8c7617424e3caed1066231434941ed81d201fc07541e99a0a341c0f481ed05e51b360d780b10d9902ce11180b3044d270e088811315ed26f609e81510db5232657086af14361b2202cc05915cd0bae1758ae688a70d1c22988c918d9268e260881e934320dc1d748e98a760e922afc6410abd205e17f82f48eaf1df43d8439f91ce33cc5718ae119be218c1cf8cfb1a1d1a3e34788168e471a3c391441d883a1d5a24ac8e9083a1252305c68f0c15169620e85a48e53239c394464b9076192a1e1c8e7107607141e18e1688af20ec22b463391ce07143198d76890b20ec242473b90761cea206c8e70819267e473839e886f071447384368197239c065448b838a20ec473848b1cc5105e473883b038a105a37dc1c511ce20ec37d46d191ce0714368458791ce07142c34455838a239c41d84551c7919360e288e70c99266e0e288e70c6635c22b0c8e7038a1582241c8e7038a120a229c8e7038a114a1a3c8e7038a0d1a2c1c8e7038a160c6a6472d80161cb23b8c68f0ee116b634785ac8e4f1a3c39346318d1e18c2324c68f0c911d6e474875a8eb323a43ac4499883a126224ec41d1d2a127223cc8e91d8110ae4748ec2853b155c266842b053a15fc23c499595be043c01b80f09313057436d4981885e202c17886390fc525de56f840f00b925d6575897382be095a3ecc5b11ac91f5e3ec87d705e912ae2558ef892e3247421d8af692df03bc58586dc92cf13440ad838c92b30404179494f95c21b9c5b886129293070c59a81ca928f2b7c207803501d125166ab827b1ab1250e0a186af0455250608c81170c0d24f64bd87a9135d24ee7788ef30bd23b6476e4939907e0bd249bcee911aa3baa498c1c511ce120c2d985610d4233ca494c9830d71248614480e8923b0d741af8af692171294172835692132b7c0758b1301dd171e2e985c7040d241604782610455240e56f803d083217b2480c15f039123fe3f387eb0c7a15ba47dce0d15ce38bc71888f986c638546fc8e0091ef38ac71683631bf21bca47ac57111e71c942ce88e491e30ff440983170fa123be4f2848115d5237626a84e310de2864506472b812a2b7a005c8e70e5623bc67888eb11ba002a477c40d001523ae4318cdc91d33aec2248ebc91cf32940a18ca68d1f1a3c57341c5838a2b7a20ec41d15bd23967a7843491bb0e7c06548db80f201dc36e48d98d42337a46bc4cf08c900c60258031005d23564fa89f305e9234e14b86ce8c7f18fc2ec820689bf137c2688a0c9193320c08a8c80917b102c1ff48b9906e26a2454c63b0c7e0bc2029c053115122de4c18a6e915300cc017489b8cea086c33747b585ea1ed441e82bf113501260188049005d229626884ac9143287c507482795c228ac35785688d670bc43598826913f0b9c16042c9859228644d4489582560ef4179467d8cfe19f457c488d86d20bca445c54b15ed221e2a88530810f026c04348838a7a0214044822f044d21f639782f490f734140f28d0690f31a846798636868f31741a3449f807e03a2193c6ab064d071624f803f038921a67008e1490cf34143a68d0690cb3ba44fa8eea80bb1b7402e80e890c734140eb8d0690c313ac2d785171092217e30a82f4904f0cd4413485d95c61aec36f82ab0dd108265758209168e11b242dc9250c2a245a42ccecb1db921464cd885090af04741794855943e2812429c84114321ffa428c8350dc917162e2891a909f0c7418b82ee909b027406148459a0a1cf4683483b9b7a210c6df4833953a1564575441d9d2e107474c48318d3a0ad2417cc83190220b608d812105e520ae15a82f09053078c369482785e21a7c15a48259cd639fa043c0870dad208e73f8e8e904301543cd481f88160fd211cc6c904721b2a40ecee11de1206e21383f290330edc17948178ee219242b8872508a21674244423f843e08fc338481387f22d241fa480d9a6a352a404c8951706225a403c6af134d183630688fc900b) (ReplayFast.packedGroup 6 0x38e2335cd510cd509ee50f8a0a84ef09ec13b82f29777346c0fd8d1c8fb32b946a18d4f0fb107ee0fd8ae4914738844518e2297733b7421cce7b08712ede2078b9c976b202c47f4bb394763b825d8c9e113612ebe20c8ba8975b17d40494bab8de2192a5d4c03906712e9e3808704812717c4179809304551b8e03180e6857f27844f442b985720afc3714ba59a5a16c469a881485770aec16186e297470a244824ba187f62d341fc468b95d6212437182c30b5d1a266418c810d161a2457c4b9f884e03241fb4b9d884e03241fd4b93919e231420383fa971f2b9c26a831b069909662f8825888a7114c5c4cc4701a231225c3cd371a962d1a5c2c4e31c312e0e436887305e12e0650c89b096ff1d843b182f084e31294138891c96f7270c3e18672941328e44bc8a0896f3050c4d44b77830e06242764b75884210141fb4b7195da10f45334b6f885a35846ba4ad9816e0bca21ccaa71d95020e1d28083075910b63ad842c871f1d6c3988d51071e359439d8d790e8210e42d384e30e8e386420e8e2f0eba390c56c868e8c971d6c3254b6b8eb610e239cc75b0e712da63ad838e882f1d6c20b46fb8eb61bea22ac75b08a92d9e29e86b896cb14cc29b8ae880e314dc2c5406d80da01c41274b6382be11c25b0c0590bb20e325afce1b11f52d765768b5b918a1af25aac98715652d4629e8a7f04452d3e23f88ef05e52d2e68287551a0d2d1e2d88d6093df23bc4f74a9f84722a7c3654b458a72162a5a1c5e91dd91bae7108e2301ae2232374ca7d0ff1135e37586e900b2135c1a646e78dce2d8c3654b418fe61fec57c4b3d96660d4a4f7c47f13dd02be057846e967315bc3fc484d811e213246bc8d715d52cd657384a50b112cce131825d15ed2cb600b801109d92ca6572825f02ae094a587cae706ae2c3c1894a138fe220043f5476b942628cc50747698ed21dac17845f79c4217dc7114b2590de2812590cb2115d52c8e2f883529643136c2a14b1d95da233c35e475b9b060a446c040cb8eb6032c58d8cfa8197032c6894b1b9a0a341c6798b3919e1137626e8ae696331df44154b158b022c4e1be881e961b269c5c989a8961714f453e83a88d031a0434382f4961314f427b86c2960f07d42208988960b02541448b0384462c0659d822095ff260c3d2441187fe10442028af695fb038407283aa95f704ac08183aa95eb04041d244bf95be0bbc3e884be95e70b8c16047678122039c05083aa8b471d943b38ae515da15441be85810b45232657087f51191150e57585510a8506164378979147228645074053830a014a578c9ab170a26ba577c6390c7a0bc2574c1d503a22bda56ec9830ade29ba061c911171a244a03fc2f30be2024c03bc07f154201dc0614adb805a018c0e14ad99cae3bc456bce6b1dc22b5673f8abd14752b4e66f865315c2343c688886319e218da28ec8cb0a3924ae3468e7a8ae724ac2b9472f95c21cbc35586ca95a3180c01749fd812a088a48dc4eb05ea212448d45db8bb60d4249cca7d0f5224f44fe86ab12712b3e7768630957f08a458b822a948f355c13b8d5893af0eac58b83ac8e631cc46a78d42938f29fc4d4497592a622ec4a642dd93520b744d649678a7a29f453348ab8c7218f419a475981a21f9224ece211156388a215c49d0855115e24e8758885b10b422b440d881a344a3adc0cb1a2910ae215875a890f10ac768447988f239dc7464485890a20ec2438e0a8b4b121470344e3890a381223cc5a508f112667488498865f180c19744dd89ba2bac51c84e315c515662ac8ae489bb1374573429185222b7a2efca010bbd1b960d586e48eaf06ac3ab48a19472263c450485d90ba2baa004ca3d001124a62a889c689d32bb43b284e8918f2b9454e883312e9031e4948aec80a7031c02945cd95be172c2e6892115c121460c389668f0721b442847818ec618243c04315862a1e0a32ccaeb0aa219621a5c00d06950c6618c8abe860f1114183463b918e18ea468c8d113ad25267748eeb0c52291a3dcc4410f7121de4a48ae288cf2bac071810b08cd194e39486528ee71dcc56f487590ee21d41784acd953a1ae2565ca830d252b2621f844105dd2b1e3b28604958b2bb42fe85269587130c5754ac194fa2bb255fc43f113d2af674784989577156435c4ab980aa00ba55bc98314fa1ae255ac8b315d92ace35382b49563263c57646e195d6278442486e0847b08f410d86ea955f109c1ff40d181a22b7a556c6171409107620e87588bbb2a5c41c8af6831b120c2b085b310c633c202cc0590bba2b8a0a3c147031901de03b807b044d0b4e42182d291cb3b1c3908ef30e4e15c4472859d0e4a18c47768eef0bd23b643834aa99cf62a9e23c8e8b0b492a8e4f58eea8f9b1f345724aa18106028c113407f80fe0264113487d8e6621f254fc2ab05e92136010801f003217c442643bd9ce60ef473a4a998042007c4178ade92773b1c7658ee30ede1dc42b888e50b3a1c9449d864895272be454486c6904739ac4118498907338845498e228dcb185c41c86e4952f388c710836d15cd0dc61b6837115ed2a4e1b88ae68e0b1c1424a48f39d9a3b8c3b78ec70ee21c842b88ef311e521fe43f8e22952322146fc48f38c9223ca546c7e7102209522e1c8710b8525be4b78ade95031abc50d89a8863f0c7c5734a7b820a)) (q (ReplayFast.packedGroup 6 0x313601e8c4c955f03245574c978b4a386264ac27f0b21311e62385f6813f080c04f4293852601c2306c9250c19239e54e84f50af5060e0c188e6992738345738e030be638546fc8363184932463538af0991f0bc43d986a71351059e09881668d9b1b3417944898a7a29f4293445188a21222646cc830d0232021a0c53d0681322e3f68b570af532265ab8526990f0c245574c8584c608a263fc3470c6d31f67178bda98f7397c3804c799022093a63bc4ed09fd15ee1be857a989700f420780e8985314ec04a8226984f320c3e18c8097b33b1c3834b699bf217ca0f5cd0503d6341a2f9c64f17be383437944959a5a161c5d58bd9133511e63828479092909c629d8a6684df09c4137891c813b008404e85f293273ba44f78eea8ecf0e1c44f473995be1d9a34fc9930ec21a7a242c73909092cfe5b484848e771ce439d457196d21cea22ec57108b911462b884508e872cfc3a14bdd967e39625edcb3f1cad10362068bdc8197032c5ee4b6b9af62daa5e3cd1117b52ce64628b388d671da435940ed852203b25dfc1f5185122fe5e38aec8eaf2efc57646e582f21b92339c1790ead0cbe0a1832e81fb016440880fd0ce521464288ae28f0722fc3c14145828605125c3cb8715c9262655e8c268de3312c4c4464b8de2192a63ac5b718a531ce29d8b04868307fc044822286770cec1a083f298e3022404f4c6f8d4e291a622cc83190231144174c6b8286291a634c37d0816204a170c2e10581319e14887e48f0f2b840be878682ff05fc0be82ee9337266c325422d828208b25dbc309081e2edc5a98b9e98cb17c412b4c63849e01ec12b469586fa1a525c3cd43170d318672f8e66892b121c24a4c5f8ade1ba2319c143044510b6319842c948f286442089a8913322645c58890928b1bec37f8a471289316e2fa853b00fd316620584c11025315e4b48bf698ab39ac20e8e7f157a207676b8aeb1d8e17a440e4c53970620d41784c518b661972563c1f1158d1bc636885b10de11676324859c873f0e7c5ed4ad395a62f6a627c7eb16da1f925efce2d17bd3136207833882cf059c57b4c2395c633cc43184548d2b101c1fd460b9306158a2d6cc831902308c417459d8b5a182c2b8869508ba167421a4c4b828626ba624c5b70d2d311e17f86ea988331043254c45800a1a020dbc1b7028626a25a3cb4715c9310e2438ee09883229c3784c3f99be2b845718cf310c6308261ec03315bd30ee70a8c24824b320c0928c80987303443f14c378a3613f4111446995ca0a542344c359af22daa619cee9169e3baa618c78d14cd24ee243893a985f185c5054c2d80ce29ea615cd0f17b52e565038b95140530a609f8988984f28ec553893a984b38ac5ef4c2385fe1a02610c6370b65307e0fe81ff05dd307614a800698370be45c142519676094260cc41d157a207260bc225164e089a60ac5b31a6d229e2d9866c893b3884711849d114e2be2609c60b0d2a16724a2c9450dd530467018e14981f19b45d54c0d9cce302e7158bdf1ca530264408df886d338841b48e2291ef23dc5ef4c0790822e0225dc4bb15ed1cf66828d0703d20bf439e4c059cce2aa2601cd75085930062d98d371a9520763ae8a3b103a1a3a5ffcee911aa3baa5fec9830f45215e08b88568d3f1a7c35b82b497f72a3c3f74bf990221f8a20fc28f083e2d125fbc95310de25325facaef17dd2fce17887818c361e025f8caef170620d25f7c80b0cc22df43f34bed9082286454789a88df71bec22a86ff17d70d8c6fc4be9931e2a744f64be78de61bfa41ac83513b52f962e586c8958f06ec27586150b552a0e5768a83158d2f8e4378a0e97c31d943f24bbd95c2286c3974bbb909216ba5d8c9790f452d0e6788ae30c9a2d0a47ac63111e92e2605082f28dd322cc3744b438b6623640c648f79c1a2b9c7018e1511ed1afe4b586be959f3bc476e8acf11e923ce0de81f10d5a24f241fc83f17611cf639e874505e9239e09f8b0691cb20cc2a886b884ef355c13b8d588fdb2bb41be87ec90770bf417a417b82ae05ea3adc8b310961e0a392caeb1dae3b745a146358e4a16720c6cbbb1712063224acbbd11e50e065de88e4838b0e045c48bbb0eb6125441d81c511ce18d4744438f87022ef41c7493b977a24ea498cbbb171224c2347cbbd0d1d1bfe1c086fe87872eec5c4875b078518ce5c48bbb0c651d0e1c087428b4f0e042d34437971210da245c38117122eec3ad848a882f2e245dd84168df72e245dd86fa8da32e245dd86d08b0f2e245dd85868c9b2e24326499b97122eec4cd456197122eec2b044839712120a1a3cb89068d16ce5dd85b28b072eec5c485828e5b2eec396400b9776002c6948d3e8ae32ef42b8459d977a16725efc3811c812f765dd8d2697b72eec6924b3f8702390a297caed0a5e2cfc293445597760e045c48e0d08a923d65de872711e92f662d88d4097af07e457248d5969e0bf446a4bd596fe1f4a5e9c09516a12f4650d8a04979f2d3c36a4bcd8d4e271a5e5cbbb171219342d988eb0ac12f262e985c88ddf1bbc2164bc78ef2267458e4a2d945a28125e2caed14fe2b1a5e1c78d0a612f0650c898314092efe3498b9716391b6e05d82f282a302840328a7a8277054409d86da95972bb445d8aca977b2ef45758f3715563ce25decf370ab23ce21c0ce370702) (ReplayFast.packedGroup 6 0x1f324b8c7330d9d25762758bbb05e913be18d85bd09dd25064de892585ca0bca41fc23911a916363d489af107e163205fc15b10a202fc0e3406b863601aa438c87517611b1e0fd860480ef17c403b82f28cef17c42f24625953a1892338c67716da19c2314ca2b0d4a26342b145e18be2047c59944f395d6057c51144c392720bbc02a855480d701ac56f43a183ba0bca081c10319a901ae1d0852d00d512862f8820b12ed0e560278350865b17c426143299282047c5a742e9895e249449389ef128225c213cca1b130626a2107c0850f9a1eac10785f1041625da0b1caed14fa22cc3c28ab713061de43bd8a95153627a43df89eb09e505260a4814481ab3ba4775862908fa331a039c4b3095e181c3058b3302c60d4c4d3406b90e20ccc196833115ca2bac0af83a115da22cc42184d50b7a01ac2bc857f18a601cc22480dd094211043078a1f05de1f442b18a7d05f202240a186ab0d4a27a435c88e5197a336454a8a9b08d2335c06a85e1072a2bac4b6842107ae182c17486d50c420bac48c40d592ba1b1a039ca2b07422bb453e806b0afe15e443885bd06522b9445984d500e6035426a83a115da22cc57288710b7a01ac53e80730afe15e44218421130631e206accab0ef21dec66c80d5019a0384060835681ab28ac1d08aed14fa135453c8333065a0ca4575884307f60354070808900de32f413c898b11fe20441a88ad1098509e64728c790f9a17c408f827899572bb4459878498f32bac0af89e911ca0824234860b88fa11dc57b40e18f56050c305407395da07ec3078693018213c2035c87107422bb42de8333065a0ca41988ae515d6057c459884309aa333c63c844901ba110417787d11996204c1fb8a7d00de01cc035842513d223943e6846904c603a41478af708ee1b5436980e10f5a17c263cc3a115ca333c43885bd06660cb41988aeb143e22940c383a115da057c459884309aa29f43c28ab7130623944d481fb0ef213c40a182eb01821eac3c187d101122bbc4098cbd0fce01bc63c487190e2128c6554cd98c8225a44ba45e1923e13ac2e785e0872b102c1ca83fa99af2bac0af8289174618040dc82f3169e335607086d492eb170c4ba4cd383b6076457b4c0d8c4207041774b01954e303473d49d596022752668c8ed0b5d33263e883fa99570e8426a8a2b108632fa5f9c2ab0d9d14b657688b30a5929e608180e117e521c64388ade8d8f29e436348718742333c1d08aed1166332406e8ab7153a2bac22087d119550f2e43883ca999f2bb44598c9e999b030449c4ccb88422dd41f980d50fa12ade55b8aec9993135450f83a1108632fa663caf716660a141134cbf95da29f445989830f0a2e0435c87790ef613c454a8a9b17060bac3d887a30ade2bbc16a84290f3a18b2655c395103d155e2ab829b0365321e05a822097e72bac0af846a958f28545074305860a2be2551c4d917e524e60c489388e270584389838c84f30cb4199890884eb09e413a82f295131a94364495590f223ac6154113822610ea491c1dd10ed17862f0861291372a8c77446038c06010a2a6c1ff0109151e2a685470c0d202635589e313591efe43a894c87430e8456f42b3884a0fda11fc5cf047e226c40482b315dd140607080f906250e863df85810742037422687d118d10e8657281f90b0214041d04077811e01da471c58101ba1f062268caa8f7f22bc64f45ab8636160420783ff15d607fc04486d70c4222bc2d5891f12462b1c643896d05f2190426a8ae501361f04401880f0f7e238c4aa894c8f8332fc44d87a909d627a417f87c1094a13d46644a298b8e0bc24aac6a510e9238e4aa88e3198d1efe3df8a290f7e2a244d44cc99976030a663c59b13d1331608085f09987047c03a4cc18bb61ef265fc05900ae19ba65ec29101d122462e7889099770bac18943a187420e542934cb995ca15440af824e96c715445b1497395ca15444b94cb78fea2dfc3f24cb583f22b92659c0e101f217e240acd35102a300a658c4b70865107e259841e90f3194c6158879178d32be28689da995b0bac48846b78d6e20c2587c0e101f22c3a568c04f0be114062808ade9273061c17747a18fa2204a2dec0550f41140628088b3193d148e02a8ad08a032b94280851f063613545bb8a1f0a06148c1c38389108629f44c18a81135227a40a1835302721eac13087d105ee00c45a786590eb6317a280cae503f2160418d83f30842109445988430a0216f42a8815f110e14f429a8539195916f618d858107e622cc4b68aeb153a216c4218a7d12f61ba4515877b0ef216f44f68aeb12f622cc4ff8938995b260c5c0846915ee11dc5118a9d0eb626ec56e8873176132ae3e884ee98a71d943fa8ca893db2e0c5d845bd92361ea42de49398eb6314c57785c68a0307e42c0831b07e625b445988430892037421e844d0a022bac3e88a9d1456204c4f6885b0ac624e4196895f0286173c04a889113aa088c1208289129d2e6e3498b9b0c0932a63f28b6d0fd5329e6b08b6a989321cc6244281850226a2650c4531941329655082f2994738bc3a14ca18ca630aa449c841112530ee37582fd0bed1d9e71086fe8c572b9c7068363187511765c1862a862f0c5c3b3443588ba10d264fc64118ad32761de8704993707ec3b2852494eb07e453a4c99896e3132216cd430859)))) (q (q (ReplayFast.packedGroup 6 0x2b9413a8aed023e17841c3889083c3242407380cd0f56050c10583870ac501ce305880700e5038607080cd07f601bc3e685f103c22ea2244c46d0ab22ada23ec0bf15da18a451588410a5a2bac17382e505d6135453e88b315ca2b7c01885bd04ea083c2bc8557081e057c035896d08420f741eb833d0d8e262c577847d145621041758ae50a5a2bac0af8aed116629f422f84690c16269c50e86af0f5601cc04283390c4200e406185f1070d11f623685591222188404280e0870f295c449426f89aa02fc57688b309e22ada107c26f017e2bb44598c9e82c72bb44598ae50f3a25a42968aeb02be1e1455b87790ef6156427887bf144629cc10782eb02c61884470856484df02fc5768a7d11662b942968aeb02be2b7c018806b09aa103c2de8557070e1124220843f11ca107c30787d105de11a45ba806f0f9a0984131825f0c0e129419c8039108217c413789e8870f2b7c018840f017e2bb44598ae50a5a2bac2de84d51436122405f8adf0062108423e8421143613545768a7d116614b45758ae515be16f413a8557081e057c55b89830ab213c42348a2314e60b9c1c38089019a25dc56883f489130fdc0668ab7130613c417387ab0286158a23ec52d15d62b942ab828f15da22cc29688410fb9107e18c87a0870f24e43d584ad028612cc305862684eb2bb40fd860f0d260b9c278426f969e256a11fca1b12f209d210cc5a70e8d02fe05f8ade842b1a944bf89a883c30d6c1b0826e81bf078436740bf806216f442080bf089210f4225844d0bfa1f44276858d0b5502fe2c080bf01be05d40d58c5f196a1fb206fc23f017e13542c084c9006216f45eb80df042a107c01884c9017e085426a85bd0b022f5c06f838707e625b410c441f8b1a0bec0c384ad043231d45c1832b12da330210cca2b108225e440489a913d21a9463a8b8313da171c4da8860842b1604068863d09de1ecc17d875a81bf160451588410a7a29f4244852916ee13b427a84ad05f62e0c4bc8c75065620243ad85cb040e171c2758059197616ba05fc581006213542648a2b1082107c2de840f00d62bac18b8c1f01be163405f818702b61ee43c084ad02860cdc57286590aa2155c4b38469143a09e4039847d06522dc410c821501cd02fe0358aeb062e13542c08a2b108202fc4b38ae4817f02fc2c080d109de0bec3dc8aef0286261452340bf8b1a0bec0c3815b0f7212b40a18a1d17060cac52386170b96081c2a380590bb2176c51180bf08421094305458d8b021f442774547865613542e5820700b217642ed80bf0842151a264ca2b108200c42de840f0b0222d41c588b3115e2e341fa83f301a22f5c066896d0bfa2b14244837709ea16342c0838b11661324572458d95d625e41d78b810d4a2e0c26c89ed0b8e26dc2c68615122500c60188ade86db054c17940318d5200c45768a7d116618a466c877b121e1812018c36d094600c24adc2e50da9026e04d87cc837306e4049436d806215fc2bc86a915da29f4459852d145621044ad836d009e01544c1889086db256c01886a915da0db44af857f0af2260c5768a7d11662b942968aeb1456210426a8a8313521ae4302814309e207ec09c82e70fa20fec2ae852d15d613545768a7d11662104363817115ca057c4728a730c0a07ec51589a90f1e0d4c1cb495b806215fc2bc86a915da22cc296884108421f721b6c6a915da22cc53e8841006215fc2bc852d14560db43548aed11662104018857f0af214b421087dc86db0db402780551122243e4c18aec91272bb434987e31022231a448caeb15ca057c57684d513521ae430288e50d8e050c27881fb14e6101409c82e70be21f4417787cd10bf01bc1fd436d95da29f4459852d1082167c4c18aeb15ca057c5768a2b13d223943638a2306da0dac44888d48d8f2b9457686c718f11e3e2f8836b16651aa62c080308a4706041e2c78b03990afe02982ee806300c411fc8af193d037e4578c9e806300c421380c90b5100c60188aed14fa22cc572852d15d6155c0af86291082217c224843f088227a430286b911ca1f440fd877b08d22dd415f8a9515362bac22080df0fa2112426a84a717061e8c16a852312b618b45a0880311fe1e0c175890f0daa0254305828f0d5228ac4b683c5047e1e3a291ca2b1126148c260485f9456210426a8cbe8fbb2b945768a7d0f0a260c0fd8c788f1f017446a42bf8a5a2bac0358319057e11043e8881e857f28ac42084d5197d00c6018844b089a1f446344031806225e415f837c8eb718e45f842bf80622104515880915ca07e41f9848912da0afc4d489e90d4a1d6c45988b1116a13641bb8aef09ea27b45c189b70b8e217c061475b945621040fc848913521a94404878f0dd22a743ad877b0ade21845778b830b8d1e3e0fc87ec86d31f441fa40318062260c575843d0fda32d2018c06b15d610f418b8a2b108213540188a7d0ac622cc4f481430d5e2b942ab8b210cb207e42a8813905ca23bc3e88b7518f214e414788870caa0da403b403180d62bac21e831715ca2bac21e8a2b108213544b3855716e219640fc89a913d214e43ee84c902862ddc1c4878f0f561f440188b75169e182c142890486d32ddc01842758d56278c313426f84ea09ba06bcc2519260da406b827717552ec614c86a290f3114c43c49d585222752568c5f100de) (q (ReplayFast.packedGroup 6 0x39ac3a9841d10e6171c3de805911ee394c7338e81157a28ec20f8aeb1dae17a421c8935074e170221cc75d1dc239d421c8ace883f2b8c77c84d50d461554254841e83bb317456f8c6d0b6624c46828d0710ce077462243a78d5624f2161c8b3058e0b2c4218b7d18da0d1c0208cf319ba18dc5708a1b1196233412682f105ee1ca4065800b0a8e34ec39887d915c63b1c4c188c51df20c446a18ae51d0e392c5c888cf15be31746b6863d186a314c2428ba50c1e300c2d283a714c22944791827913d229a40a182c315ca16c46968cdd1a863a1c77c87b915d63b5c2f489e10b5a2b9c7068bcb06c638643a083371c5e397c2d388f717b639ac72987531cce1074740875d157a28ec7708acf1d962a9c73d8e7d077a251c38042c385de1f4404380851726397c0f4862112da16cc19b8e0316be386c5ed873f1cd6169c3a9841d058639cc35a839b00062c8a161ce7f157a28ec31585ad057a0b0a1d3cadf012a0b1c165840719521e4c47085eb074e2754059822715420bcc25087fd0fa2018c01680a510ed0b0e16189128c572b942d88d2d1d8e350c3158e531cce39ec5538ecb1dc62e6466e8b8c97331dbc5d38380971b2b9c70686fa928f07a437d424d93062314459840715ca2e4446788cb02ee0bec1268adf0ef232a41488b8d05222b7c203803d128e0b1c04a88e10749251e56f8407097e1f4404a8946971b2b8465b872b11c20e944ea82cb058e1f444cd84a103ee089a569cecb159d09364c18ef9080e2b7c3bc80d11952093404a82910d86251c29e8a7f171901064c188c51166101c5728b91119e232c77c8ad310161de447f87e30522034456f824d012a010436189471896232429e8b8d874a275416582c70942183c1134ad39196233417885d913063be44678a1910e62b7c31e880b0f8e260450787bd0fce2b9c4448a5114722b841488b7915d6240c0d78ad30fa118762ec863d0c392e1e0c08ae096fb2b7c4628ef90622233c4f68ae6959f2bac76b85e9159d2dde16383a4833300fc48441978332065c074458b8af2162a57acaf5075112ae77c84a90956207a5aec40b01162d744b783a916eb02844ac4b71821a1dca5aec40b01160e92579c2c515e50ade29f83b9056d2b4e163831895a314ec1be83a494af22bc64f4a3595ca07e42344927924e2baa1b6c5110392013c1b64a2390860eaa028c1c900a20e32503c7e716fa1f8a20ac415140d27f659881c293db102c5ce49c782c20e324d3c1fb0eca1804572467b81a2240a08ac66f022a19ea4cdc7d1128e0bba4bbc0b304be259e4a183ae92bf260c5e845478a8e2b4a4aac083185a0eb212cc25915c924ce3be8aec8d8b1d9453f86c489b329f426c409f8116027a496caeb0f1a249e1728b20924739b43a9841d0eba1dc421a86350c9224867788ee114762af4487cc611d01238629e853b0d85133629e8a7f0a5d131650c8a0488cb33c45718ae119ba1a8461040af815e119205bc4c5099a270a056c83f044202dc0568876917724b44998af8912720dc4ed448b95ce133c173834c838b122c38281c511231a3472544d38ef2134a446c4ef1805218673e8aa690bf0a44395822286730b2c19c483f815202c443b482b9486013c2cf48078522089a1b2c36516651f7614489fc8f671abc4e347a1812225ba15fc6b1057d1d6e0e7815303911cde045896e8e4b29fc36342678dd6099c2ee47138eca0bc43be86a710551b1e46287f88d532b8c0c084d5082d191e068892115bd1896360882a8b570a242f88077028217922ceced71d9a3b743928ef30b3909be1378aec8b1b2b8c26a8057176110565cc8a0482332b7c04884150232039a1d3ca35074d02060518a350101151e3948ae319e633ec4aa4081814602041d341dd8e6e0774571450d852207ec3f243f992da25a41fc417b85e617c40bd44ef88a61ca467d8c2b170d13ae220843f0fa1136657688bb0c0913262058aae8967286c502409b95ca183c2f8809a895f350c4cd44138c721f8a1d0c41315bd023600684bd011a1b5a0f4cd051a0e07a457086a115c621ec1d0448983f61d9460b447d95da231430c447990062be221dcaed153a2d7220bc1d3009e14421c3c37d16390c16323830486e734b45728d430b62105a19bcd2d15ca350c2d88c0e865703443f3432997061b9417842e98c622f6477742758b9e253a018c31b006109be2a8855a841f2bb453e877d0c09082e576850d0c4907861b9888c82df136463a40e386a2038c1a6416390221c4a08fc70108f103860a98922817f20fc31340738ade1812018c0310946083a035cadf0512312a018c06b017e14b4575820f00e60f9c18c83f10c8213545768a7d11662b9456f80310b7a09d40b14073817e14b45758aed11662b940af84d5091209bc23e8a2b017e14b457582e705ca13545768a7d11662b9456f80310b7a09d410785790aae103c035845f01c202fc5768a7d116613542968aeb15ca2b7c01885bd04ea057c137845f08d228ac420820f0af2155c0398031066e0cac25780bf15da29f445984d50a5a2bac5728adf0b7a09d40af826f08be11a423e8a2b10820b9c17282eb041e15e42ab840f023e05bc25785bd081e2b9449382e9087628742f081390f561f343e8885e823f16bc04a811f02de2b7c068863d0c7224243be832913d1047e0f084d515d6) (ReplayFast.packedGroup 6 0x30d419b85b1012a300c2718e030be62d7c70d8e5317b61cfc73685a70ea6038414880ad1022010c001801b00ba21ec35a8c45187239fc22a8a61157a1c0c791842b1cf62a9c243832680872b9457180ad16560a5440880e11166392c0208df91ada33744cf80cb08a6151c69d87d9186a138c6a18ae1119a232c4628ef915ce0c6c4678adf13da314c5d28c0319e618dc0ee83371c062d7c5ed800b0e621cec70d873f0b4e17cc7298e6d0ea6025420583a71d0e2e440dc829115be025477c831b13da102c5708a1f09aa016402a85eb133a1de44708c3913aa0e941d48813174232f436e849f0286040425184210692010c050804505e604a405a812708d60f4434041b983720e945688ec70a7a14fc2a08f23130610742ee86c30ef215bc3ef8b830b8e1ad47068e7f0de62af437f8a3b0e0639ec55383268c0f1444255c9d30dc506e6421829111662b7c04a88c51df22b9c18d8a1f15c613545728b91130606e447083af03f6050c4bb8501012506e64c1884305222b7c04a840b119e27541d48143020226a45288c3909561b740dc8510815b038414888b31c9601046fc8d6d19ba267c0658c5d08a6151c69d87d9186a138c6a18ae515c2233446588c51df22b9c18d88cf15be27b46298ba5180633cc31b81dd066e380c5af8bdb00161cc439d8e1b0e7e169c2f98e531cda1d4c04a8d2d18da102c50f8ae309aa3a1c5c880ad00b2013c02a85eb133a1de447089d5074a0ea40a1884302020ad42f88161044e07e43078f230182037476389ad1cbe399c20e8e811c1a2af43798a3b0c0e007c47781e9186611ac3af89c507a23b5c2d68ee1128a18aa056c0e1052222cc72580411bf235b466e899f0196317422985471a761f6461a84e31a862b9457088c51df22b9c18d88cf15be27b46298ba5180633cc31b81dd066e380c5af8bdb00161cc439d8e1b0e7e169c2f98e531cda1d4c04a8d2d18da102c57184d51d0e2e4435186e10aaa12a425383690146397c5798f231cce3b1c7408983083a383455e80ad0de628ec73d8aa7064e1bfc45185f70b5a0bf40f489448dc32b8c77c8ae709aa2b9435180e1052222cc72580411bf235b466e899f0196114c2a38d3b0fb230d42718d4315c2231418d88cf15be27b46298ba5180633cc31b81dd066e380c5af8bdb00161cc439d8e1b0e7e169c2f98e531cda1d4c04a840b1d0e2e44575898f0dc2397c73346e19d022af4056842b0dc23c8c529858115a214ec1b489d502860b22370ced71cfe2af473d8aa7090e3b843b785b28c5716cc38088608c0f30ec37f84a08bd70bc45c18aef0f790e067638ecb1dc61dbc1c087051cbe1c02056ce731cea0ef435a83b7000617c4179883f015a08ac0fd88e08b673b1c56940e19166392c0208df91ada33744cf80cb08a6151c69d87d9186a138c6a18ae515c2233446588c51df22b9c18d88cf15be27b46298ba5180633cc31b81dd066e380c5af8bdb00161cc439d8e1b0e7e169c2f98e531cda1d4c50f8ae31d0e04b465488ff14c21de42b78e0d0fc23c8c5c185cb0f7a171c379861300b21ad40708e7f18762af437f842b0e0639ec5538487064f3a1c72f87010e0a3b34771876f07010b0e3aa86128537210c1d2424d97121b720dcc0b1171104b640888fe814716042a88a748103025458283a510862de2020c8b3119a233c4658041049a0bc40968081102218f43f18a5115ce2b94571881105e218f450387e303f623fc148829b052a260c77c86a915be3be41888407012a17fc05185f510860b2c0498a1916f1028e64c83a50a822472040cadf1df20104571812d030212dc46588cd049a0bc417b8983118a0c44459840715ca2e44467803d0c7a028c42182cb058e02040dc853d14a229fc6338b05027e12fa0dcc1b90eca1b0c2c088e319622b9a0dcc2890c1e17d40dc888f16f1020645988cb119e23145c888cd0082093409680a3058e0b2c1788ef90c7a2b8c0c082f715ca2b9c35484d50eb60bcc17e8091064e0b0c29e8a7f0102183c60b42c39166010477c812d15ca232c466824d118a2b9c35488cf1722028c1658ae3030213543ad82f305fa210c178863d13060b0c4d844a19d8e397c3808e7d154e3b2c771876f07021c1421cce75077a206220fc0e506250e9e2bf842507f90c9e77c89f913ee081c02c85d316c215540b08a4c85873be44398bc9040e1ea402c855515d5028e1788ef90c7a00f41888ae3030212dc4c1840715ca326450c88731792283c26e875b15ce129417e8083012214f41d580a300fa0b0c041853d05fa22244d887390f52143456142c3840e01645b0841f02c22bac370893d064e0bd2096c8cb119a09341788ae10b96232c466824d05e222cc4678ae513060104161863d15c2286c5718ef90622101c46489d7074e204414a8793053623fc0fd8a5115be0a4439585ff074a15044398ae7123a135457085c7040e01642ed8313025a039457b8607175e17c44a186cf135e079c21c43a7919623345be824d15c222cc46788c515ca010416184071192275c2d88d2d05e218f4636834719e6337431b8d431c962b7c0ee80950cda35b41d28ad1175614f479183a68873235436943a7868e1ca406585471a761f646a18ae5174a2dac6b68c030b4a002c398848514363b1c2038e8715ce38341b187411c32169c47d8e5f17b6))) (q (q (ReplayFast.packedGroup 6 0xbba16cc03f01d10b5e148805c859f14f453f809513b10b064c184c480b70d5c02d834c854b260c5e241ad835a2b82150c4991cf639f43468e4b0e0109f64bd8acc84f307ec27a8a590a4909ae17f86b483b3137450541d5968611920dcc83312522e5c35e407380e62bb20b1c1c900a22b62094cae706aa2c441ab412797362bb2040c843073618cc4d440438a7607e40a84041919622cc46788c517222334572804100860204094812701a2198457087790ade2e0c2e585d9040d049e77c8adf081602545d081b903f607dc59d81f501c20c8c40f84a3093602b41d4812705222ed2093c10115be127c36e805d025e0284179822105fe04044218ae1143e050c36780a9016a1ccc2e0827913062b9c4c0842f09a6049c05c820905ce152c0b182d283732b7c205809515c2260c5da829100ba054447087790ade17642f54163877e0f0416c4151812a0e941d480b3020201da094c08115c222cc5c888cf130629fc540884315be102c3b280e08103231477c8ae70636232c466804315ca22cc5c888cf15be29ac205809505120e9c40588ff025205dc439863d0bb210bc3e38bf503f6296c528803f0b9a039c50c8081141e150426e8a3915d6060c27584bf05ce2bcc18c80b910862de45c0822b08ee1782094cef915be0a2404a840b066a15bc61c8b1500ba1b0c3cc8128824f2bac51c8aeb0d8218944d286de82473bb479188f481732bac2378b2f08d5024e18d89ec8087260c5738ae515c623145c888cf0126010c05c856d05f61d9477c8a1914fe1a9c36185811352210c56f831b08160fcc1b4834908960b0205cc05500ae01643b28ef9063621cc31e85c915be32a450387910fee203c50c8a7f141e1b0c2c08c6907e603344b683490bfa2c843f78a310c2a15cc338856504fa19fc4db83048087024c3b28ae715ca010c57188cd119623144598b91119e2b7c09182f117062bbc5e4879314fe3be457181810aaa2bac18d840b074e135428881cf0d521b0c2c0840116ca02e431787ee82472b7c3b28ef90302135453f8ab30d86058c2c08c3918d102e65718ef903021d6c2888501075a255420f4093808237e46798ae30086218c206812719be267c67d8c2b1a761f646a18ae5174a2dac27185b11a5a002c398873b1df22b9c354818109aa231418d8e871166392c5c888cf15be317420589ed012a114c6368d6d187e3b1c6018337143238042f98b5f1c36394c5ed873f1cda169c3a9841d03721d6c135804315ca2b8c77c8ae709aa06040dc875b118a3a1c45988cf15be0254144840b1d8e392c0208df919e6218c206812719be267c67d8c2b1a761f646a18ba516d6138c18d8d6d180638045af8bdb00161cc439d8e1b0e7e169c62e8453187e0cdc2f98e531cda1d4c20e8a1913da31b41d385b11a5a1aa446688cb03f629843bc8a510ade17fc7918b8315de02045e4854117fe024c0a18b7915e2210c46a83ab1cbe399c7408abd1476128422a8c8319020494613812302a20752049cae515be102c04a8289143202042a085ff15c63be426a81810eb60c6c1d386a910c6392c049822b15f609741508e871d8e33cc206899f19f630ac69d87d91a862b945d28b6b09c63be418d8adf1ada300c7008b5f17b6002c398873b1c361cfc2d38e6d0ea6107450c89ed18da31742d88d2d10860e6c4d489b11ce60a9473f8c45157a0dcc22a8a3b0e061d7c73d8aa71d963b8c2d9855515c6057c56f8ef90636102c1d384d51d0e0b3c2bc84a30952072416b815f1c422a5c41c8c3b067e02e40ec888b08e10b5e37f8380859f0c6c1f9832706861d9a150c3ab020a0ec40ee426b91c2038404083a914a60404791882f05e6397c22a83bd1cce2b5425041dd966607562fd8ae90da506e64628e871166010c4678ae515be0254144840b1d8e392c0208df919e62b8c431840d024e337c4cf8cfb185634ec3ec8d43174a2dac2718ef915ce0c6c6b68c031c022d7c5ed800b0e621cec70d873f0b4e114c61f83370be6394c7368753083a28641d389ed0d52233446584d51722204414a812d1c1a1bcc09481fb14c21de4528856f0fbe269c2ff8f23170602045e485410bba1bfc3818e81157a28ec25089d710862de44d489b101260a94002850119660bd402c826a82532b7c04a840b11c2038461c89d5075225bc0a08b74824f3be457180430302232c57384d515ca2e44093856d0ade314c654872b0dee238456f82b513aa102c0b0819d035217b40e488111871049e5738ae5008623144598b91119e2b8c77c818109aa21cc2e5863d040e016428881cf033a06840e881d50d52314c56f831b08162c1404a83a70a7e15044708af703f610840498afd171d010e46688cb00822b944598b91119e2b8450f804315be102c022812711962b8450f804314b629442b785cb0d562fcc578412781c2210c09385cb0dea15b419a82b5053e26b2093c8b3119e2e4456f840b15c2233446580e1143e0114093884318a6025450f88730c7a1f8c4078429112e0b3c4c188e1141e275416b814305ba2d02093c56d066a1a74469883081c302541d280ad93062382022cae1054232a42e5856e808735b466e899f0196002c5708ae31df22b9c462831b19e601046fc8d4315ca3a1c4598e4b119e2b7c62e840b13da114c63685470c6e314c69d87d903ba34b45d287310e76) (ReplayFast.packedGroup 6 0x1b9e3738ae0811b004c0464b4795be03445a3858115ce19046344b5d8d8209ca5adc0950a76147a5acc095059e1064177451f83fa276228ccb8310a90fde1fd851907ed145628a851f07e92d1e31e8639168e0bc42b68a02968f2f041be864115ce03445ac8c691716102c3bc81b5131e2a7404a80e110ba2d1a5acc1b50c7a317a5a5c31f13da2b9a5a3c51901a22db447f8ae5052201740214a15942a1a425a1c5610816017259dc09513b126ce4dc89b2966f02ec2f2492b8e0624aa597c8110fc513d60da856d09e90ace18d857f05651b3657082cb096e1b3233fce4b0e0619fa39bcadf0fa21cda595c5d9101619e2591cae70636162223fcee91dd627cc23f8d051a0e0c8c39c8bff15c21d1458cc86315c50d9e573836706ad2c564678aec962314ec2c0843d0a611bce5ef8e0d0de52c264dc89ac93370254059441988322dda02bcae300ae136c4cd485d90862f32376c85d0dda0bd256cc1f915c92b5657582e7164122562058ba08d8b2a74362458b8b82000c44a440994fe18ba1dac6a513d220dc17843b1876a0ec4574428b8a820a2c204858a95a70a243004acf812a17fa566c7790cc12b0e0fd80d10cc12aae5708a2b0b961b224fec0d10fc509961328ae4871b27f41c64aa5887a2812537ce0d15ce1cfc3a08beb09c529b618f84c494d3050439d4a5b8832222a52cc36706c92936087803701e528fe5718cf10d4225da516c7d9186928763fa8c3d15c116d650c88370b69280e436847087430e84409455b8a562d642ad44ff840213fa4fcc019004201fa0eac1d50cd9054e0a98ae28a1711242ac850b06e508a629e8a7f0be208a403f49cf9472283a114c0a904510e661cc83970445271e02d82f284d709ac19f40f795c62bac32c854301ee01ea418c8311ce526ae20583688e7f1cfc7068e188c6f114c31b489382be224a4cec5770afa2bda4cdcae302be273a4c8c83d13c220e24becb471805206e18f886f10362b9a4bbccfb185525562078368928f22cc4724945812a089c6148b66926325ec21d4757909e27b2287c559119e143c3ab411595be045436e4929931e1a62490cd4f1ac9244e30b84b292172e0c5e0473996961ce2480c53d012a0e922ccc59915f229c453748fb9436282a47aca1b1415165629e8b090b2a031a471ca7d180d234e50c8be29093050c50e8b9713590f3e26e84d514150aee0a188431351054e0a981cf039509fe30a867504fe244a15ccaeb10920aec15c83ce82c7013c0e981cc80f72b940af805112e632e403d81629077057c02c883b0aaa2e52458cb7f16a9224e4498ae28fdf07cc0df87ee914728e4438489389b60e32090c12101cd1ede2608b768e9b2bb42a8839a83af2b845de8a1b15c6072c0eb86ca8deb31dc57642e182b21eda162c2c505c1075e0eb874d15c11aae17885c30de91246224849114590e5657384a509b60e54355488f844e08ac29e8c6a911b2064179488b812a14ec5bb487b97060b0242fcaed0ef210ea41fcaed0ef611f241dc05909ba1c7c1c6483993622dcc4d647098d5e1c2241ac9ad04721ea2377c86f14321052221c5fd08922bb421d88c508851b4636885b10ddd1afe552880f146e1afa419cab3079a271a19ac33515d920c645d8e74904f0d6c1b0807e90430414094481f9472280a3aaca1f0ea9174646685d0903302c405481ca8cbf2bb44c783368bf3204432f447b95c21fd4413447585ca17e2088c11108ea11ec4e147cd90de2f023d9c81103851e8614984b5143221bc50247998d5e1b223cac7a912f626aa221c44315d51e462298c3e8f0f394c6238c248f032bb4236855916b51dbe5a78b80893f102c24f476792f22a023adc1750b861ef2273cae30bae1ccc27343c193220f023aac86f0829072e57181c91622072a39dc1f90bc91ce6433883b03d11bfe4c78a3914150cd64c183348def1ad4001833e82c7058c0aa82f28deb0e0c238420f95da22cc107433594fe0e02146c33515d90a0614682808dc728ac3d946e1889a13b2361c53d09fa1b0a36fced713763b62266c37d0b021332355c90b05e50f8e5718a3907c51a3e018841b15c109467298e6d0ea610743ae89210d1d01e603c87cc849f0944127469d954e19fe63d8e7c8c67160418d86248c5f2bb4644852a8c57050c2b1462586fa13222f9c2910fcd06e62a881b88b932b7c27087a105e516e60da818f02862c622d9cae309a224022d0caed0ada18620eac45303a90636498818d15c115662ac8aab15d515ee0f981f1191915ce2d88ae4881b0bc42ec87c6873b103468280cb133e337c66e8b371a0d02061ce80808ac32d7456f41b983722bb21b6c36d15c5026e00a809a8987130c57140a3887a028a2a3c99b15bd13be2b084ee84a72bac572815704a602ec10445258ac2223206bc0d715cd13d60d58cae894322bc62b4417882e2b8a046c1ff011911c64be889288cb1fd442f441b861632c2149c41b052510e62bd8aec8853322c576441f86223262138c27115d90f064588834877f22cc5f443ad89ba28fa1cdcaed0b4214921c0caed0d862e44302437394da2bb204fc385013d0c7618e8820864307dc63840538642014a18bc445062d0d5645a8780867f10e47394337959a2bb2193c179036a2bb454e85b88647007400c81e8860b008c00f81e885bb2b7c57087870f2a)) (q (ReplayFast.packedGroup 6 0x2e9420580e11d0e024c020827707f62b945c0884318da033c0a889d5186a203c76388091092183c40c819d090a29bc4f08c8d0dee0b1c66e85a70e720b6c6fc85870e8e325c06b413190222db45728131012a2b7a098cca90ef617545c181fb02b2089413085df00b204c20acca1f0286067436485cb0ade20dc27a414f90222b9c4c78575039201640b08b6d15ca04c439587db15be0c9c30c89d5119a050c15a85ea826332a42ea877b170617ac465884b0ce5039608f859300ce204406f8ae715c600c454e84a9093615e42bf896d07ae0f741e3842116da2b94098805900aa0394148872b15ea2b7c1d486dd13aa028444640e59952175407281fb0ef607242f581590002303428e413195ce2b8c018857501560394148872b15ea09341d440e5943e32a42ea81fb0ef62e0c0728adf012a0ea41d28101108617c427a835317ca15ba072c1a1033a321457440df95c62b9c2548b4d009e28042ba83dd078e018c02f890880cf047c573859315c600c424984a90936287c4c78b4d0af215fc19987790ef62e0c5728a0f146e0ebc06f813101ca013c288806706a20f5c1e383a481cb047c5a684a90b260ccc3b28ae501be15fc2bc898f143e126c249877b0ef22e0c5078a37075e07ec571814f15ce00c45a682910e5602cc56f807f08162bd41d183d701ca20820a7c7e70ef218f4577856d140504c604a8ade81bf047c2bf8579169a263c50f849b0952124c2c983330ef61de45c18a0f146e0ebc57281fb15ce2b8c01885810a7a2c5c29f8759066e05e42e588cf118a23fc14887df15be1f14205809300b20eac28885c701be017452183dd06a1037e13f810506ca053c098894302ce2ba406f427f953a0d441898cbb12da039413f85f1128624f21d7cae503f62b9c571884309ea23fc14887fb0fe61cac3ef87c509de016429e83af0a0226c44a189e50b3617c41b288290d8113be2b785cb15ca07ec5738ae308ca13bc0a186a9009e1b3c0f2851089df2b943b281fb05221cac3ef80b30f8a13bc03f46c186022cca277c0590a010cce08f8ae70b262b8c0188e4b19e62a7472f8e0d143e263c2c08f231ada2c7421d8327070218645d286c313fa1fac3f18e8700820a443fa87fb0fe61cac56f8c5d1a5a102c04980e1073a0ea465e805d0dba31b442180a1066609dc35f8aef05e607a46fc86b715ca28b43ec89d5186a050c0a0884914de2e141e88ec719ba27742d38d43191a13bc33688310e8e035e20e80d68b27047c4c78581114221b4439856f0b421b042c948bb80aa038a3acc56d066d166661588eb171d0f964b183d392a2253208fcc53131e287c50288730b7e15bc08f83c707ae0f4c54e8ba7143e263c502887314161b0c56f80e110862b946548adf012a0a444ea805d0286010c2d08b0905690e1e45388eb0cd9047e4c78a1f171a16fc502831f10e62a741e9838715bd035e7068e011c2a29047358e7f157a2eac06b8e5314e2399c24e8e7b17ce047a1c3c40b07f615bc1c343d3953a2e9c4c78a1f141628dc50288730b7e1a441f283d30ade03443ac86c316be1fec3f9872b15be0ea445d8ae5175223342e8824712ca16625d4c72b10e6287c4c78b83175214f447089b507692ea64c783a513aa210c0a1884913720ad25d3ca1f131e281443985bf18bd2e962c08aed131e1b0c57acadf0e56102c57a4b9d887e0b9c46b479995d6133c05c436f95c228ac3cc436586ca0dbc2f8478f986a29ba1b2c3650f1d2e6e5558cb68d631b443ec4113889e042c089461195ce1ac430882ee92773b1c7258c7d17ce1d3c33f841d1cda243c5538abd12752c462a881f916212e6631b88a68f33172c3cc46d984ca1b625cacd41114d148e268852297272b946a185b11a96329a3c0caeb02be19643c04b8f868e30ac5e38b1b18fd2e1e66e8c7e96ef2e2467d8bc7147e337c63f4b7195c233743508ca09633194c60a8cdf0d422c6466e4a2d8e5a28b25a5c65d0da21cc43ec8b8e8ddb1bb4571483392fe20ca2ccc97b0b3110de5c48436948338c45ed47439c622f7239fce310e8516962d2873e9077169470d44e389c61cfa39bc4e31c351ca66b18c02873b0e7469c470b873a34ea005c39d0015032e0658d388da3032c69d465d8196002a0c6c18d0cb919b60c6866c8ca7063469b445388a6194a34dc4530e510d1e1a386528b7320ec57140f781ee2b9203dc07b15c513be27786d089ff005439b442d89fe2bb21dac3b515e110360bb85b8875b2bbc206409b8032026a16dc4ef08590aa64378b4a852f1c2c16d8297075a1a6c1548a4094db0c6c536427d84fa2bb24fcc01f13f124c64988aec89b31364576490194fa2402545cb7115bd23d64c188f4944f2a2c51349cb918a272a3adc1770eb50a961528aec89eb05e427a455b8ab62bb2170c1f505c117ce06885f2878321b41e0438392d20e0c4a648c38ec61d845c1486b90d611c646184708f332b843fa87988f2333cc1ce839f16ee35b459f8c350f222e1a516c7311459160e6468582971f30d459f4a2d945a2cfa5c6ca1f10de28125c4c3470e512e1e69d8d370cd52df66b6857116fa032c229872897032b946a185b112412df66a18ae5001616c439a4b77801634ec3984b75873a34b40058d390e612dce43a8a0e96d700c45c34b67852232a2036c06d00520bba5afc7f517c1) (ReplayFast.packedGroup 6 0x2a5a08cca0d02321a6467941198d3619740e486d10e62397c57589911d8e392c7068ae70bd23b5c31b8c150cd630d42428a6f0b4e067c0f886ad13c626b44408df90231067e34d81c90da218dc60a866b186a160c5c6413981c60c043778aea81c70c045758adf01c604e40cf8ae682730c0456f80e315ca06cc09c8ae6833f085c10f8841151e068c2c9819f0896113437087d106220e8444c419f8d1e2864586840907821a9c0cf41a39082254c0d141398636164c575805918d20df4205840101a203341d381388367038c4a98841151e0c04457860d17f62baa0d1c21f042e2864437889c833f0844551411991fe1e1a071cae515be0df4573831b08160c045758059033e0c04575872515be0df4573864115ca0c6c26a805912f2061408c82f706de1e840c086a90a22281c0e780e31022112c22685fd16c21f441a58561049222f429981b30f3504661808aeb10de11c456f8ae70d7e06144bc872512d2190457284d500b22dfc27285110232063c17c863b048e0e0c166895703462b7c26f844301c5068e57083c50f461ebc5438a3108f1067e6348401074e034406680cf027317f418d84d506fa25e45f7819f030210cc09c8510833f2b843fa86af18a62b144d08b9a827312d40cd8b6515d204e42a4865482332dfc17887931065038e573831b09aa0df4256839b0a4e067c0d1854f16ca046421080e30f1511de3fa87088813087c33443c588162b8451586af135202544df4301878a2104547840915022b8456f8301087a11142238ae715be1ed4584430186022b9a204cae50aa21ffa1e2cae50aa21ffc1be840915be102c1e28adf15ce2b942a887ff14320c0421e8445088e2c244378a04878b2b84540884310a90c0657285510ffe0df4204805919360c0417d86a715662bc438b89c513c22b542fc8b0886030df457285511936102c02c83c506fa2b9444385330a6e15441cd8c9b063a136c3ff8409143221bc46286c7116e1e044938ad50a860bac3398a210602033404385f9093d0f1640980d117de1e4c4f0430195ca057c0bf82ef0de20f144f584770f3e16ec18087f10fee159a3ffc44913060e6a3daca1910de281211dca8f10821ffc4a988af047618343da479b88422ba2291c31b0991137e192879a893f28640af84df14e6148c26243c598c60f120a7c14f06d109a65708cdd10ce127a0b2c16517ed001e134800697532bb44bd856d0d892e9e62888e8974b37e43c347578de6394a04fc09f0ead166667d85989727169c5c6cec71cbe15ac35a8b6f0e8e325c4958c548f0f38345738e4b1c0228fc70a8e6b0f0e1d4c60c47d5837a07c43ea4b778eca2bb247fcd4311fe2b925b6c65311d630525b5cb890d622d344318cdd0ca62e4a295cb6515d2152429547258eca1c925abc70f0d952d3660a8b928deb2bb421e85810de92d2618d84329637392c63e4b17984a1d0a14dc8390a7a0a6a584c7d118d12bd650c8617140901b6223806c8e971d2c35a4a97992e24aa520ce73077639d251fce01071923fe60a88fe941f3054628474b8e9620c2201ca7f080505be1aa816e93c3057c26d815884ff0c6c13f438d90760e324dfc84315a126c66b688e884a3392c128497f92fe2aca4b1cc3115d9257657285f1118d027657280190139101e25b84071491015e5718b6b00ad1dde405877719be07221a3cb89068e33ec66f8cf310161dda341cae30e661a0a49ecae51a8616c462047879cfe243c1de8786925731f447c8a40902b16c440a48ff9a9623a62d88b6e8b8f171c553427595c228ac397887d04ea0bd2450c4e712b922363208bee90ab025447448218fea275204cc021003e006414887f500ee2b7a03cc09900f11f8654c81e88fa7074c3acc04f00e91cde70087368e572bb460f84288dd72b8443e82f50b9e1b3a361c0d107e91b0600782010271193e701864e8cd3085c44b43118622103c2cd45df8eca1f4a2e3c92b0cfd11ae57586d516ae11aa2cdc58106d1164e018831d15c102ee05d8c86881314f4204403b95c2060425b803a8b0f3ba44f88eea8aeb1bac573434f869e1cfa28ac0cd134513f63e5851489eb13f428183f289df072451f8cde820f041c1a6449f98fe229a229c77b0ef22e0c5e0443b99e22dda1d7c739114d0e36520834f9c1a385219bc31316920d3a02fc05f0056070a199c2eb0dc90b0e56f840b0bd90ab64df8bce84ff0c7c42a424d83f620443f141138256044a0e4c45318562f1c58d8636833b0c2457341678f16330c1794159871a2b8a0a7c30915cd04c657d8afd0da9039629e8a7f0a55037e2c088fa81af025424f40ab8b9e0b0a033c11f0b023c8c6b685790afe263c50f849b09522b9c7068e5f153a164c5718cf30062002c72580671022037c6298d2d01ae0e7429e853f11c21cc419b8ec715ca350c5c087790fc21dec3ed88cb118a01042f485b1186a2e0c3e28e87090a29bc02c85b90b4e15d40558ed7067e1d1c20e875d0ee210d431a86491de23b8451d8abd1cfe39ac3348c6d171233ec2cc8d351a962dbc64b8c7d152e30ec574804481af047c2c980670952126c5a6858101ca053c098811f0b02126c254859300ce204406f814f01ca33cc0058d2d073a1cc45738ae30062392c54e8e5f1c1a287c4c78f231ada2d3414882ad0ff61cac3ed8adf18ba2c7421d83810c32))))) (q (q (q (ReplayFast.packedGroup 6 0x11341be8b090fa20fe41ff83830e4a1084212802f03020c7414985fd040214ac043834b0c4219c430f866f1022072c1b68249000a039450c87d50d0213fa017c43308162b9c18d837d07060104225844d0fa20fe4584811900e211245728ae10fea1abc0b7886b14561d6c1e88b7f025e062402a802f007e1b22097cae1025e203c3e7412f95c21abc3fa844b089217f4100808b06960a6c3108a9f13ba277c33e867082330104575843d034901065728119030201045478355108204bc573803114322d241df81a512f20f040d98a57191e18f44398207007e06dc18d840b06fa14bc20083a702a504be020884106aa04640c08ae515d6134450c8ae70b2606942a18ad5124e0bac128876513061e0c5e68981076204bc5fc4251834a08043a641538a6617ea097c63d15de1df45e6404182320604431843318da2e245728e4b025e17a41cd876514fe1c947438ae7063628645a4841b0fde06944798ec71bf20df45a38b130ff2314c1328bef0f2232346b680cd1cbe010466f86d119e6094463f866b0f26350c70688ff169a31740a9864b1c02169451f8c970dee30ec47b8be7069e1d3c7358e530cfe1c0420e8e7f09322a9c3828a3b1d961d7c771859d056a16cc261819b0d810e6e5728aed06fa14ec29743838c821b0a097c12f0349073e46281b8825f2bac2688ae50a860bac32c837d023213340c08a190b46102c097831b15cd04be45284b115ce0c7456a842d0402260c443853319520a4409786c10286073c4b6896907f9073e18e837d15d6102c57889a913ea23bc4218837039e233430d80951232162c1d541cf839e18f4217879300d1073e18e820106fa073c17881bb05f627bc04181f0825f2bac2ab837d0526102c0f8859b0fa213fc44683ff025e0e0a0f8c31d0789073e20588b90efa0bec57884bf006e235208cc11915c221041aa8a8f0fea1abc5558a2b0c2e26a208cc44308162b843fa86af155628ac08c844308162b843578a2b15ca13341be8b0d1086215208ccaed175207c453f897b0e4a23cc17d8545119e073c5788239073627042e0861515ce04642b2444395ca0694575837d162110ce0d2837d0a462b9a05cc559195a02e2204c59306361a3c22587c087b300f425b833986b60ce215ac43d12f21354173831916c6210c15a43c595d61e3456a82ee87732b940d28ae117a207e4224853b04dd0ec6572889300f60154100429b853626ba0dec67f1cf62f9c07bc1bd04d501a6572855102be080465c80f700f61e340348130875f13ec3df43a1809e27844088a06873708e4532438f9292045c4c941b795c2074414381b6870706043cf8ae90b6504e644d858707b204e219dcb87114d0c461d78baa860302d436942cd9dd23bac432848118890ad64f28838852712d414942658eee0e7a128cb8f18ba194a123cca91186105210fc9850bcd08766a5865301c6305210dcadf081e0b1c25f42179ab209946ab4205804600842ba41bd837606f42fb41f383e608142fb42118032006c2ba41cf8816073a0f8caed12f61b120e7c09514461b8a0d9c071034b2bb43b2833480e301c40fc8ae483472ba45b2878b01220ee41d4416f92ae289a09ccee91dd6226c49b89f10cf9038e1828c4481071f44043407180e20c0457580e3010504664b688f081072a3c4bc8a19148e1a9c0b78211140901c618080e300e2020c0dd81bd0bee2bac5738adf18d235b462e869b043a286410b847719be0724368821b19060324636848316da19ac61a8e0d1a0e175c6798525192e1974398848514de328c2e98ed71d8e3be42f48ae502323c9472581bb037a17dc7068c6d0a4a325c63e8e8704a223dc3258d42823325e450c81a28107038c18086ef15d501c61808aeb01c62b9c4bc8a191df217a462e8adf01060c0457580e300e2084450c841481072b8466e87f50d5e1d540e48b571d0e31a44648cf301a203246b6863716be31b47928e4b0d362d2c3588c3514de169c6a18aeb13223b1c7068ae71dae397c04181f110ce202447f88891749020e6468b8d16da352a038c30115d6038c4bc8a1903462b7c09c830115d6038c5738c69019a3c9462e8ef91c96218c7438d6d019231b450c89791322020c038811902fd068e3b28a7f0806063c0d0c6a7056a30bc0cfc9b915e1046656f840b06fa1fb406e8854810738345738aeb0d360f3434f8cf31a86323467d864d185630545b58b4b1a9629bc5c9407186022bac071813915ce2b7c63480c915ca35b40688a190232337c038871b141221b45ea407181c60c0409c837d15be2bac5738c6901a203246b68ae50232337c3fa8e5f143225e44c88ec718da3a1c4318e4b1c1a3be42f48ed718ba1a6c02c8cf319f630ac03884dd0676283422e8e210ec61fa43288d430d622d2c6418c350e8219345b685a711fe352c5c681f1101230243c3407199e626442b58ec715be102c1be85e9082e144413581cf034a0684038819f0faa202429e80e51086153c50b80830345067e62e869b10c633ec61586d11c96197456f82f5191a30ec17e864d16da0e3c1798df9061212940cf41a387620bca0cfc2cb189904665758a1912f231b474388631c963be462e81190d3619740e486d10e62397c76388631c1a2b9c26e871f19e6105c31b826b182a19ac61a848514de169c3a3841d103a2af473f8e6b11fe) (q (ReplayFast.packedGroup 6 0x264b58008866f0cdc573409b8042026a072c0e5163101c60728cf30c9a2c645718c5111d601c21a7c53b03f209bc588834e83df350420441eb9a0a341c0f581ee8a932bb45388a950d7115165088a3316e50016002825912ba18842a945378daa14ce09583a28a5724742ae44b195da232c4c5837288ab12c422a452589b613c2291ce0d0171100e2ee84028a2b0b1c27244ff809e2cd2072c0e507a513be57684ef0d7913ee50c89ce89ef2bb454e897b14fa22cc1b944ef972e1a4a272c37b063112c62588be689bf232c50144cd9552224424044b5930e2812258c2050e79127e29985490ab512663c6874c834325e40d0448790e62812240c7030d390996630826488f3305c1d48cc5074911de66e8ae11bf21bec5f3830510ce30ea238c105074511b63bd88cd0d790db66968ae51a8616c41b68baa841715bc105445d86c20cda1b5c36b066d115e5188ac688a334b466e807116de15ca07bc21101ed110e0f4893c886f2e0c20a44338b6e1a62216c6150b210e36701838c883731f44958205042209dc5b7440999e210245714411918a25a40628acd0ef61efa204cae119ba1a845cc440793060ffa174c53b0aa20df45e1420d9d9a0832091cef10245083676c876d1dba3bcc106843505d2080a201c93d17cd0fe657283f9174e236403843ff9436282a1fcc8e915c90f4e34d84ee877f3bc47658edd02470a2c09143b990c23b2c76e8ef3041a10d410186311dda0a6c64e8c3280132a6c00443b1943e2e0c50243a1840610d2156cbb31df20ab216bc2d703910e6e77c864887070bac0d9417182e21084208436d914e1f841c343659d8e216209dc3b702750d3e22484b2868f22a4514434595d6057c2a8865914e61b6a187c33f10450b5e4758976856b074421a40e5971e23ac07242ad84023bc415684508563174417842ad8c920742143cecb050d0a6e3838eee8527121c3af428b94761d7a143ca3b1dc509967368e8084a339ac3a8424f8cba1cd2123c65d0e61002e005873084771cb4398422d9e461dc2106cf230e4d080e791863484033c943b841f19e4a1c9a0e8cf250c6906f626d83b0836f14f453e8b588367156415641a38ab213dc2ca419f861e101a0c6c0130a2905fe4498ae282fb278457140ab81562b820bdca5906c9026e006809a82f3093c572416f973a2baa038c071031904be25a828a81732a5c57340718392194a034c0b908d9001e0e88287052a045c003402f80d200bc0bc8071151e25e450c83c1108221cc5bf8aa3031e1a9c4bf89b31891039621b8c2a80e3286407280c918da034434d807110c600bc0348979034233cc67d8c2b0da206941be840b1c962b9c0bc8ae51ada17a477c886f02f638347438cdf0f2218dc60a866b186a29bc2d3816f1bf23b1c4c88d4311fe05fc54b8e0116d2394c0be886d10e62dfc4bc8a7f0ff204bc46686a712fe067c624417d9e4a248c76b83a11d8e3a1c6b6869b10c633cc67d8c2b0da218dc60a866b186a392c47f8a971bf238045b48e531cda243c3a984571cbe05f20b7c02f034a01c4034817b15ce0c7401e816e834328e450541918fea32a2072c179005e01a44bc887310da2dfc0728f2514fe1fe409788cd03410396072890300e1039672f802f034a01c45728d6d0d36218c0bc886d10e62dfc1be82a918da0d1c61586d100d225e434c8cf302f6337c31b8c150cd630d47068df9170a392c3c88a6f0b4e2644763886f1d0e1afc2058ae71df2350c47f8a971c0239ac3a9841d02fe2da40be8e53042224ec654869101c905fe62e864b190632042bd8c8d012a1a1c3d486ad053505f66fc8ec71c962da47298e67121e06f44c4417b8fea091a0bcc069005e25e450c8a0482df0df4205885511160cc416e413b925e16b2097c7650805022e4b083d280d301a4038802f034a2b9c572835514ae05bc09d8b53025e102c50c8aeb034a2bd450281790c7a112404583fb140e2c84408834513c205dc5fa413b82762b940978ae682df21cc5c186170d4e2fb209dc069034a2b9c52b8c68825f01c418e81a502a60804575815f0aa2033406887cb0fa224b40bf8bef074204ec1798a0702332044631408b95d606942248985130e2c845778bf50692281c40889e080d32bac0348449130609c4572406980d200bc50c8b2480d301a44c1844915d609c4572406995d601c40d28ae715ca054c03487d10f9605f45df4069805e01a426286970bce21cc38c88b117e901a601781a500e22b9c5728a1918d2046457584db082e15f42bb831d06fa102c2f38a05063e21cc1fd8b7f08422d9c09784450a2613e43c6806901161b5c2b0822f0459054e575844515a904be57584db1642249c1a481a30a2104660178a1915d6057c0d2855100e2136c18e837d081605f459885e7140a07c4439801505f2080c045808716fe2e0c0988ca916ce1a9c16b84bf03220a6c5a7817a81cb1fc43fb883080e300bc0388ae11192286c3fa8415041a313c5bf82b10efe1d9a038c02f034a0df45758ae111921fd462787650ec601c430b820d077101c650d86af096608345bf82b10efe26a2020c6b50e921d2a017c02f0b020692017c1a5008200bc2248ae710822a3c50c89a90d4e0d54225844d0fa201c452b840880e331a42e1823a805f069457384d5063604642058041089210cc57280710896) (ReplayFast.packedGroup 6 0x231448880c50ade212c5758b10825707e414485810fda14ec53583890bf903e656f840a81370c6c5734049819e0122037c40b0085008e572802303f22bb446281fb15be24c42778aeb0ab2057c573831d02de183a011cadf005e0a24573831d02c62bac0c186f5118a008c00c801f004201dc29e809b15ce2bac0af818315be0c74177816f13062392011cadf02c62bac0c1819b15be058c575818315ce0c7437a88c502be135418d809502161124564802309d603e40a1802f15be058c575818315ce0c7437a809505ca23140af84d505122d44115808503962bac57382e5118a0c6c224843d1592142c30282f90daa05e408184670ef204ac037835719b20f241d541cb8a86260c27840f995d60f6c1e48a190e12158c472813080472bac57382e500460d5c36380f908ce142c29e8a7d06fe285a0cdc19b012a2b7c01b828903960f841e480e883972b9c0278adf006e135418d828906a2122c03287d101e1066e0178adf05e60254569409b9306239404d410b95d62b9c172815f09aa0c6c5128799039e042c3bc877b06ae33641ed83c915f502165758ae705ca0c6c118822f11ae119c564835707b602120b1c6fb15be2b9c18e83bf09aa00bc144818112f602543008227044627640a1819b019a072c276854d143208cc117856302c6102c0a841cb819a13dc1bf8b4283372b7c0178ae7063a02544ec82890446089c26a831b03020bbc390831b0b0213b42fe8531095a08c411a81850336072a390c4f7081613040a883a5009e290c06085888df714f429d855b8df62bb222ac019003e008403b43bf805e0a24576858107122b142fe845487132bb40448389019a153411382370ab50e862248aa481630efc57540a9816202a40e3439b87360e8476c471b8dbe26b238bc4bd14b51c265858101120114fe0c18ae482d314fc113816907511c1e08088548d7329c457644f195da1ae413e84f105ca2baa381c8c515d91bee462827c8de71a8457146c1805e34b46368599101a1b0213bcd2d04ed11761d4805d1542256222cc53d180d012e5738ee91866116422d804b08b91bc65c186e3900a0eb228bc91f12ca145a13bcc0b04ee19aa36cc23315b51aee3d4887d05ea1aec36c44ff89fe0bca211c44f0846044a370caed059e09f2017c02f15bd1b6e4bd88e08daf02b405d4651971e2b8c67886a10ca11b4e62e864c8d8f04a402d8a7a8d8b2af4733842b15520e6a361c2910fd50e6e621876d045a0e6c21a44d195d6134422089e68d832dbc10b46af85220172024c3250312012234ec1c9101a3004696869d0c6d048601b81208d5b0a244ca80948d4f023c08686dc8d3f032420586dc8d3b00bc6784691816a2cda347c40b10a9076e0f181da88ab0b8427641f397ce07cc22a467f805e22345714671982219c233ece0d017119c658b8beb0ad5179e2c588f90b0d10ee10c85e683ab00bc6788cdf18da31fc21d8ae31ada350c0ea466b98220c3e2eb8beb18150c161918305061d0cd657682c1066a21cc43687688c93235436a439b840619241cd466995c6202c450449f893e2bb2264c4c10991197614882d88ca70444329464f98fa193a2eecb170786164c2ee4655969e194e57582090f3215a60ab892481df09ac554409181221dcc07782910ad104e609c842d126d09b630a826d0ac914864c685208ca331fc2fb464f8786302c13285dc8c1301841a8426984d22b820eac1d512f9173e08589c683ab07544228c0084d3173c4b8421d92a6182447e40e398da337463f826901c507566368b8f0439038e63688a701c607520edc1db05e50c465c1846c84ef08140f9827706210efe76b83be8c933b1c42c43bf98863b1c2f483be85373b1c14d400b8c6a002a31dc39d001518d616b870a8c631664385460d85e22e0c5e445f7941e23a42fb46039ada26c42fbcb950e5109de102821104ed0a8672f82a08b272094132868d0b250a862a982651cce0a821b2ca1914150b6e55e836485270a4c10084351d8e0b6a21bca19086d093e6a18ae50b62093a2f3c8250bb90d9621583648bbb107455e85ba87ff28e44bc83fe856b2c5c12881f1083a392c3ae868d05690e8676385e905160a1c1d045d78c9e1d5a16dc28705b5160e34685828ba73b1c2f485bb97660a2c1d0c22d0b5a0e82156cec70bd20ab22dbc93d1821166e55e84811766216477684ae8b2b11fc1fc44af8eda0e6c25741f1962e302c1e1826503e1164e7258c0a893307e42a88585070a1262257c59b0b2a10d21e1ce5f0b250ab63ae82ac83e3107455e81f086cb310c3b68201086a07441b2839a856b20941008abd078610d2072cd2d01c907c65d9828b03e216b415a43c397660b6e2d681d0831b0b6c2578e0307850036006818c85af1a6c16b83d28b3310ec5c4859887373bcc1cd41f19de207c22d6cef10735011e02386028b4f3b3476e45a39d961c822cece031075166e77c8c1284033be4100422d9df208b22cacef90e45094665182508b271cfc12845918b4e09422c5cca30e8d161e39f87468b071cfc3a7457b982a19aa2b5c6f30e8515863798e548aa7309472a44fb85221f9216cc2d915bd115622a8c2287f31bec57340e581ca0fe2105c20b15d90ba60fc82e8837b06f4571414f881e053a24cc49915d911b64bc84fa8347260c0d1438788da2bb20eac38703a9))) (q (q (ReplayFast.packedGroup 6 0x397c3468c0482c7028c4378bc0820302540bc8ae481b702cc65240a381462b9206cc7070751028e06c8a7d116606ac56f80a315d61604205837d0532036c0fc853b012a2a74573831b001a0ff42fe896d10b629d40808ae701b200c4122410195c221045ad8c73182e2c240b18231046a08dc162800304b10236066808c81b703640518aeb0eca1ba206cc1ab15be028c575897b168e1604205837d01b22b84573831b0c660ff44b68a9d01b62b7c1be8ae70816036457080a315d625ec5a3853d14a6295453f80950e122c140bc8b2703f201dc33086a881b70404017876515c6202c15c8a39079a036c376410195be0df45ad8c730d1e2c240a182c881b7202c54e861504b6147430e82b081b3092c56f80950b0206ac1be840b01462bac4bd8b4703f214ec34783a915ce0c6c63484d508020e9c1fe8a1b01b2295406d86610f260d2406086a31611036e5738adf06fa00bc04a840b01462bac5a38a5509f601bc0278a43164503660808843005e02044d4828f01b2036c0a18353167a188c2f8817b055d092e573824595c6028c5758a9d06fa2b7c20581ab12f62d1c2c0831b0c6631a41fe896d101609143f384e70bbe17cc34581f90a7630a423281430d76185412542af83b61d6214cc00f00220c944d541ab95be102c0518aeb0532008c5708ae700622b8c0d586e90ef2228a14ccadf12d2008c57080a315d62d1c0e780950a760df41d4868f0356231454e82af15be0df43478843012a14ec1d481ab118a008c57080a315d625ec5a3886f13b60b8c56f80950a760df41d4802315c2028c575897b168e286c14c880b00462b84573831b15be033450d83e1039e025429d837d07521a3c080884303f2028c5758b4710220c6457384d500b633345004319808617c427d835314aa2c32171cae316ba157c40583ad0df20a62157c2af05221f9c2ea886b0b861aac5e48a2b0f7a01142e08665122d0abe04a853b03f202cc22e4299839e0df434781f90fc617cc52a808083572b9c18d81cf03f22b7c0518aeb168e05d40d5877b18be2ce43f1853d012a0df4568880b15c613ec14c806f07c220aa14cc09509f609e6059845c84af16646b686d30bed03ce0fc836106b603ca125cc95122d09165308660821b21e46788d6d0c6e17da048c84d021a09841c8835301210876571858d0532130a0e7c67f15bd072e52f8660825728ac2b1411392d210b2082c02315c103e653985f104ad0316596888a816f07e457688c503f624c457581b902be07dc0fa86410fc62cbc4058ae715d605bc261409b8ade2bb2019c2850b2d008e07c8aed00462b8c04d880b0c8204ac0828adf0066044c05b8aeb018a157c1258ae50306104400487d1130600042a2854914c60abc59540b780460614571403381f22bb40198aeb12f62b7c04a810500462b8c20580b682f30a240a089a70f4a2c12019c17915be02541448033081603a20bcc0f915da2b7c04a81050c42008c571840b02f207ec125877903822b942e1818305de00040b4856e82f31904011866115c505a62e683ac82271de433040f995ca008c571837d1622061457540f38be20a245348076816f186c42f86ab0b86173431f409b95be026c576863315cd026e0958105016e03e453e884101361d9456584e90a422884483890d043a25d204dcadf0192026c07983d502260504270809512dd044e04d8adf01921ab407c80b700462b8c4058ae50be22b7c144884114fa04ac0828113012a2b7a089c22b03f613bc26c8775120e1df4122895311f903ce05b80f915ca13dc57581ca813703e405b8ae509ee2bac0c180f315be0c8404d8ae7099e0afc587831881e70f9c07c80b709ee03ca07cc37d15be160404d80f9155e2b9a05bcadf016e18cc57340b78256026c56f80b707ce03cc49881fb15ce014c0bc40f395ca072c57540b7816e109c57340b795be0324144840b012a29340978ae50256026c45e857f016e1a9c13c86dc816f026c56f80c9117a15fc144840b012a29340978ae505c607ec4d3816908f214f42ad8aeb039e0bcc57e811301e6270c05b836685c72b9456f8289012a03242058a4d05c614f43848b0502821722171c12b1306181213cc76514fe09e4573412b95be231433f8ae502562bb20b1c1430f2904160b18aed05c61dec3bc8cd90209066e62e864c820b0b8c56f816315da1d9404a8ae503f60a242fa840b00462b8c0cd8ae71016190404d89690c3a19bc33a856f00b229ac000886b15d6133c29f84c105de1f4404388d102420bac179858f020a14044eb42e380462b8c40586410fc5066e572819b00462b8c320866084f3049c1c0869315d611242ac86528337066c2bc83df07ce15fc1ea816315be0324144811301d2025456f411395be025456f809b15da1d9419080c903f6073c0898037006600fc57687790ef6170c0a0813f05e60bbc000809514421f1c38480590ab6122c5754113806e00cc14489a7044608ac179853d04ba156c57581831592044c17782e30f322b9a0e7c2890d4d066e572819b15d6072e0c1809b15be2b9c02984c88337058c57688c501362b7c573805308fa07ec0bcc6e10991058e0118ae315ca07e40b1858106fa05e421e8aeb11cd05e613c80c482c70df40118adf0cfe2b94571816315be160404d80f9155e2b9a0b1c9690c3a04ac4b4802315c6) (ReplayFast.packedGroup 6 0xe720e8c20300860742075c0eb15d902060408aec8203040457644c98b7e2bb21c4c0430711042e0858aec815b02b457644af97822bb224fc043093d0b6e02182da869f010c1a742018086080224cc04309310a4e0218292855b010c15644ad8a4a2bb2002c00515d9122626f8aec80130024576446792be2bb222ec0430e55114e021896288732574576406780ce2bb208fc11f15d910b62298aec88532d7457641b7836e2bb220bc84915d910462878aec881b1f3457643fd91c62bb20d1c1a315d90fde4808aec87eb21ec57643eb91ea2bb21f3c0430c5d0f564e58aec879b103457643c997fa2bb2167c2cf15d904b60968aec808b011457643bf976a2bb2070c0e115d90eae4d38aec8723134c576437789122bb2137c04304dd0d9e3148aec86b7010c21c4345808610a2138c04304e10c9602187ec86432f045764319808614ba18bcb0b15d90ba60218ac485c7010c53342e18ce62bb2164c8c715d90b063c18aec85631f1457642af8ac62bb214dc0430b0909ee021837684e7010c294426d84e62bb212dc56d15d909662b28aec8497159c5764245952a2bb211ac8cb15d908c64cb8aec83db2e4457641cb919a2bb20e2ca9b15d906ae5288aec833b293c57641958ef62bb20b3c98315d9058e53b8aec829f29fc576412b8086149a093c99915d903c63bc8aec81d726043bd83ac818b1a6c3588b8107a6032c051c02f1a59025e576877b1182049a040c04309ed017e2cc8b8f19e6337437f86fd1769010e57280eb00862b8450c805f15d6263c0408adf05120df4639862b00dd02060408df91c1a058c6b680eb1a5a028c02f8aeb125233cc1ce8043073e1f6461a8b850c7615c42718ae315c2218c56f8cdf1dae2b9c743801b003a084441780971c960df45ad809f18fa3b1c63685e918fe17dc43483c318161074132859b17ce317424a40978146017c5758bc110e621b462f40438146017c5758929131e03ac5738adf143e076404b8cdd0086105c0ca8c72812f2b9c051805f15d6263c0408163023e397c6fc80eb1a5a24a46798b471c1a025c3fd8a1504f628dc3ce88310b62317413f8ed71d0e010c31b8d6d0c7615c41ce8b81186a138c5c28d4305ae20345b785e710d22b7c00d801d06460844417893d162e2f9c4128561157a399c2158aa91886059c0e2862518d9010e02f8aeb15be263c04b829101d607e4205837d0a76119402181430255017e07581f915ce2b7c02f840b06fa14ec04a819d01d62b7c02f853b081602541be80d903f22b9c1448c5b18e600dc0a1814f01e2031416140f195c6013c078419d95c2025c232829102860544521805d019e0334174814f07d60f74062855d009e2b8a078c17d102227f42f6405f95ce0674571805f01e2013c04b8ae102fa20440d540f1839607b457040978146287c2df8ca914be121c2b7405f85220674571815f15ce136c0518adf03962b8450f85bf0462260c243856f0c522bbc48587930ba22b6c02f809701e108c60e581ed15c103c60788b1f01cd07b60518a1f0b7e0674571815f15ce136c459855103f2260c53e8841090e15bc56e87f90c522bbc3f18793023225743b7895a839703ac56f898314fa28644208b7918e506ae05184530fd506760ce80a301d62b7c53e8a19043e291c24381430ade26043148ae118e5067645581ca82cf169c14d84ae81d72b7c2058ae702c61d940178ae3018a2fbc45580eb0146087a075c0eb084e29b41fb40eb81460b040b180a30eca00bc571898105f62fbc455869709ba32a44948aeb018a2b9c56f831f15b22e2c27e8ae50aa203ac0178ae301462fbc455892915d6217418b40eb833a059c0518163005e2b8c5f78765018a0c7c1fb880b11561a5c4b68b8b0c7210bc359898109ba32a400180eb005a019419b82eb179a1c4c41e871504da0bd20cec29103da2874276808705dd059e53f81ab1921020604087790ef6028c485414f8ef21dec52f8a550146286424388b88103028c040802f15c6260c5e08a19043e22045e68980826f15dc5a240c581a21982040cae701462b7c0408a7d02c60df4207809515a20b2c0628983046204dc56f837d0462103c40589fd00ba010c572413795c62b940fc804317a600e40278ca9026e14f40fc822704ba2b8c02780390166209c4fc8acf06120df428f831d0fa6059c4aa82ef0fa226740e0888309961b6209bcae1143632f40ec80d10fa21e4c32b408195be02540ce8137048a020411a89830462053c0b1823515be103c27e87f915d5053e0a78c370286291a0a7cadf02c6103c5708ae507ea03443308ae305c2053c3fc815315cd04de11a816301462b7c207895f063e04dc27e87f915d504de0518adf02c62b9c4af831f1306286c0ec824501022b940fc8231081e092c0a18943120a088c61b826304ba14e427a8813084a10840688c3915ee1ba4330881115d62b8c32c8345009e057c09b81c28497260c52342458102260c57281f90462140c1118143148d020611a898315ca07e41188adf081e1e941be809507521a3c50c8080846b08d41848ae6846b2b7c459809502c60e2c207853b075208c45298a5d0d1e08d457080c516b61f441fa851b1432020211aca1b15b20202118cadf04620a24570423181460a4465487790ef62e0c4af408381060bba0d5caeb169e08242b4846e82f3)) (q (ReplayFast.packedGroup 6 0x3040998ae3005e2b7c5ad837d0a760c9c3778b0901ba0c64572418f95d61264572413395ca0304099821f031e261c5fa418f805e030462e83d30d36073c7438cf11432068476c8aeb1c1a087c7638d6d06fa2b7c72584c50d2e121c1548a33147a2dfc6368e5f189e06444c08a130fee337c5aa88311a8607545a586b1052e30d46838a6f01720864412841d157a0b6c5d98aa9086a399c166864b09f904ce0fc80c114320684575837d15be102c04a82890a7609c423c84f500b904ae56b8434824f09bc575410b9db207c2060c0c110da12ba060c0c102162b7c50c8167090e026c1c080950a7a1064535812715be00f465485ef019a1f440db81f515c9049e56f828914d628640b38487018200f4085840b01360e041fb812715c60cc404a853d08320b72093c09b13020bec10d40c19ada37e456f810b06420aa46368b89049e15c45728a1902ce121c436809b1c1a2b9c0938e87081629ac72581a5070234b429e852907ee032c58288431702050409f8417186a20bc2718b8501820bc41e6829f0dee397c09540c18136063c17c8387130216841778ae315d6037406084ac82573b1c10c841d028228640b3848701360bc41b283cd0dbe0a7c61d8c7d104a10ec55e847f07362aa47338c0b10d2095c679871919e1049e56f840b143202544378005096a191c510893f0cf600fc2da410b821603c40ca8b83095d042e5728b15054a29ac1bd8b1515be1304307851b167503e625c84ba818f2cac30b40b7923625e435f8ae1143619a411c862700621fec3f989dd11f626dc2e2407d95ce01fc00281cf0be207e429d8c290b5617941a982910fae2b843f38ae31022031c03e850701f2112457082fd081602dc42a40f985e620642538754818f001403f81cf03f214ec2d58ae112f2031c002837c818f04ac4378581096501f622481cf03f217c429d809518520a443f388110b562b841a98a8d0a0a0bcc20582fd00fa0e8c05bc843143620d2055c81112e5022e04a853b06fa102c06c408582860d0203fc4a1000a102c04a853b06fa0362002c005081901de3db860e80a30324207829101da151c16884e0800b008c570800515c6059c4698a3d10de1dac50f87030a92022c5a0805112ae058c186405195f220043f3400595ca2b9c0118ae10062059c4698a1f10de13ec18d812715be2bac2ab815f0e0602dc0458969129a00144ab80010a2a0b9c0b784e50a9606e4421879d0562026c02880590b960a3c142858906e2225a028c70315d6057c56f840b012a059c0118ae115ce133c18d837b05ce10fc5798351095a0f844a283ef0be100160118ae1075e0014093802315c213ec05b870315be2b9c57585570062102c0b388d3012a287c437831b102227442fc87e701e2065414887f30ff60f94167805107c2033c1f487d109d61eac09e810b02860fbc0a882f30a7a268417e851d135e0d1c517405180462b8427d8adf159e1c0c43783e5052a2044575815f15ce155c2058095099e0c6c36e805d06a20f6c02889690e06059c29e8541018e092c18182d515ee2dec1da81330bb50146059822700ee22ec0424005824e008c57084fb016e1c0c575815f15be2b9c018840b012a059c50f84cf00a20dfc06681c1010e070c4b4800500fe18842ac851d046e251448b853d0a520c5c148893506a60bcc11c881680ff04c46324051824e008c57084fb016e1c0c575815f15ce2b7c04a8a1f10de133c49c84c30b6616e40288b07027a11043de80f90286042c4b481a300fe0bcc002829105fa02ac0eb82f4875f059c381854911a621bc3b5871d147a1c643f187e7168209b40ca87f30ff625441d743ef95ce013c521859e86a32b7c04a805d0e06059c57581710a7a031c28e824b02620b542f8894315e10b3e567896910221c0c205837f019a07040b888830dba18842a080c70cea092c18187c283872b8c02787ad0385049e56f8ab115ce1c0c0e7847d107e049c32f81fb10ea14f457284f900460a2440f8ae3063a14b404a82cf0982102c23c81711486013c1f083ef11ba0d4227ccab1107e049c43a8ae108ae21c451b87030cbe058c558854910ea0f943ce8af885972bac16582e50a6d06be5708289027e06ba185c7d112110ad6130822084f3022406680e8845b097460e42018b022b7c006820083fb07f456f42018b022b7c1be853b05320ba20fec0cd0a9905ce009837d0a7616040fe82e882e309e41d2416d82e605b40b8401795ce0c2c27f40118022005c38b41d183a2080411640438bba010c15a447788ee2b9a0f8c64f008607c2235cadf015e11ac27c869081c32154070406f80de2b7a1b6c02f06d90e3e1c78ade8a63239c284452f8f762b7a294c0950e122bb2056c53b0159149e29d86db15d9101e2038aec8a4b1a7c56f45218bce2b9a28fc551128e2bb228ec5511575146e29d8aff15d902360468ade8a1f102c56f41d583aa2b7a285c63315bd0c9e3478ade824f049c42f423184620c9a1c2c38500861e5a187c30f15cd140e3388ae689fb19ac57342cd859a2b7a27dcb5f15d913d63e58ade87170e2c58a443199ba31b4071866d19e610c434444e98fb228b43c744e792f2223a26fccdd0ca103966788ae30c9a039221ac75d040216b40e8c1d1086913661bd860e862b015418a44d399e62b8c0178b74840733cc571802f1a5a) (ReplayFast.packedGroup 6 0x267c69680cb05122ab4219831f10de2bac76c8e8706fa102c6b682a918da2e3c63f87d909d230d406c81fb044e0f9c572805f04c20974131857d0aee09c464b8267088a33242108e5f129207ac2db804281b70be450c853b15be0684575840b15ca09c422984f50a5d036650c8aad10de202c56f837d081610cc575831f012a14ec1448c39058631a402e83fb0afa15dc2108ae503f231cc62d8acf198e069c0cb847281a72fbc31e86390022087c547861718de2fd2028c4e30e6e21a42b5858700a103064348042801700bc678800a817b399c26640bb8b1609443468b1a814f392c72f859080df337431b405f95ca350c40a4051883a04aa016c7e30cc22b94408817e802300440378ae108ce029c7068ae715be00b4571802f012a34b4269820319e600440378ae114363374725831f10de21b4743840b15ca350c5c085b11ada0fac0528c35090a29bc05e8051023e2e7c6368ca90176017c57640bb98fe27544068c5d16de0db405c8c9718220c3c1e18265157a10ac06083a5162a1862028c0bd005a2b8c01782031702134c6b68c35090a29bc037801115ca16c46a18adf10de3a1c7068d2d19e633747258aeb1db2034c0378ae1002202940288291195101460378ae100220294654801110da059c4398b1500e6058c0378ae1014a2c7412283eb05da0dec1bf802d15c62b9476c80bd005e080c5c08d6d186a16c46a180a71c1a2b7c04a8d2d19ba392c4ea87f30286127462e81c9101a2dbc05c8c97017621a46088df915222eac028843081773b1c4378e871cbe00b4571802f04062e042698d6d186a12145378251083a029c5738adf012a004472580430b263ba44328abd017601ec1cd40d3855231b45c78c7f101a31745b78ec706da02e464b8c11061e0f0c132841d157a0e6c2dd848108fe0b341fc40c18286059c42189ad0dbe174a05ec06f15c200440528ae7005a2b8c50d8167079e2b9456f840b014e02541c08529162a104430c8aeb02be0b940818536814f01bc008853d02ce2b841c080a588ce03c40ca8b8280ef07d403b402d80de00440168ae102ce286c26484870136198203dcc3b0dee2c02020cae70be205ec23a402d80de2b840088167143628144a5801102ce01bc5708a1b140a392c2878e8701a22b7c72f8335012a2b946a185b119ba267c69680cb17021a8434e8ca704761214537802d0d4a084c0a18407147a28cc1ff8ed91ada10b45b783810f4a148c0b189a513aa3b1c77587eb08762004418402d95c21a8466e8adf0d3a0cd42d88d2d02ce286c70683ff1db2101c216838102c635b45b785230b2200b4367865d0d9500b657086a119ba2b7c34e8b6f147a1ccc388804108122eac4128c11061e1b12008c01100de2b8450d81a115d62b7c205837d012a14ec03d87d700da0d141f8802c81172b841b787f5043e2dfc654407b802201bc5708a1b03422bac573806d068a15f42bb8adf012a0df4205853b07523a1c6b6806f19ba267c0e486d100222b8450d81a11db22bac3508e4b15ca350c5c08b4b0b6209c41a7869d186a2dbc222844709ea3b1c18f852314de332472f84210b2210740168291050a252421a8bb3157a209473a892f126a09d2036c1f915c900b616c847b02e100ae521855d005300b401580e6802301bc5708ae3005e2b940088e0d15ce16c40fc82031702350c29d8d2d09a633cc66e8adf1c9635b461a8b3f14de102c1be807517a209fc4378e8718d227b41fd85770afa397c6368421171e31fc4068b6f192e02e42c8806d005e2b942d88d6d1a5a350c0378cdd15c22b9c29d81f906fa01d413f8adf17a2286c0ec886f13da31b45c7880d16de3a1c47d83271086022c7068e4b06c63b1c03d855102be09c451a894918ba00a41b685f118220d4c38d81f080f7392c2c8841d1c1a34b45758ed70bd207c421a8c1117660c1449e406d9bf221a413b82651cce2af4215806d005e2b7c0458ae51a5a392c2a8815f146a25241498aa909020ef452081e9080501b65758ed70bd210d47638bb280532b9c1b18e0d005e34b47258323009e0d8449e831318221184085401195ce01bc5708a1b00222bac014886f082900a66b6820315c600bc696801115d617a476b8e0d09d22b7c0648e8718ba080c571806f19ba31b43ec8c3519e631fc56f808b1c96350c1b686c10b3a304427e85030786099455e842b086a3b1c5d94011802207e4572401195be102c1be8ae309b6034429d8adf012a036400882910fce2b94408826f0aa2057c03d844500d90046571802f15be215404a853b075203641f384db01a201bc05982231852036c0278029014a2b8c02784db15be02540378ae1002200e40de881102d602f43f387fd0cce018c28881c70546056c0a482a6814b290c05282e701a60f741ac40a585a60b7c0a68145014a12ac0e34029814e00a40a28147031501d62248979024d01be0608adf06fa04cc571802f051201bc5738adf01820df40c7857d0aee04cc1938843011628644bc819100ea2b92037c15300de2b920a9cae715c62bac56f831d005e14ec04a8b5b009e2b940fc8153078a05f460b87d1045e0d2a03acae3009e074c01b802f0a76025463981f90286305c4d6817b13ca01d42f084cb1052064c288419182662b8c56f80c106fa00bc144806f15c9063e57380c102662b8c56f831d031e)))) (q (q (q (ReplayFast.packedGroup 6 0x8e573802315d62b942a8843d0b0229d2011c37d00460c6c572858115be0a6400685fd0a760c62011c31b00fa2b9403f858115be008c32081cf03f2102c1be829b0a760254588850b064a14c424f854f08921134225848f092e1f4408288bd02da331c0468027031224e4093808707121884121824903b60a44089814312d22b84084861f0e1e0cba089c877009e0d0c18082f2804f02340a18ae5039e07e456f840b00fa1604192809506fa14ec226844b0fa2142c22485311622008c3208ae30212009c17487d7071104265708cbd14561b9c15c872f121221f43408112811b2b7c0e7807d0b022b940fc832508960df414d853b00462b84232873b046e023449c855f15c501f61be8ae50b0201f4225853b063101f603e800f02e501f6573807d15c6160456f8b0915ca0df4588818515d5041656f828f026d01f6573831b06fa2b7c2c08ae5081613540fc809516220414100832515d61904226844b0fa201f40c2804f0f5a1442082c58115be0c94573844d089600c40828b0880ff01fc1be410789be2b8203fcadf15ce01fc18d8581053200340b98299161217f4162407f95be190403f40fd8846101422740f58212041a076ca57002102fe29d899a8067004407a8ae100662b040528167070100ce019804115d502ae56f8b7d09c6267c4bb8e87176e31b463f85f7018100ce72f8e0d006635b46fc80f519ba267c0958d2d019608ec2b880ed1d0e2b8410f80411db2286c763801900222b945c081f904c230d40558a6f017e2b940fc8adf052230a205fc7e715de261c35284b5039202fc364887f00be3ba406040ed8066004442080f515c2286c0a6895310de0f2c25a896902c900ce57280ed1d0e35b40a98b530aee15f456f840f1d8e03d466e899f15c22a6417e8021025634b404780cb01fa034431c863d1226317418f83fb0fb22b9c70684e9084230d41b18bb718da120c2288c970176107401980f515c204ac1308adf011e34b40fc8d6d1d8e0ef417e80190d4224f406d8ed9083a397c7068ae11436140c4128abd176610d40a38bfe80672b8c019836d1cbe383476383bd0a06209455e828b03a216b45d980411db100ce4a4838f006503f60fc812b04c202ac56f87e7052230a2055c80b015503b60a985770afa2b7c20780f515c20fb41ef83f103f209840a6896902922b9c13081f9011e1544148809901da236c29a811b022e03f4295414982921f9a0a9cae50aa20df414d414d81ea2b8432286431296244a0a4c55f015702ac5714147837e2b8413482750522250a086c6f3021903d600880f5156a051c56f82890f0a2b7c047801103f62b941308167111d051e0088ab5005e2ddc541835515c610bc14640c1992e030207acadf15ca14ec095828901e904ce3b0828116a904ae01780d315c5049e27681fd05dd03f607e8254823f07fc144854681eb07e422a40f3905a039a04bc4f70021010600883c10081021650c801115be301c0428626808325e404b8ae111f628dc0208a15002228640798639116a186c28b8b410fce200c3168a92812f01040088097108228644bc80db15c600bc56f869715ca14ec582814316f2189c46f88ed0c3626d44db8914812f2b0404b40d99c1a148205dce5f017502de04782b48083010450c84148083036c571801115be2e2c5c18c4913f62b9c020831d15c2210435282150c4e26d44db801111be23b42d7408995c2033c6fc8a91006a17bc62782830d9101066248b83008227ec5c5801110821a9410a8627136a26dc46f8cd08083036405b8b5315be0aa4008868d1cbe21bc06c8d6d01b6080c571802f1a5a0e7c3ec8c3509d22b7c570828910c6337c05b8b530aee15f462484dd1c1a2b9c74389fb063e33cc6368ae518fe07e45078603192e148407a8825157a10ac763811f0bd20a2c04481fd03a2139c31085ad046608bc5d981591dae013c4e489cd0082030a08fc0111d8e17a420e828b03a216b45d98ed70dbe116422940f5992e00bc6b68d2d0a0624f206cc8730416004205bcae700222b7c4bc8a19108210dc34b8487082a047c40d8c6d1cbe2b9427b81f9016e03d406c821511bd036606d820315c600bc6968cf30b321f64377801109ee35b461a84e90d1a38347438ec715c2337c4318c7f0bee325c290841d055a2af44128503127902de06d8ae3005e2b7c50c8415086e25e434b84870dde047c00884f715ca0c7c1f9896d016e03640a18c7281b31bbc0088adf1432105421b89790d2e121c743811f09ee35b406d8ae310360c7c1f9896d016e218c0178d2d19e631b42cc8e0d0406049c66f8c7f0bee0a243ec8c35145a1a3472f85e91d8e189c52386df0a7a036449e8df900a103d607a8010824f00444208a1912f21a9410a8627136a26dc2d788ec816f25e40088ae1047e1a9431389b510b602da08fc38b06fa042e008809b0f0903ce4bc801113be03ca081c2f115ce17ac2e58059112e078419b40f59dae1b7c22c83e681e72a1460340db92f21a6206ccadf15c22b940fc840f007a03cc1be835b16b62b3c6148b090802153c12e80f91491031e10282110b5502ce5708adf16b6025429d8289043e03640bb817505ee21cc21b84bd01ea13145758aef075a00fc2058279097e039c3338bd7109e2bcc06380b31059036657080db15c228647068ec715be2d6c04a853b19be) (ReplayFast.packedGroup 6 0x15640fd8b29099e109c0648b83038e009c17582e5019a13840cc83ac804f03d404e802682d3030c044804b170603340b483288223001456f831b09462e7c0e340fd800a2b9456f842701920c6c2d48579012a2bac14e82e50f32044407e82850a4900d60e58aa9006a09aa0c9cae515be060c0c98aea80af015c57241cf96062b920e5c0051d0d07261ec8df883872ecc0e141b7988606da0e3cadf0815071673381c39772048a0bac5a302ea17a40914115974225b408a41c19906320434386b48183030447041bf95be16ac2f888070d9106f656f809504c2259c22a41bb85221f9a0dccae10d4234b46b6806f127906de42c812283572b7c113835305222aaa0d4cadf012a17942868220834f2b9c33e80311c95069670680b8823b2b7c14281df023a08b2002c6410009025e00580968217002c0854101801604020d1c00b0a1100160058004814b002c052408180160202075c00b01d506860058416833b002c2944197801613c2058c00b0161065600586d715d9064e00586e08323002c3c2418f801615220c5c00b09610616005861882ff002c244417d801613ba0bac00b041905ce00584f682e3002c1c341238016048a0b6c00b07710026005800882d7002c0d24167801610e2033c00b00cd0596005842882c7002c20b415b801610420acc00b04f90556005822915d9054e00583fc829f002c1fb414d80160fd20a4c00b07a904de00583c88267002c107412d8016260c576412b801608c2093c00b0259047e00583be8237002c1d54073801601ca089c00b070104260058372820b002c1c840f780160dda078c00b06cd03b60058ab681d3002c45f40df80160c5a06dc00b05c103560058b1481a7002c16440cd80160b02063c00b055d030e00587848183002c49940bf801609b205ec00b04b502ce00582588137002c04d40af801608d2055c00b03d9028e00581ca813f002c0e2408d801606aa045c00b033902260058194810b002c55a407f80161ae203ec00b02cd01d6005816280db002c560406b8016053a028c00b0d79012e00580f08087002c5bb40419cbe008a01cc583014d00d60dd8ae1145606fc134827502861192011c59301ee2092009c5610179003e20d85908017002c03e8adf012a103c009800f15c9004e570803d051203a2007c0230022010400580ed15ce0c2403e869512da0c1c036800f0026049c31080510a760df460f807501be012c76c8ec7069e09c42d88d6d1a5a2b7c5db8c6d1712032c035803d19ba2e3c3ec8c3509d200cc01c8c33007e286c17782f91cbe38341b18e871a86017c64b80c1008600d4608851905222eac35280bf010a317433686cf05563112035c00b00fa2b7c04a806b001601f42f7802315ce0104183806d001e004c093862105de0be460f80ed06121a54210896d1cbe01442bb857d1c1a2b7c04a853b06fa2edc6368b891a5a032c1b18e87002235b466e8b8f0fb213a461a8ae500be01d41a78ec701be00d40258ed901aa0302025c9cd1392030a01aca1b15222a2428c4013801e01f40058ae700820c1c56f8095006a004c0fd811f15c217bc627401395be002c01a8ae7004603b4184807d0d2a10840368041060e01442bb857d012a14ec009844900fe286c2f78bd103b201ac044805501162b9c0058adf006a01f40448d6d00da34b401180ed176e31b45c480cb012a0104183805100fe01ac66e8b8f0fb230d427480130892037c5e885ef1d8e00cc0258e5f1c1a0d8c74380db0e223b644a78a910182017a045ca1b110a1b2430986a5043e2b945778b3d02be1f9c0f387b2811335b40368d2d004603b45738adf00162edc6368b8901960254020807d00fe01ac66e87d9186a004c2248bd1006a17bc50d8ec70066012c72f8e0d06c62b8c67880db10161a8476c87e7015618e404483b080ff01b45738adf00462b8418e8ae319e202ca009c0410a760b8c572400f808214ec009800f08a62b9203ec0410a762b7c06780cd08a62b92020c02300822baa036c023005e034c571400b9c1a002a028cae7004603b456f845d001e2c22005cd6d1bf2002c269857115c600bc1018b81186a138c011804115d62b9476381f902be154423485b11a8634b467980110d1a397c76c8ae701da3a1c0198adf06fa14ec1a282710afa15dc223809f18da166402f805109b63ba4619894908b6013c1b540518182014410280c7175607a419d400b80460104575800b0aa22b92005cd6d1bf201fc0058571011a30d42718ec700d9002e11d800b1a5901b603e8023143201045758d6d15be0df429d80a31a5a01b413984f507420aa4636808b1a5a35b402f8b710fba06a4161408b99be2e3c02f407d80460104575807d004600444208a1900822bac0578a8f011629ac08283a10f1a04cc60d41058a760b8c57240af8a7602bc7068d6d011a30d42b98adf004603b46fc80950aee15f403f869b048e15c41be840b143201045758ae70066112427a851314da07641fd8421020a30cc4a4828500b90416696802300221a3472f80411db22bac6fc8ae701da3a1c0198d6d15be01440608bab1c4215d419e80bf08d60a240aa815703dd02be03682728147008c069408d80fe085c4908d42810b1124042878c80ff1a6c31a80cb014633c203ecae7004603b456f837d070a31a43e4827a804f11bc05785cf06ad)) (q (ReplayFast.packedGroup 6 0x286c03e84d506360bdc18a818901360ed455c883701b600fc44b82eb129e0904324408798b213042518131144a059c17587b1024d00f60e58adf15ca00cc04f8559002a35b40178d2d000e33744cf80cb004e31b45c787d9186a2b840188e4b00be19f46a1807d031e2bac0af8ed914363b1c04a840b09aa397c2d881131952146c03a82910fe6208406b849d028600f2039c1cb15be2b940198aeb02be00542ac816f013e35b40178d2d000e33744cf80cb004e31b45c787d9186a2b840188e4b00be19f46a1807d031e3b6450d8ec7012a102c26a8e5f0b6205dc0da82fb00961a9403987d11952146c62e8075197a1fcc01f849d007b10c45d58c1109fa164c7338abd17661db40b6870117ce37e42de82cb00ee06fa019cae515be2bac0af80150ab205bc04a840b00660bec02587d10d5e32a2019cadf15ca2bac0af80150ab205bc027803300fa001c57080950816135401e80871022025c0c384d105d61ec457786f10376181a04bc00515be2b9400a800715c22044575815f0ab205bc0278033023a01242ab807d012a102c18d87d118b21a1402e85790946108436181bb09e6182c0458082810f001456f8ae515d6057c00a855902de013c01e80330092183c2ab800715c2135418d80d3010e2bac03e84d110a20bac02940878fa231643428579095210840e681e31665020e31e83b480a71ec43784033802a0be40448639006500f600a886d10e62e0c577809b05f200ce49c802c802b001c5708011010a00440528190800f001c008807d00da044c044804b0299001e096800515be2b946b6802f025e060418d80331bf202542058863063a0a24696805318da2e2406582470ae20054089853d00da2c14725813f028213041d3819d01be053c4178c5d0fb230d4271800715ca2b7c04a840b05121aa402e880b1871001e19f847905e6183c066800701420ecc72f80dd0bf62bdc4b78ae90432131c068866119e609342d98096802b001456f8d6d006637e4017805318da2e2469680cb048e15c418d809510c60c7414481fb0112012c08d8b81186a138c01b833f007a00041bd809b010e2bac0b98e4b01062b7c0008aef012a0a245958adf06f6000400a840b06222e0c57583ad15922bcc01f80f2810733cc06c8599024a100402f808318ba025a06cc00515ca2b7c18d840b007a0dec1d3802f025e0a240fd8acf15d2000404d804b15de025408d8089030213542888059170617ac103803f0362039c24885fb058a215a04bcae503963b1c20e8d2d1712032c5c08c350b32017c51f8aeb1a8616c4326893d0bae099455e80b100ce171c66f8e0d03e5021e56f8ae506f6005418d8289159213945798a19108616ac5d6853d16f1020e39b8068807b001456f8ae5005e0254144831d03f62b3c0258089025e060426a831b081600f40028adf15ca00bc18e8037051207ec5678095023604bc26a831b081602bc0c984c105de1f441b483a71992021c21082f315d206740ac818b032e2bac2ac848d02be11cc2348af6807b2bbc04d803d01062b7c5728005005e0c7401b828903f62b3c09784d506360254205813f03262eb455f80d5010a0e9c57e8afb02f6025c2108128812f2b9412e81dc810713043e883a7199217342108ae90a2201645c18206807b2b7c572809b00962bbc18e82890112202c2ec803b03060c44575403b95be2b9400280950816130417787d10f12188408a403795ca2b7c0fd8053012a102c14486a9006e00ec00080af032612fa01dcadf00962bbc04d8121165500ce5728adf08160c74019860f058e07d4260814f03f601f4089403395ca2b7c017809515a600ec252803315be2b94002802f05122b3c097840b06360c74252835d06be001c5d18af7027e13041d3403b95be2b9401e831d051200ec0418adf15ca102c18d803d096e0ce40c0802f025a0c74144819f083e210c0de878b148a12fa041c01100da01f405281128077025c0c0819f083e06bc01d86cd0982020a04bcadf15ca00bc04a8ad30612025c0198aeb072a10842128ae515be00bc04b8aeb02be01f4008806d0a3e11a450c8289159e00f407c884116f206b2003cadf000e2b92066cadf15ca025420582b709b217fa059cae5084225b457184d505d60d2405985110776076c3d3409d95c600bc6368cdd171e00446b68d2d00be2e2436887d9186a069a02bce5f104a09947398e75077a015c1db8442812710bc099405395be0014572805301260dfc1bd80d50c1e0272048c089082501a672f80d880af383427e402780d2009c02b4069802201360028adf0636102c5cf809301aa0dec1bf816b01ea07ec04e8ae1143603ec0028ae515be2b8418d840b173e126c25484a301260dec1bf80c9043a202c048804d000a2b7c18d840b173e128c03380fc809b01a4087804c80d3001456f809301aa0dec1bf8427019a0bcc0dd89bd1652198c32d861108c62b94213815704a626f4034845f0c2103ee0338aea81eb001456f8ae5012a0c6c2058b9f094615e404980d501920acc1bd837f02b60614575821d10161b0c36e805d1516194a026c04d1211024656f8ae5019221341c98090809b109c0268608819b2b7c572809508160324292805d01f603fc196409d95be064c15f4057810a030c02580890299009e56f831b010a030c044804b02e62bac02b811101da) (ReplayFast.packedGroup 6 0xbe46a802f15be01f4205800115c6050c0b18af1108620f40a7887d098229ac570402f805a2b0c2f98abe805b2b7c002840b00fa00045718a6d10161a145d08a6b01aa2b8404880bf10fa1b8c42387b0802b0004571807d00260054025802c802b068c00a8660805b0004571846d062221b40448980801735b40008cf10c6234b43ec8c35145a041c2d28cdd003239cc73a868d0016392c0538495071900660008cf115c601a42ce81b8802f00045718cf1037100560958ca915be0a4404a87df15de149c0828143039d004e021806b0225003e0e586350c6e0b5c2bd8c35147e0ef454c8825092a2af42eb8bb3038900362a9812302f22162005c13b15bd001e0e58ec717661db43368bab09fa399c554816d10b21c042ca81228003072c0038ae1143601f400a8ec719ba009c6368b8f0062392c6b684d51cbe00bc696899f019638342748001034605fc35f81710016001456f8ae50396005400086bf000e2b8403381a3005e34b466e899f0196009c6368b8f1ada13a47068a1b00fa3b1c3ec8c35006202542058e4b0636397c2d882fb02ca02fc02580e90d4a1adc67981130a4e32a40708c5d1a86017c4d5819d07a2323463f807f00ea20843f9884300e2325c33e82c706da1ce40c68477093a058c0078df90542004c4e2841d0161002e5c18aef0de20bc42f5800d00be115c3ce809d19e60bdc02c801b0646029c63f893d083a304427e80411cce2af400b81cb002a001c57080311c96397c554807b10621fec0058044802f02c400c8017098100360028ae503962b7c00a831b000e2b84018800100ce003403e81a302e205fc0178d2d19ba267c065802718da2e3c6b684e91c1a3b1c7258e5f0b622e0c57786f105e217ac6a1805f026e1834679809d05ee172c02c826b014e209420e8abd00662b9403e80150346001c5708a1b063600bc4e689bb159200b4272837b058a210c2f889e902c614f40d4402d95be2b9400a8ac9000e2b8450d807d005e00c404a840b0c1e24e43d5802d0286058c4d788430a7a02341d181bf076e16ba019c0b11552399c27e8bab18ba038a000c1cb15be2b940178d2d000e33744cf80cb002a009c6368b8f1ada13a47068ae11d8e00c47258e5f0b622bac76c800101aa028c0578033007a2b7c5728aeb0002035405180af006602ac0038ae1143601f400a802f00620254205817705f6012c0898ca90182038406f82911042210c0a881a103ee012402a860f00ee2b241738799032a2d3c0a280a10296011c073404995be2b940178aeb0002035405180af006600540038ae10062102c055817700960304654829102a207dc0708a1b1086025441081a100fa044c06f819d0d4a02fc17d84d50636012428a843f05ce122c2c487990842065446a8135028a22b40a5837906e9012656f809508161f4449c80d70dba1b3c050870d01520bca01ec0bd17062bbc3788bc91a86017c679809d17fe09ac0538825083a2af45d9812310b22aa473384fd17563174071403395be001c5708a1b002a025420584d50636013c00b8019009632a4148805d1486292c3e84019800a2b7c003801509aa013c00b801b00322b8404a840b06362e0c57786f1006612a44d5851509ca0b9c421810280672b940af855513a6144440880630376039a00bcae505f607d43dc8187028601e2000c1cb15ca2b7c00a8aeb0aae00bc696800719ba267c065802718da2e3c6b684e91c1a2b8450d807d1d8e1f6461a8031012a102c72584d50636397c6a1805f101a325c007841d006601440b8810903f6012c5c1803d009e047400087b9030e11040a18079106e036c0b182eb00b616243cc842114860a3c3054001800a2b7c57280150092007400c8b83000e2b8450d807d012a102c18d84c101be053c421800105d60b9c3d887d105de26ac66486f10f1215e425486210165000656f804f003a006c00c8b83002a001c570840b09aa0c6c00b8589020601840328001061500f60e58ae515be001403e80151c1a3b1c0178d2d000e33744cf80cb004e31b45c78d6d09d22b846a1880d1cbe00c472587d9186a017c64b800f083a00cc084853d00a2012c0b88b8303f62bac50d8095063601cc56f8ae503f62bac0178015000e2b840188095081613543dc8441027a00f41728a790a661e62039c0730be20d4c11281ab037e00f404d803f016a000406d87d105d61e6425184a71572268a03ccae515c21bc417885110b960794367407395be14f400a800715c200c404a840b09aa0c6c172819d0982015428084710b1100f6572814303f62b8450d85f105e606ac17e8099013620dc06d8163108e2a7a019cae515d6057c0038ae1143601f400a84d50ab200cc039803d03ea1ee40c3844109a2050c53984f305d625040b3811901222e0c3d88aef0c1a2cbc46a808b135d00f60028adf15ca2bac0af80150ab205bc3e88073006601f40038ae10062025420584d518ba00f40fd80891706021c5728adf000e2b8400a8137011602240fd8aeb02be15640b787d1006601f401780950816135414887db0fbe1b745678079012e0bdc04d83b50706036a04bc00515be2b94575815f002a05bc3e88557000e2b8401880950816135418d8c5909821a1401d8579095204c421080590e3e144466982f2810f021c5728adf0116005404480330ab22bac0af800715c2))) (q (q (ReplayFast.packedGroup 6 0x3c0008cf10e161f6461a8011000a2b8c00d801d105e0c8c0018ec718ba0174326829105122ef466e800b0d6a005c0d28057083a350c7068c11061e2af41fc85c70e020a1c38281748027001c002803715c100460b58d2d001e35b402f400f80020f4a003c07d0022286410f8487010a042a002c00500220214061808900960532002c07d002634b40008d6d19e20134636859900be397c0e5800f000a006419f8e4b1ada01f40098d2d000233c41ce87d9186a13a470680071866005476c8ec70172164420e801f15be00142058e4b001e3834003807d14da15d41798c0b039221a200fc8251cce2af40e1401995ca2b7c03e8013012a0a24080811b028202ac0568b04800b2b9456f800500fa004c00782891432001c00a8aeb00da021406381530186147c0a1865503f613ac25181c710260e62007cae515be072c0268c6d00022b8c706800718660054678807d002634b41ce85b11db235b47638ae119ba01bc35083d3018a04345a6893d18ba13a46a18c971822140c01c841d001e097c19f8575003e392c0368853188a0fe42a9826502f22af40db400f83963b1c0008cf100fa004c696839d15c635b457083d309d2383403780c50d422d3466e810d192e24f46088503007210740038c33002a3b64007833f00322b9456f8005000e01f40098a19002a2bac0368085018e054c061851f028619540fd84eb094617942058813072d00667258018803f072c706801989fa099455e8bb3024621645548e5f1ccd003e572800115c6202c5708091000e005457584cf00fa055c00780ab0032054c07881b317060ccc378401995ca072c17f80151db2001c6198ec7000233c403e80131a5a0e745718d6d15c20f4c2748e0d00de03143508b4d19ba043464b893d1822140c01c841d0eba350c62e804d18da16c472584fd1cbe01047338abd1766048c0b688590e022aa40e083f8801f2b840038c33001e072c763800119e201f40098d2d073a2b8c6b68ae107a613a4706806f018a1a845a68cdd021a325c49e8c110a0600e420e880b0122286400a8ed91cbe010455e8bb30246216400c8085015e392c37884fd0d4a399c13480ee80332b9400a8aeb1cbe2b840008ae300fa004c6b68d2d19e201bc350893d19ba043428e80ed02fa14f472581fb09fa399c01a400f95be005457584cf001e0254572800515be0054575815702de0004571880b012201f40098a6d01aa02bc08f86f105220bec02589ab032a128c104400f95ca2b7c00a8aeb02ae0004571880b012201f4009810902fa14f40fd804b0d222e0c37886d505d600b2003cae503960004678807d002634b41ce85b1002a3b646b68ec715c60ef454c800f004a156472f802718da1f645168c351c1a29bc0038ae515be007c010807d011e098400780250ab20054575802702e200045718289030600640028adf001e00942ac800115c6202c02580e913fa00c444a4019805e2b7c5c182f115de03ac595803f105a102c073400795c23374037810700321a8464b841d127a31746a18c110a06010455e80071c960214076402f815e062c0be853d01ed003e56f8ae5001e005457582e705d601f4009800115c6202c0178ae515be0984047802100fa14f42d5845503561b0c04d808d10da1ec2017c1130112012c5c1802d023e1b8c04d8aef05222b8417b85d9120a04fc01d402d815e1ec2007cadf15ca072c6b6807d002634b40008cf1073a0054575802718da1f6461a8a2d1cbe0b9c0478a99077a3b64571880b1d8e07ec0fb81f50c1e1b0c654811318ba151c29e806d01ca37e44ea8e4b0b4a1cdc0348a19028629ac20e826915c233745ff86a1001d009656f8ae5004a008403e8013002a2bac0008ae314da202c50c802d02ba00c456185f309d61f44017890502aa0aec44f402d83962b7c5728d6d000233c403e80131a5a0e74012842718da166451687d9186a2b8c5378e0d1432098404783bd05fa005457584cf1d8e235c36a84eb094611040a4805f192e01a420e802d018e054c061814311aa07ec5d1814680632b9456f8425084201f4009801515d60004571880b0066128c2bc83c707ae1e6401e8adf14321094210807d011e0bf400a8aeb00022b8c0a1803113ea182c4f986eb022e25ba01ec03d03f61b0c089853d016d00f65728adf04c2023c03e822b174600f456f8ae50a7a067433b403d850a1b0c0dd8ae10c160224041403383962b7c5728d6d000233c403e80131a5a0e742138c6d0b3228b43ec8c3515c629bc7068a1904c2023c1de82fd1d8e052402f8c9700d21074016806d018e214c0a980c3028607ec044804b1746051c5c18ae105ea1b8c15e86e480632b7c0a1816315e2210c0a7402d95ca001456f81cb00fa004c0008cf1084e31b42cc8d6d1a5a017c6a1839d0fb230d472f8a99077a16c400a8ed91c96316405c8a6b104a337455e8c5d000d009656f8005002a2bac03e8a6d004a00c4572800515be005457584cf00022b8c03e8a6d069a01641f982fd101605840ae84d70bc627fc017802c8063235c27585a8805f2b7c06784c0804b2b9403e801515d6133c0008ae314da202c25184930952235c3cc816102ba135c1a68ae500022b8c40580590bc627dc4ff807d0026098417e802f000a2b7c0008ae31016016403e8a6d0d0608f43a281b1004a013434280d10cf1) (ReplayFast.packedGroup 3 0x1f440585f3148600a42c782eb1706014a006c05d05120a141478cdd12920fe4006400b80b60bac00585f30055002e56f8095081600040b48ae280132b8400480cf002627f2004cadf05120254205805d0009000e5728adf039616c40088d6d000233c4007870b145a1f6461a85a515c6001440580070636006c00e882f0646000c7638e4b0816025400580cf019203444fe832b0be631b46a180130ff631745218e0d0c9a02e449e80a718220c3c20e8265157a002401b8cdd07f2171c05882871cbe1c04014855d12da04e409188590b463b6438283e30d69002e5728adf0396009c6368e5f012a102c72585b11ada)) (q (ReplayFast.packedGroup 2 0x2b8c04a840b10160c6c042800b15ca2b7c0e5800301023b647638aeb1cbe00446b6800f000233c438587d9186a383464b80050646006c00e882f004e31b40cd893d0a0630440118abd17662b8c40580910126012c1088a2d0b4a02ec20e808518ba02542058d430b621084212800d000a000457180070636) (ReplayFast.packedGroup 0 0x2b9c0b58d2d15be0004571880b00122b7c003800301022bac26780050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082000806000084004009000000000000010086000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082000806000084004009000000000000010086000000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082000806000084004009000000000000010086000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 85, 86, 91, 100, 156, 159, 170, 182, 187, 205, 206, 215, 229, 235, 250] 0x400082000806000084004009000000000000010086000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
