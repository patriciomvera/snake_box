import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61bc35863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb9d6c236)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12c828)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfa1d42a835) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd95ab248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xde19c27847)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0x10115f) (leaf 0x10d613266)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde19c2782f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc9d8c240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2744a815) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1308b0)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1021fc3785f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x128820)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1722dc5a8b3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11862926c)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21b42682d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc2d7e23c)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x7)) (.fork (leaf 0x1a228448889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdfdb824c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023f44087d)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x111e1c436)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd1d9c244)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1b22644a889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x106e06262)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19226444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeadce252)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb1d5c2b6)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x139842)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11d88a)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63cc758db)) (.fork (leaf 0x12223c46889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12d8aa)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ee1dc39867) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdcdb224a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xf61cc2d853)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0xce19431823) (leaf 0x10fe18268)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee1cc29833) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xcdd94242)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xda1341680d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x103e00260)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63cc69873)) (.fork (leaf 0x18622c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63ac6d8cb)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x11c63126e)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc35867) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc658523e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2644a893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xfedf625e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3bc758af)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3545a895)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x114e22442)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239454869)) (.fork (leaf 0xfa1d439835) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1b627c4e89b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10a60d264)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19a2744688b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeedd63aa)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb5d64234)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13a8c4)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61bc3582b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xbcd722e2)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x19e2bc4788b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63ac658ab)) (.fork (leaf 0xf21dc39837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdbdb024a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xf61ac2d84b)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615266)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021c437831) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcbd9031e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x15222414809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x102dfe260)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63dc79873)) (.fork (leaf 0x20220438861) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be35c678c7)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x11a62d26e)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1942682d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc4581300)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x6604c)) (.fork (leaf 0x13625c49883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfc5f13e0)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe0dba24c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1be33c4f88f)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x113e2043e)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d439865) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd212422809) (leaf 0x123896)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x620bc1682b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10960b264)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15626c45883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xecdd2254)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11a804)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12263d272)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1b43582d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc0d7a2f2)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14224446889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf8dea25a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e434839) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213425845) (leaf 0x12689c)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde1ac33863)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xe619431843) (leaf 0x110e1a432)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da39471865)) (.fork (leaf 0x1e61cc29833) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x122814)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xea1541a815)) (.fork (leaf 0x1722644b889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x105603262)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13224444809) (leaf 0x148860))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1298a2)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac728e3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11e635270)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc7d8830e)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa25449815) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023c4778b1)) (.fork (leaf 0x1021f43685d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe35bf37c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17e2ec4f89b)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x116e2626c)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63b47586b)) (.fork (leaf 0xea1cc2a835) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613425843) (leaf 0x124898)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20230440841)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x133836)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e2444788b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf0dda256)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb7d68236)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x125e44274)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xde1ac2582b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbbd702de)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15e27c4788b) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf3de0258)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ea1d432835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12581a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xba16c2684b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x63e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10de14266)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x108a0f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xcad8e240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4c897) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021fc2f83f) (leaf 0x14685c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ba354668c5)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13783e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(finish h)⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1b43284d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc357f2fc)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x4e01c)) (.fork (leaf 0x340580a012223846010) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe05b924c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba3344e88d)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11361f26a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da394628a5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd2d9e33a)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1941a825)) (.fork (leaf 0x1b22844c889) (leaf 0x15687c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1328b4)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x11e23445883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a824)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xb2d5e2ba)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12163b272)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3284d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbfd782ee)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16224447889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba15422815) (leaf 0xf7de825a)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xdd5b324a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd219c32863)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xd619431843) (leaf 0x110619430)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1e61dc39833) (leaf 0x140850))) (.fork (.fork (leaf 0x102145) (leaf 0xced96242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xba1540e815)) (.fork (leaf 0x13225c4a889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x131832)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e638c69873)) (.fork (leaf 0x18624c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe7dc838e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x1388c0)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc35867) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc758723e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xff5f725e)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee35c5b897)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x115623444)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de3b47586b)) (.fork (leaf 0xea1cc32835) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b62744d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10ae0e264)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2744680d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12b8a6)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb6d66234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x125643274)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbdd742e6)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3ec758db)) (.fork (leaf 0x15e27c4780f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf5de4258)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1dc39837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba16c2a853)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x134838)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x121892)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1035ff260)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x12622c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac668cb)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x11b62f26e)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1b42682d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x6a054)) (.fork (leaf 0x1a626c49883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12f82e)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23bc758af)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17a2d44e895)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x114621440)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1d439865) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd4da2246)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e2744d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a2444688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xeddd4254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb4d62234)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12363f272)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21b43284d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11e80c)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x5)) (.fork (leaf 0x1a224446889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e8ac)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c440871)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11161b434)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ca38c62865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd0d9a244)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1422644a889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105e04406)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19224444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe9dcc252)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xb0d5a2b2)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11f637270)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x120810)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023c4688b1)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe45c124e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac578ab)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11762744c)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfa1d432855) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd85a9248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xda19426845)) (.fork (leaf 0x17627c4d893) (leaf 0x2b9))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ce12266)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e27c4888f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf1ddc256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xb8d6a236)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x126e46274)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x128649276))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xba56d236)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2444780f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12c8a8)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de3ac5586b)) (.fork (leaf 0xea1942a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd9dac248)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xa213c2684b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0x10c15f) (leaf 0x10d613424)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x202384688a1)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xca58d240)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2d44a815) (leaf 0x152874))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f63d479873)) (.fork (leaf 0x1021fc3783f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1288a0)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x17e2ec5b8b3)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x118e2a26c)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1da1c43682d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc357f23c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x87)) (.fork (leaf 0x1a22c448889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdfdb836e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023fc4087f)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1358ba)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3b472865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd259d338)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda19416825)) (.fork (leaf 0x1722844c889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x107607262)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1922a444809) (leaf 0x149862))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xeb5cf252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb255d2b8)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1398c2)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21b43582d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbf57723a)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14224447889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf75e725a)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdcdb2362)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x20238440861)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619268)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xce595242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x154878))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x103e003fe)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f63cc59873)) (.fork (leaf 0x14624c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe7dc8250)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1b235c6a8d3)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x138840)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc6d8623e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2744a893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x102159) (leaf 0xfedf63ea)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1f61ec3585b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c4f897)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11562326a)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3b4758e3)) (.fork (leaf 0xea1cc32855) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd5da4346)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762744d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19a2744888d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b826)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb6565234)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x124e42274)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x102139) (leaf 0xbd5732e4)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfe1dc39867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdbdb035e)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c2884f)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10e615428)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x121812)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19222424809)) (.fork (leaf 0x16e27c4b893) (leaf 0x153876))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x102dfe3fa)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x20220430841) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe6dc6250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1a233c668cb)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11ae2e26e)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1da1b43284d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc4d82302)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x6704e)) (.fork (leaf 0x16626c49883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfcdf225c)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61cc3583b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1de33c5788f)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xd219431845) (leaf 0x11462126a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d439835) (leaf 0x141852))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd45a1246)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13e2744d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc214427811) (leaf 0xed5d3254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb4561234)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x122e3e272)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc157b2f4)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023fc60881)) (.fork (leaf 0x16224446889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf95eb25a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e42c839) (leaf 0x145e84286))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdedb624c)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xee1cc33863)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11161b268)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x122894)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b22644b889) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x105e04262)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15224444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe95cb252)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63cc758e3)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11ee36270)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1de1bc35867) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc8589310)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2744c895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xffdf83ee)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023c4768b1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x17e2dc578a7)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3ac5586b)) (.fork (leaf 0xf21d432835) (leaf 0x142854))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xba15426845)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x10c611266)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2444788b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf15db256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb8569236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x126645274)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbc5712e0)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x19e27c4788b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf45e1258)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f63ac7186b)) (.fork (leaf 0xf21dc39867) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdb5af24a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xbe16c2784b)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10de14426)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021c43786d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcb58f240)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1322240c809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1025fd3f8)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1378be)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 3 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1b43282d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x4f01e)) (.fork (leaf 0x13625449883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe05b9370)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17e2bc4f88f)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x113e2026a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da39462865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb212422809) (leaf 0x123816)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xee19c1b827)) (.fork (leaf 0x1b22e44c889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x108e0a264)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13623445883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12a8a4)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb355f2bc)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x121e3c272)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 0 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc05792f0)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a224447889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf85e925a)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e43b839) (leaf 0x145683286))) (.fork (.fork (leaf 0x10114b) (leaf 0x12681c)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xea1cc32863)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xd619431823) (leaf 0x110e1a268)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x1408d0))) (.fork (.fork (leaf 0x107145) (leaf 0xcf597242)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13a2540e815)) (.fork (leaf 0x1422644b889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1318b2)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x18628c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x129822)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11de34270)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xde1ac3384f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc758730c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44a893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xff5f73ec)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023c4778d1)) (.fork (leaf 0x102a03) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x14227c4e89b)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13683c)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ea1d439865) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762744d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10ae0e41a)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2444788b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf05d9256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11b806)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x125643484)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x11d80a)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x19e2bc4780f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12d82a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xee1cc33837) (leaf 0x143856))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdc5b1360)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xea1cc2a853)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1348b8)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61d439853) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xcd593242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1035ff3fc)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f63cc71873)) (.fork (leaf 0x14622c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe75c7250)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac678cb)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11be3026e)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1da1b42682d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11f88e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x6b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfe5f525e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1f61ec3985b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12789e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3544e895)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x114e2226a)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d439855) (leaf 0x13d673282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd55a3246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x720dc1a833)) (.fork (leaf 0x17627c4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x109e0c416)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2444688b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb5563234)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13a844)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43282d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11e88c)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x85)) (.fork (leaf 0x16228448889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdf5b736c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e440879)) (leaf 0x1ba2f44e895)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x111e1c268)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd159b244)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1422741081d)) (.fork (leaf 0x1722644a889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x106605262)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15226444809) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea5cd252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb155b2b4)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11fe38270)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 78 [74, 94, 110] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x120890)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x130830)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xe45c1380)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63ac5d8ab)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x117e2826c)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63bc758cb)) (.fork (leaf 0xfa1d432835) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd8daa248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xea1942a845)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bb))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x10ce12422)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19e27c4888f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf25dd256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb956b236)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x13b846)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12722a9c553125d09de13b8271070d150e1e485670dea1dc2048c0910a8624b2054c3b9078202a41f383a68ba31f5c17687dc8b9f23f433745ab8356086210dc21b12ea085a2c5c925011a03222b3c77b0eea0f222b2c5ab1249158e247845a8ac320a4418893a8a571f9c295455f9016201c49d455d86ba0d142adc30906160e1a2acc52d0f8214ae3f583c884f724a4293852b04f60e1a248c48f092219d22abc0f701f20e9a2aac8f711d2118a2a0c7930f2e0e2229cc37b125e1f9c3f0452d925a1ef417987c08a5724a4492852706d20e1c12082a68a431484294c30105fa0e1a293c92506d2148e04180c48a4309f4264451f860e0c141c3451d85b60b841d3451b9aea361225fc4bf17d9146625f8bea8a2f12fc5f44515897e2f9a20ec41d1619144e20e8b0a8a231074584450d883a2c1a274c41d160910962128afe89cf109457e44e5884a2bea271c42515f113862128af6887710ec57144df88762b8226ec43b15bd136e21d8adc89b310ec56d44d780162b4a24dc49b1501135624d8a7e89a7126c53e44d1893629ea222c44514c111ee23d8a50899f11ec527447f88fe290a217c47f148110865198421085e2892266c4211441132e3ca892e89930d541a244c58c5e26ac31644c38b9e174449d405780ae014436785b0898303b449344bf97c200045f144bd8cfa19fc340868307921e243c5893a8973020c03c449790a2214c1c444499222223a029c929054e014c157444794b2296c049c541012624b221dcad707a62b62212caf30bf22bd20accb0f02b22c4220ecb0107de2c0a202cac315822a5c4af8a9880172a14005849909362af42028a7115022a44005849b088a2af42028abf154a2a9c54b8a99151a29fc25c8a6e880b2abc5568a6712ba29a2005c4bd097e126c541849914ea125c532847b14ae112420e84250876111c202800b1b0636044f3400b801627d2202c4051405111e2238a0c887710ec50d4425884a28aa20ec41d147511262248a48897f2a1454a44bd893612642228aa915562a5c54c8a8515222a0453984b994c229644ab8a5a8843108450783cf142110862108a12893729dc1ea8a788933111424b8a62888b126424d8445085e108451a8a37145e288c5128a1f14260784508449b88fe291224cc47b14a5125e24b847f0892291a24bc47b14a911fe51e8003147d11ee52583d11499112620e844514711076212841d1451109621d8425143110ee223843b1415111e22384491b0235fc4f24449801627ca223c4051401111620e842f144d1076212841d142d109621d8425141110ee21d84451afe35f44f14445801627c221dc40513fd10be20e842114291076212841d140d1096212842f1afa35ec4f0442f801627ba212c40513f9108620e8a05084210946bc8d7713b9109600589ea884310144fc441d883a10846bd8d7913bd108600589ec883b27ec202c92113ed002e48e89e8801300244d1800a87f300244d0800a87ef00244cf800a87eb00244ce800a87e700244c9800a800f00244bc800a800b00144a5800687df00144a4800687ab00144a38006800700144a28006800300044a1800287a700044a0800287a3000449f8002879f000449e80028793248c48f8936874f248448e89348713247c4918932870f24744908930870b002c48d800886fb22f4005433d9176002a196c8b900150cae45b800a8653210c00543138e0e001a188c705000d0bce381800685e31c0400342ed8dfe001a175c6fd000d0ba637d800685cf1b5c00542e58daa002a16bc605000d0b56301800685a7180400342d18bfe001a167c5fd000d0b362fd80068597179400142bd8bc6000a158c5e100050aae2b38006851b1594003426f8ac6001a136c561000d09ae2af800684d3157400342678ab6001a132c559000d098e2ab800684c3155400342578a5a000a11dc52b000508e62948002846f149c00142358a46001a119c521000d081e28f80068407147400341ff8a36001a0fec519000d07ce28b800683e3145400341ef8a26001a0f6c511000d07ae274800283cf139c00141e189ca000a0efc00709c600120cec00709c200120cbc00709be00120c8c00709ba00120c3c00709b600120c1c00709b200120c0c00309ae00020bfc00309aa00020a2c00309a600020a1c00309a200020a0c003099e000209fc003099a000209ec0090992002a09dc4bf0011045e25e8008822b12e400441138936002207ac4970011039e1c3800881bb09b400240d984d2001206bc2670009033e13280048187098c00240bb8476000205bc239001102d611b8008816708d400440b184660022057c145000902b60a180048157050400240a9827e0012053c13d0009029609d8004812f045c0004095822a000203bc113000101d605a800480e702cc002407181620012036c0af000901ae056800480d302ac002406781520012032c0a70009018e052800480c301d4000405f80e6000202ec06d0009016e035800480a701a4002404d80ce0012022c065000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x15a23e1c7c312591f663ec892e8fc31f8449747bf8f7e24b2050c553124202824e5c00104791f063e0892c8a4b000c29247438e8624a23a0c7411251253e1e98118863f0c7c4964321864224b2192c325125924661e880788197032c49240c5818a2492063c0c712490a9e1538928922f0f3c01642a5854a24a2225c3ef028d0fd61fa844a80df000c03745e787a6179a3eec2af12510ab6156892885530aa449447398e7224a239dc73b12511f5e1fc89168e7f1cfc49445bb8fba24ba2dcc7d7125d16de004891881d703ac49345b58b6e249a297c3d10a5d16ce2dd89268b6316c449344dd8b72249a269c5b3124d131e2da892687e3002426343ed87da0fc449c447f89ba134c5658acd15862b04202894f09a62b2c2028ac115862b342e38aaf15662a74542847e929f249407f8aad15662a74542847e89a7134c4e589d109a62a1423f8a9f150e13444918447099e10bc49f84cd143a253c50f49d189a62a6454e8a8508fd272e54b8a9d150a11fa4e3c19f1387089410e49bd99461fc465249a7850e0a3c1c349a3924a1acc29f856493430d8c4048346872f0e5c1c340ef81de249a44bc897139a223a49fc93f146111de23b8d48933f11dc6a344d389a62ae2223c44714b9248e4918a6a80bb24a401d805d0551267613e82811166223a3dec92d0dde207c3de473d8e7a24a24ccc1a9123525960e8896503a9264e21f843312711f16496835d06c624a437787c485c731541718c5692370f44180891a931f2e343428b8e931b328c3f68ca4819f24a415380cf0551261636584fd0c5d25fe31d819b079200141d34979978e08bc5e2497397362e344bb8b8e8efb31543be8c5692e304e41ef49618ab6119a4afc067108925763b883dd0df224ba47bc56711ee0f224adc4ad0439237647188dd127525661a489850685255e459885b111d253612684830771252e3f487e5127525263ca87990ac50ef612483e70779251e49280cb129a0322369c5510b9d10f621e814f082108be11786d3124d251610a8943837e06f41c3437986ee0de449389418aa216c2275c1570429135e49481fd04661ce224cc6150c2e0e22222c393082a0ee221dc3cf09d51096308860b07111076494870f11461d0a005c94112861074212847b15e210ec0058a85088a2a3426b84051541002e26b840509322a9455d800b15a9250e0ac8b1a92832c7459544df82b22c6223dc4df1282134c55d847b09322a9a4a0cad109a62adc5568aaf159e2b0c4b08ac089a711ec5518a8508ff1084544447b88421114547442189a625044a1847b08fe24fc2104943888e297a4a0c92314d924fe516850f145d24f65e9800717a924de6068005181d24d660d893518360a0460e493592521c4c60e47038e06249c667837b19a11c0e667870319a124ce68d842b1a3911de6a284771a8513566b283f91acd126e6b680091add12662228a930936248c24c8a70888b13544998447088924ce4918a6e888f29642238925011e296a498c92f17fe1be4600492b871602a2491ca670aa629a248fcac11586176c2eb83c89237021403c48f78dd21d0a477c81b102e24ea467c6810cfe159a45dc00104f222ea45ec313079122ee121823c9173225c4e78890916f22544678892914f218439348898ad615b41c448858e1e228c44a42f985f21df4494487f924e15142d9826f0ce91c9e3908727068921f631482cd046a0f22437c92d05f627543e147bb924e099c14685b285f71eec49642cd8c4a0b3431442f585f60bd41d348678d9e17dc3124865912226f444c48639092212c1c448618e1e0d74494485f924e16d4420885d8b820f22061c0c3074d16b62d689248347068c03c485b8e3e1c941c44857882e0e541dc4855877621161f383e9074d1e3e38189268f0f1e1c3c783c8908724b43e089c70f85210649385b504c616c241fc7bd125920f6239839308cd208604680c48c6f18dc49d481391461c54448442b8856229c494480f824e1792405c3e9024e0ef2403c3e9024e0efa401c57110091fce31689a70c551fc63f987f107911a46348893a8fb71f6c4974801968a2d6a0facb8d03ea2e3a3fdc5450ce91fe64d485ba8fef1b8c3e147df8fc226cc3ed40f181e2249a3e7c0b103991ede3e2892c8f631f844da87de8f1b17dc33747558f061d523c5cd2f07ea34c23c4c97304291d661c984648eab171442240f381e6249a3a8c3c90dd21f12076c92712b603b239ac347131a0d0a398cc7919151cbe66c83f319b51cb6459889a8e0b353c382471d8a561f6a37dc6fb12511c264c784628e0f0e4c22e46278c4e3562382c6271aad0c8e191892c8e0720fc4974701871a178a37fc46512e2116a37ec5b7134e16e237dc7590ea21cf236ec8410a16187236dc56b0a5d1b5e23c84608bc7123c2f14323864225fc19146d59166224a361c89513b6224a351cd0507d6341a34dc77313561dc2345c9290e76272c39c46279aa60fdc6aa462193220d2a30ec61d124d18163d686048c3f242c48c461d8b6226dc2d9461b85560f2230cc6590caa0e222ffc5ff1249181e37b83888c0b1eac1c4460383560852300c7770ef224ea2ffc5a7136e16922fec28d079117ee37b87688bcb0ef44bf83be8bc706942f145598ab224b22f1c47508c517863d886590aea14ba2efc8b30bbb1c3c449449d87ee)) (q (ReplayFast.packedGroup 6 0x17e412f899307c60f7252ec92709fa29742694a8799fa342a541c37706852a064b5872f0c4e24f426f87050a2529fe1f1893894fb07cc11984d294f71bdc3728849097529e634083c894ef0a2c1428942930f0d244c3834494eb29c44e4850111661dba539c73d138a1cfa538c50111661db2537c5370a5d17f649789270aa216ec2e885fd0b69293e5278a6d8d0219d2535c9290ace0f24375841c94d31a042a4867494cb249c41c8a6494cf24bc29583c90dea1f82532c9270aa2142c2d84a638a6614ba530c3590691297e277843a94bb13f449481fd040e08cc314873d115a22c452dc8a5098529662fa867f0ced295e16b82d10ced29562d989b3098d294e49488a30dde080e39d82030e851d4649685590a5614f43a84a518a560f2437487c2949f174433a867f079129360d58a4b88f2117221ec4170879292649686ef11ea20fa523c6130429291610f82188f7b24b447a87bc837724a420d803d054d06e60dd81b9140d290e45785b69483214424b8499087528360db8a0c947f22ac44f8898947b249401b810f018d28ee0bc896302f91a360678a1502f11a1e2b3868d0d0d28e62a285bf0b7928de278843a946b183430483889467054c1c34a3184460872517c7690eda0bac43e4a2d80622082515c11f145304d44a742ad8c1e22cc44742a9855225f41564a278dca12ea47bc8f712510e5e0498924872b0e541cb482190422492512c12b085209344a68995076d288e018814d122d2886093817a943f24b423c80850639287649280810189286e4948035142128661d183a1070d285e214812b12d305d44b48176942b062c0c683a69427023418e4a119252093421482a6941f11cc2334a0d8446052c10e4a0b823e05da504c57d0a5d0dbe1b7881f1259281e1488293070d213e046892c909b213442783888d0f18043438566940b2134378c6f70975093e12786f11251280e4968809107d255649280cb12aa031a500c3a7108a04bc1ee49ff924a04244cfc089019125fe6178c4489c730bc62544cf899e138a49bcb93174d24d65c98bac926713a45be493196d22df2491cb69170513862708b5a8f172c8459b415982b22cc23aacb2116611b6e28d89371729146e274893516fd13a6274893316d513a6270893116b9138625c84e9168d12e60ac84e1166509de1e880130a3e12e20acc4d902b22c8a016c00f001a0f3c028827700590fce40c83f30ea90dfe11e837e80f30f4404181b500f112de31a819312fd08c63d6853307a219342a686da814708c40514333896e0cca12ac4b704a9082e25b820a884310844cf444788422acc22389231591136621084d90a362ad223bc78b08ed20ee41d847692d720ec4b549fd9a0634324fdcd011a1927e66758cf693ef33ac67a49f59982145a4f9cc9f196927c66508cb293df327c65949ed98f232324f5cc5118cd27a66298c6693cf314463449e598a631a24f1c511187512fe5d984be93c32ed425f49df97162e7a4eecb89173d276e5c58ba093ab2d8c5ba400b80162d4a4e8c00b16a1267e55984d88843267c2108a8a933f2a1c54f449b9aba126a289cd5b0935139e6ae8d6089bf356c6b0447b88f62cea266c47b1671002e23d800b167911fe2668b2488f7267c26f851309ce11fc23d8aee933f13345944979899a2c9a24dcd5f0935189e6a8862688ef350423b496b9a7e11da49fcd3d133d24f669d899e8f1734643c5483b9a2e1e2a397cd151075146668985188a2f333428b451599961452381ccc90e5e1c0c669472f8e5e3372288cbfd0a2114365fd850c89cb2fe427244e397ea138a25fcbc3097d136e5e084da89a32efc26844cf9776133a49bcb7b126b2d9c499cb5912632d0c274cb2f09c3056458f44d9958e111a0acc92302b213a42708ae9158a13620acc1591625248e558851b950e2a6a217ca1f085d135650e842e8937146c24d84d51ad5126e24d8d728a37146c49184d51ad1248e24d8d708f171e2c69689331a451e2e3c58d36907720ec69589331a4120ee3c58d348a33146469489331a3d14663c58d328a2f145c3818cd68a2f1cbc67045158a2a1c0c66a45158e5e337a288c5110a2a24c46054515926e3062288c935184d1436286851112623022288c937182d143649a8c2489cb13942868931180d143649b8c1489cb24d461144e389c613944988c0489cb24dc60944e3926a308225fc4bf09c625e45e844e3927a2f7a26dc51909b625e45e744db927a2f72268c51709a225e45e644d1927a2f6a267c515099e25e45e544cf927a2f62266c4cd0a2211fc57684e4899b056458b4447888e143427184db15d5111e0ac8b14885f13444918447099e10bc266893e855f331c1af8cc4847b20ec49740c3800224a41578053018608f231bc7e90fca18dc29541a387a2027c0d149218256074a3fac15704291f161ac87c48f1f0f44040807886f71fd41bd878e8feb1fd41a4411987a60e4409081188eb311cc3ac480f87d2203a30fc3d302ba04d408c40098012187a481c3d10db51b7636e89268bc30f442f04147842a25ac10c413187de0fa4098818b024e051a22fc4631322117a36fc46512ea117a076c0ed01e117462e8892e8db3001c36c431d863a24b225dc0010dbd0fde1fb890287f30fe425d40c9819224922d3c5a7124916962d289248b5316a4492456987aa) (q (ReplayFast.packedGroup 6 0x17c405c482784ba272a411c31105d61f6a1b5c823104e0dac4944823904624b245bc035122d1fee49385510c391fd623484668b97172c2e4893a8fbf24a42b38a8b079102b605683a68f9f24a42b383c90dd61d0a3c7c48f08cd1c7604d8aa684cb099413784d2801323ec00446e18b722a743f082670791140e49788fd0aa216e2221c6a31a150ad637084ba80f701ec4c38349153606ac0a38219148e0ad41128442892b0234577426984d2098426944439166249c28586250bf208f451787bb07aa1da449784430df2151c2dd84950a060f6a15ac8b3047a0ad2281c03710890ad6497850311fa09ac15a45e999f6342223ecb8d0d1e2e3a223c47d07f110862b388cf0ff510162108405088d110e11e89270a1628bc2a386dd0885140e166850b124e089447e88be8887134c2e680c6884709fc13c8ad087bf135401f842e858b052c15f40458192011406242c1967e063c5a042bf874e285401b8a3a856b28bc54e8501079109ae53f892e84bf1dec53a41fb8c6e18a203dc07b0356123c5764129879e0e1a05cc4970bd102d63ef892e81670f6c4c083de812f142c4978839145e02563f585470b7502466778cfa80f70d74494836f06b224b454d87f500f623a447284850356085410c8a47058a0d64496850306860d6449688e911ca121405a80b105120d841a9809102760f9405e81fa81230d644968503125e23f41b0835301660afc160825f012e0f7c56d89271572154438e407b8fea09ac001835d12520dbc1ac892d14a606ac54d8147148e08545418a5d068622dc45688b10886257c22680b90796096c12f8abd012a2b54094835d06b224b4494836f14a62af4497807b0aa619d43ed867d12962294101824f12c60f0203dc00306ba24a41b78359125a054456a891900f602441d3883f024e2b82094c78f0252020421183a681730d74494836f06b224b40a38a4715061134243821902762974497821500061f3c1ae892906de0d644968a5306a60d840a38a83089a121c4978219042a000c05c85530b9e19d454485f90d0619f41ee884515b6018c0328927105a24ec48288a50fae080c35d824f019605cc0b883b881730d744948a47043204ec1ac892d06de2a0c52e892f042a000c15a80b910891f3e3e785530b9e17e41ee8845010e108a3e7c00306c20d4c3c782b515aa21141f28123010e1f3a4afc1ab15d9247634983c8858b000c09581cf157a0ace043884484a724b4127891d04a507ee46288c3112102f62158ae2816b25940e98081012a2b52059c36106a6257c21f82c50566025c1ed83e707d20f9405a80b303f60e9c058806f017a25920fdc08703f6259204bc8fd0bf2025c2a9866e8a0708f41bb8ad7124d108e0338964856b0d74494836f06c20d4c1ee85f9012e2aa43698503056a249c317822103fe18ec49c873d08460fd2564c4df0a2502e60a88aa715a9025e2fc80970da62b5407880b91231257e1eb83e10bf22b6c3698926916f0d741ac892d148e24a41b78a53068608540a88ad5051222dc215800315da1134095878f0102075c4af83be957f2cfc31d8b4094bb24bc11e8377124e15442dd87e914b92a0e47e892e84d71fd41ae892906de0d6454d81ab04d60d744948a8314b223f44974a83957e24ba135c26b0bea2a0c47e892e95070b3c33b84750aa61a3c0e9878f125e048c55c8ad5150509ae13588fd125d09ae135892e95072a0c493426b925a14ac3db86e907921524135867493572d945b648cb8bea18b416a86789183232c464888e8feb1fd41ae89290ef629d449747f593562a6c1ac892d090a23940d58147042a184c45987f5117e230255ec3bf077610ac56c48c186b224b41ae892f15922a54295842b047a27241a187db025605540a8855307721e3c55e48bf8bea19dc16a862c8feb22fc46087f5111d26ae1ae892913561dec53a892e93572bac0d589ab153623f449749ab88ea0d74494836f06b224bc4d58559011e2bbe09581ce95db11d42334aeb953606ac4598147042a184c2fa862d05aa19dc47e892e95d3214456e42ab971a1a4c5c7426b855609ac3e04ae382560efa167c675059e19ba004c8af00112b8612783ba95bf1edc136883e95bb1b8c25d4adb844208b41f24ad9849e080a56bc92f157223f42a88a9295ab0a2c142838695a706cc0da838695a3069c0d48386956f1db44e4876e949f13fc3b649ab925e2afc1a4823d149e2adc2a489ab0a852b3e64b8c7d19092b3659f863516812b2e5f7825117e12b26494892f0a562a5411e89c906921f6c1b7854911ed2a5654a892e958f33141b78cc6958b2fbc1278bf094ff15242dd82ab0ce90f961f28a7e957f0d641b78750957b02ec1c34abb807e031a55cc8fd0aa21b4c1678674956f24bc527854915212ac633e8ab0883b24a4377841c956b14dc1c4410f812214fc062410995862b04084810f074d17a61c485e90bcd2ace431888495631a0c49d4aab993632ba554c23503e618ba553c07b12312a960c8818303e621f2551c377124d015602a8a22954307f40f684d2953f0d741a2827f04f2250a54dc1ab15352a7649786f50fc20c443b94a9b88ea117254aca8f152714ac2dd4a918ace0f2437a8772951f24bc4da854914cd2a361ac834495171bac39f4a89925e16e42dd87e9028e291c52e821902760894110866f1272) (ReplayFast.packedGroup 6 0x19041384bf38e561ca41c44bf18dde228c39d4bef847a20bc1a44bed89e61d025f5c12b03991ec63d8892e97d30f3c1c44be7997a14525f2c50b0c492f8e1c484250bee18fc2824be18d8a28ba5efc22f045222cc2128bdd8a1228ba5edc5f70a092f66497879511fa16ea5e9c79517a514162f685e682d314140b447dd85ba1f7253fc5f10dee29fa5ebc8f30fad081e10381ef0c5d2f56117821897a7125c5e74bd1836e1e3a5e7c8e9179b190c5b34bcb87320e6c1c346df920223f41c686de89db13b421d42718a6e09c25e4c377069927de4318864855f0abc4fb462d9722252c31686390c6614aa5e3c71712512f160a68abc897312e4270880105822cb25e1c80d1259254e49380ef12a603ca599ccab0db72ccc65c86da978301b403a81d0977f1b1c35641098ca2193c1c441018042007c5618ac1021204044928b0d124d2ef62a8892e85f3315417c8c569777218c37384ba85ef315c62a82f70efa24a24c5cc551316315a3d4c7a9125d1db641a850b0ed92ee641a8bb5901a20124a8c17d12a205ea5d9c5490d262eb633a89bb0ce504ce1f4813301652ea62a3892e94c719042a78a62974f15d4299864104e12e960a88155070d1c4e212888e85030a043898928820f0f94083810d10892e864228b9f839e01ac0e94b9d96f2263c5c08b96944f249454c8a26972b20bc4974b9385fe11e42334b91915a22c44a5492b891e069422f47a7935a0b3c2fe43ed8a9e19642e743058f461e9c1c442718f4e153c2974241860a0904138882681fb120c125892a81f703ec07e83ed0aad25ce5ce897316f22e025c5c73d05e22aa41e446fd8dfa249a5c4c917070d186e23e82ab0791065616786750c361f6a067c195033224e202ec0cf00ba0e9a5c1cb3119e122a635a88a90fad2dfe06081ce92f725ec1904b7d826e02ca5bdc53b07910f5e21c83d696eb16242c3838895af2b5c34d4b6b811a023c5014a2982be28a25b4c65316cf23f446b4b5d8a6a1b9c1c44b5b84960e9a5acc6c70cdd03b602580ec872f1acc29f85a6811f023c1cb47f7925a20243fb4b538246073a5a8c8e711ad1306494836903750196260806501d52d1e61f8c5f18c21df4615897e968b0d64181898696871d0c10183110791213e1b780c7019a20744274b3d818a01a40634193967e2d040c9819b074d21762df885c814b05dc0528178814f073c05381d087b717e41ed4b3b81f603f449c411d823a04bc4a7470788e61c1a59cc249076d2cde038806903992a0e0958a81806a07160aa8176838707140e183b8944f101426c8af5155927d623a878e935f11e418e4825909a289a40cc819104a24ea4bcc92d11d22a0a41dc92d135e1efa217c42f15011c0e217883a855f0abc4fa4519885e146236dc2af0e05135626a8978899f2b1426744e5958a13921efc4d507be1b6c5d6450d958a14324f1cac513c511fe26a847e88f7135423d493389aa0f7c499451b89aa0f7c28d415987be13540ac4ac787be135436d8ba689c313541ef84e0897313541ef84b889b313541ef84d8880b13541ef840489d313541ef84e91705275600589d492d710bc4b54477885e11da397c42f0e5d27e656389f893ef2b1c4fb4515855e145228bc2af1986145a599cac719cd2cc65638ce8965f15cc2bb838884a320943eb424f849e09444964b2b8ae615dc24b4b29826e253a1ffc3ff08561b0a590c6b3164101360bb804d02f52c9e0ae8161070d2c961ff842b0d852c7e4968389163e1b8c41f41698ada184451b416782ce05a41c34b238c26255a44ec89d114224ea42fc927032213f442f4b218d96183c35649c58f7e27143e04b1f8f3e1e841c44b1b81ae0e9a50bc03d142d2c66494803305512c5e5c68205171d2c5613c827f070d2c4e2a487da9623054410a42ad92260ab2587c92d06b20c8a586cac30b8e2b02585c6cb0c5d0b7616e82df12710c6e41788048127093c18d8093107d2c26046808f107d025604a892e960f249401e836910411256241849485c70b8c6248c2918652b9e23a81ab03a5270633889c10cdd2b9638587110711195e3278657159712b40a3405780ae245a4e8c8a31131133611e882f0e69002e26a89d100160b04596400b899a002a563cce3074a339226acae5025a2b9a217c8b31a4d0f7e563842f07be249427a84d4958f24a426a8041085d2b165628acb12590abe6638cc5160a0abc5638928960b0dac4924a5194a224b2581c57f0a9614ba031c06500c60322580c15500a12bfe0ab8437886e104257ec9250062031257dc031082e2be60958176944317d431a862c808f011c01789168317062c5104a2d924a28b45684af7871210942c1850508752bd656180ff15812bce1ac834c846f08dc0f3838895e315fc2c1838895d70c4417587d895b324a44048ad880a3014455e4ae19222211c46b446591fa24042324ad786220bac3f04abd8062245a54dc1f1040e134a545c1e703c216c24d6c5b503de16c22d4c9ad0b5129b62a28a6c8b8b170c2e2893a951324a43c2889f0e852a0e496824f0a7e20fa4d7c9af0f6d29fe459850b084a28ba52ec9270b7e15142da49818872104205ec8a30179259649487410e8613d42158176822b0eec1dc811507c9240e2a5890292bf08a410b48fb848a209a2f8c8b30a161da2178c73d05e21cea05cc389084a)))) (q (q (ReplayFast.packedGroup 6 0x12e65aa8a85097110be636842e87bf2a145aa83de93db31ac4f6473198d61cc2499ca8516aa24ca28dca8516aa146a0acca8502b12b1e5428b55158d13865428b5509c11016542840490032d5440044e996aa2a1427449d596aa2752005cb5500162d8c5bb462798da189a382cc6d0e092d866358c7496bf2d545b0440996aa2d7a203cc6b18ed0f1e664812b07f610240bb8cdd103a13d466d847508020fec20383b9078e1bbc45180350d15336e09583fb081201342008cda99bb332409583fb081205dc2008407125200d466e8475078d337609583fb081201342008cda878f0f0c22c81b1035e0e1c1e389ca99b711d41e18b9f1089335e4898cd68e5b183c4518913108e1c3c3964cd9907229fa66bc60f0d8a1ab266ac81d149132ee3908cba99a704ac23a83c28ff31fe42da4cd1907213fc5484ccf8ace2ada666c3d30ab5332e29587b0999310041fd812b08ea0f0c2008403078a06ac23140438086245a663c56f10ba16ba662c92706ee0d0a4edc37706851f764ed87dc94f319fc53c402d806a00b2661c121129d330601a804e997f04ac23a83b8997b20e42f84cbb901a24542bd831a997324542bd86ac837724a41ae81ba996b07d45bc4cb397322d944984c3198622394046892c9963142c4208a2e995b142c4598628926b24d42684ca9807a329e0908c39885205da06ec8a3108e2242057c0dd015e0e9a28ec51d055104be4208c38823704bc08d894e854b24a421482a4986f04ac61b4ca5987e262a636cd4b17c63532635cc6b194a31ac497879918d93296496830318d9328e2fc8be301652a8e2b78aa30e69135e49484d7046627343a04201840a08041d34b57925a1ba46374b5596aa06b45ab4ca188e60bfc22e4c9f86ba0d1264cc4a905fe1c1a64ac1410a1231ca586cb0d08b50dbe1b7892880b7016c1d34c9386ba3202519cb8319f9157e2af87b682b7056c5194937926e133a0c9ca850326040425c4c91844a0862646c47503a5322e1c9847515c50d2e1a589890691320e1bb834699030ddc1a54c7f895a2a3263cc389060a12ea639c85b156d289e186834289b32a1426c8a2698e32fd46264c6f925a207429f82fa95c7105c5714c6986b20d2238ac7150e360e22586c99708c1191e32286470711136626c8405161a2aba633c92d10121eda62ec483082e04ac4b98395077d316e047808d0f7d2d76496883b16ba210a62cc4ad0429187e50c861e98a718542f3416582be05942ad4c5186e20d4c1a34c4b835613aa4edc35113b5071601881c4988f249407c8b66988b13445cb8baa988706ac25682148db71b6c6774bb783560e3423a8b9f108a02f259cc12b124201340bd8b9f0156211459c83a693c304841dc406d863a01b419248d9925a14fc46c4137826e0462268cbb709a1133e5db84ce89b72edc26d4995976e278225fcbb7097d0ede241812b076e26541dc4c4188e60e341e048d9925a23a441f45c591b217125dcc571177130f62b88811100930ee387892905fe0d54393404f809e245a61cc835145d11be23783f896cf249401b89548e2722cc38949ab8f4a2d9a4b9c12b15a202140e747b9830205142858bfe8a0b212c28247b5973625cc4c789aa84db09b43dc87b5168530de24181ce9863121447381ce90b310ac42c83a507712f7646589b5117d1c8e3918bdc985f1b1408483890bee19e2616c92f0dea1f9c3d84c278a161b2c166478198aa1e0462b4a6594ca1b3c493447188e20fe2612c22f0bee1312611c191033a294204ac09514cd2dee5bd892c984300141e44c1f8a9a16c25bdcb7b0ab1277e49687e713bd254e00b80110ab5027604e8952978f184c10a464d913e22b444d464b8c9619341c44b4d845e1b142d54a75954a29d2562c42b08522f1c44845d9924a176427985a48ce71a0c339447b958a11ec4b68b3488f711ec5a6496d967e2d044b68b2c983b15dc51b4c1b8952306617f8a8c982f055c4e342cb8b9a174c1e4423b84760b2c1c4496f92de073260ac03f02f9304e11786c7042d304637b85070711303e2a889ac981b0d341b083531271148e4928523070d1c6638c8a5e9817056c0284c098afa16041c44c078a6a14ba602c92f0b72274c3ec47ff8ffe0a041a2405392520d5412680528f131e2410b4c038f822714600c35f12512ffe21286249463067c5184bfd8d8e15bc2da4bfb92261264363856f0d592fe649786f68df31be44974b4f811a073a3d7c7af125d277e376883a93b70d6c49c47fb924e20e43fd47298e521cac30c497793be276c5c68b8f170a25dc5bc4b31835608724fcc57d0b02125a28bc1230c3d139628b89f889a313442724ac588f62d3a4fccb3113f114465988cf28a1b1434562851118792fde2868c3897eb143461b4515997e14525f1c901125d2eee4318be2974305fc5dd43b1875e0ec45d0482582fe2092590c56f16412f3e2588163146123ee14282fd11f52ba63ca8bce942724b42418a1290bf061c42f4a9f8e2a2ba24bac975153d29ee38a8a7a948f183c5234a0d895a2832502c7ab14092f163238537141128ae0a48a2a92e3123c4b8458b924a0d642c54277801a09da0b4c71b02d128a60278bc484830e84120439f873e28a24e2c9c51259002641b800894e729cc49442a9855224a23c5c4d50f15178629a854f0bc1267e4cf892484e3) (q (ReplayFast.packedGroup 6 0x24dc26782ab096f12dc59f41a182a2068210dcba504352b862fb8bfe93db23f457045278482149c1c349e3967e29745a049ab8ab62562394c9110e5226aa4b9c4ad0429209e184882689db15dc09f84ec9207050c09f8bde86bf20341af45b38b66249a0bfc17f027e240a30fc1bd0026187a2b6c015001a25ca28bc7110ada2dda286c1ab18b10e461c881a70a2d12fe25f850c932b26544f14627897e278a26fc62709bd101e20389ec9697101c6444b29880e321a23dc47b16bd136e5d884da88132d2c204440388062492444c889124923de47b892895ef2fcc57b40b98c9602e20d0c1a11651305e66e892c97731e6c5dc46e78f261b9a551c57b15452ff609f8c94979f077c6114ba18962305a5b1cbfd124d2c0e0a18ba081fb008400e80fc904b050c4124a9f8716053c20b898091f7067c5e7429585020a523cec79d160511b624f846c86b710b41ad45058c7e1412299c53316c5135e66a892c83fb07f426b438f871e23ea11dc79f153d02be03a80ae83d707ac11d402d82aa00b2634c2ff18d1270e0db89c28637202418d40ef924e2cec07740ed924e03e407641b1836202040e74d6d89f2297a6b5c2ff06b2261a5acc55116b135a623a845c84b309644e5414d84fe05320d1c0850345330636389ac94df153c537407d813201f2563c14b1461133e56384ce992709cc1ae8c931322320a0a6c14d19811bc636286218c7a1ab21afc35f0c421bc26b3cb971269217e493819110bd0b96172893a89a30bfc26443df87be13426b2c1b7044a256a1cbc3971249358e3a089cd0e71358624283c0979711d45e5845c9abf20cc4764d5d833e32426adc6390c6d2bbe23a8aee9ab312b40de8a770ab60d0a6abcbcb197d35563f587c29aa720044914d3d844a06dc10c480392221c5c4198802959312b469e45198e5e14645644cdb901a15c466d4d3d836e3242630cd3d13b12d866308b609a7b228c30a86170e2a34f26a7c925007a031a680c84501651c161f2870493872e944e14ca982a232a24e8c60f1a011aee4c78b9684a3241445286bb04a1258e58a88b6927f24a42148d3719522c52444c85d111216b22f8c8350be11ee636787b88e0b10041e044e79586040c560449b908e274223bc4770a32189c49f84e70e0a126a1e0c3c112c60eea236c42708da353a6a8c2290439353e1b083f89a9b154c2ab80ee9a971ba43ba874095bb185424c871515b9301e60383889a93154c0784d47974a085202fc05f018934d648a8cfd8e4227625aac51119f9064e54b8b1d1a6a200400281928b4f315462b878116a915962b285a6968f2a6c292498b96c2262c5a34d459892317a6a1c2211a832b4410e4cb3996607d45cb4d3f80620e1a69ec86311291ee62fb87b89a7718d451d4c39807a30e2580c10b020d0fa61458b008567109444b40fb924a0fa407d82b2975f10a45404471975e136a1adc49f06b611c2646c12b191934de494803d136d2d265a4840893b3224c4ec888e9a6b2a5c4928b1d100212e4566891e9a67054409b4d3195a2335a697c38d197d2ca608f8b28896f12dc5a04cd38852334a581c5371605317e62f8b609a5b06bc0d883869a5700fc01e873a9607190458148f7903a23da44ac895137e2262694c80116dd216642c88929a4f1b2c5f24d25900224c2691c42b112516ce2a285b29a43146449f870499bb239466e4d1f9366001430d4a8395062f2a659cb6f16f22e745c08cb29a3b239446b4bab9756134268dc80116de2e0203ec07d12311f7649482730fb934665e58aec9a2f11d4095842917960ee2543c429197d10be4fd8b83150e10ba678c1ab19e123de2b388f68e7b13cc39e42b3818e249401b82b30191345660483890a0e10ea689c6ef1146344a48bc033122d1c6627c871891db202438b88048f7b23cc476893a84db0d7445188f50f7a1f1429b871504d92f161c4854d8a9a2f12235c46b08c5344e2f788689a1f18fc32083889a1b1fac4e249b792520d74153456b924e142c4db88391a1a15ac53f4d0d8a8e134a481c6191205341e49388390aa216d2682c123129d179e2fb85e6812b24bc41c80949a071bbc17d4b13925e1fac5894cf38ca233ca680c9150d8a1ab22b2c1fd0ac933de0d68653042933d61b98351068d0dae1b5880d0689141630585f70a0933ce2a78c0699e308a44ad4ceb8a5614ec4214cc58ade15ec6624ce98a1210ea673c79115291bc61b5880d068d087e10f821c8dcf1b9c3784cd58a7e3352672c81d0dde1cea564c477127e2b22671c8a30e1e226a670c1af19ad337e58e84b899771e4465d45358a6a240a66ec6ef107d2e364ef8b7a94bb18d431d83c88b6706740cb885d0b6626a452e49b3971a08045c7485f90ba217c27e89b30b65336e5f984fb90662012276c4fb093213b41c44cd7823e253a525c2ff149523de53984f311ed3326510817a977324443908bb898ef207458f44038b5a13d40bb404389121fd2017c02f00850f1e1e38403189531d60f785a498db1a0433f8a5098d714243124b778a0e28da5b1c64112052d563bf83c89593189c3828ac8927b24f43824a8588d21224231440188d211b449c43fb87121bdc34d43c787f61004664812b150a0f1c2658b2b12262d5446b88fd125d2d5635283c6950b121447283b8878f0f1c3598cc90c92335a0c9cb550325) (ReplayFast.packedGroup 6 0xe9c422824b1b1102b602680ac8be724b41268a12820f19fc2f94105820e2c04082884496cf2d9c4cf8844946f162c56880db04391bee2588de68bcb15dc51b84f10df5128e1c583e50bc90fe625183f89bcb24b41ac80831bca03241908073163537561c584b1051237526f3c28913b5333e4598cce9bcb24b41ac8083063929ae49485670e1e1cf45354de3934a1cfa60ec71b093230723c3c3c90f0e1cf26c2c7911b09078655b81e114e537862d880ff0b790bb617683110ed5377e4518864969f11e40d58b4e814f06ac23c80a696fb12bc488845c96a3123c5be425b920223f422d424984b60e9a054c3a7049202a2553c92f105e1ec252bc64916a101ae045806b03a1269e04480c892f7269c52b485781322a9a222c12108891e1604180c88d7f1afc366894a8abf252c2af47838256215a1b6c36d084d12f63c28783097918fe31f85e680eb24b44bd831e80d724b403a897b00d52e1e5b68b870f6901ae03a806b063d377614087170e69300611e88330691207e40f8c009bb710ac0bd4dd990b63452034cc6700d236da65ac28104e60374494468d924a24a401e8b3d0d191aee26c84d5166a2d245b784e90d760f7a60fc475071a1172133c6c715710986130826713892ffe40f835915bd2ad62f68ab497db1dec5f6451b8a36307a0e7c081039d2c161258a1495c70e2c4228ae28d131a2434342ef85de0fd21b1c36316090f5e1ce83d68b7724bc41985ba97d71acc241808b17d5200e095817680b728ec052805a888f20443d28802884f109c2234aa3844a2b4c10c493585122a8a400c4ab14990f7e26c84d5166a2d243aa880117fe2d9428d83df196a24d26ebc41b15fd375620b8afe96071c545818388952724bc1678a928db31af436c478595621e1425e425b908a096c1f0431b8e1a0c6a0e7c12b039d374e37b810889f71e4427d407d870e34b403e4901920224ba310c6c70c41374641989ac9b9f319c4924dcd8e6227ba6e5c35d0ab62f224d6c9ad0bf9372612d83d88313053c50a818894af302c1c342d785ae26d452b4dc78d7a252a655c8e90ea126e66968d688db732ac36d85e889bb13744dc84d29b8b1be46024dc3847a0ddc3d342718b0e09c22f4ccf90d4617a25afc7510a562d7a6e0c3b307c12a265448ab0978b15045e2446b873a11aa515c1af1455279e363894082c712ac0b1415f82be06bc09a8d04813b249c07b809c82c7058c1148b308f03211c5b4477f987e27ac4f38c5518ae1e04626877f17ea186c5cbcb9709b530863478c21040136fe1d2888e993b2fd464e4d71830e17bc6b84dbd91461c3c44a4dbb8d521aac4474db9923e24ca1cbc9250aee0e5a679c4991096218c12bc9270d8e33ca0f3c25703ce218a6dbc03d06ba031a6dac6bd0ced36ce2a886749b5f244c5e942bf91aa2344447401b80360afa637c9d318dd0afe00c801d057d101e631840689371c3c24d44cf899e24cc6d74db18efa30aa6d7c98f126d36b63778cbe9b53105c6d4485990b2223a3a2c6ef0e8936ae0df82189b5304ac0bd4da78556369658b84b69b470ddc4ac4da186ba0d126cfc35307c93676494881d09e21a2a6cdc22f0431366623a81ab08b9365e494870f11ed365637b8cbc8b7715442dd4d919b222dea6c9c60f12260ab43598b2b0de1321e2948c868c7314ac31c894a8da31b143078cb88b6f20c447f86d10b6d209e14288269b231ba441d4d8f91321b0c30884969b1b2b4410a4d8b9a56043a6c4c4170256120c1e148d9903a23622a2c5450cf129c638b8915112508d653885010469361e2b78b3c8fb716ec4e487da99731acc65c4d85922a16146af4d83928633526c0c1ad0c92116a3b7c5670edd35fe1e98a06946b1b1431e8d6e90cf249c2858839146a29944338c089afb07b43a04d7b91ea2d0a60fc98f126928d63658609146a302460f4d0d8a1230725a1c53d1a192b7e56f8b430f6d14c63f58531138935e611e8d7490bf061c42f451599561452097c9270d9620d40974d7797ee31323b7c5010edd35be2fa867f1add35d62b38a910a022ada6aac1570a1926d64da86788c5717d433b43838a7635520c9cb7916ca2cb458e8a9709b21d54492819312620e0a11ac2350c5535ce4a1821c837724a413e81ba9ae318f453c866a8a271214472845c89bf137c28943f790da0fda6b7c679136a29625cecb9d1755354656182cb158118ce40e8b410e7613c41c446318c6218cc49d4cf3924e154441c8a8b1a290e5e492881d09e20e5a678c9c916252cfe29e85490ad118de525899b0c6d26ce4cd845c88fb09cc5e44383926e11f458b8b3f15862b0448f8103000a26ca051c37f01460e0a66eca230ab91b9e42486e699ab052c6a84cb3880a1d52657c0d3019932766268c9598c62ca2644c2ff190f0d541a24b5d86120c2c6a34ae18ab6158a36bc09f123118de17f86d686d71894314836b0bee18e431b8b5c8ebb1c7c42d875d15c1319e01e835d0189316623c808d03a117ce49382cb14f213fc269446b890e11aa2f5c84b0c9e17ac2f98c528ff7249c28586cf0ff5308e0a58cf097ff2d945b6892319652fce37b823a97bf32746574bb189c6317c3be44779a1211da495c38d08ea24aa267cb650a3624dc65a84ce948723fc5214b779012319c5afc9b10f852d062b98cf2864f1fb41934b3f963a))) (q (ReplayFast.packedGroup 6 0x39e1ce84ab125e0124352869f0d5208ac45980e6845722cc5ee81b118320a4c115427b924e16142c0857d0aa235ac60c835905220bfc13e82930502250c12d8bef1252142c5ac82cf10fe17dc2b383fa83630e742398053082e041c1ea88b3125e15ec41787211aea029a073c4ab03621a7c02486a5125e1aa41ce84ab050209ec00683cf001e0a0c6f489290b0e20bc42681ab01cd09ee34f80490d4a24bc3548bdd073a08ac2c3858910c506c660c85870b12218a073cbdd1aea060c3848be301ce06c2115c281095631a46f8829105fe08f449489431aea096c53481b197663162053c473082e24a41b4803d049a111450d827a81430234053405380a6249401b83591041014e0ab856f124e014c149802e80a702840298783082e055c1c38121009904e625882ff0271014e20b8053116615cc2bb86a90d5601ca031c5730aee018a050c1b105020282031cae5165e181403141b18af612c41808343047a24bc00985211252005449a800300921a9434f86a9116604e40d8856f1742249a0d8c8fd0e1e039c239856c8273250c38340e7917e028e5348a90814315ec2588015128624bc1ce80130a4224a418089350aee1a9434f86a9014611e43c78df311aa18142f385f70cee173c16985490fa21f5405040a39252000c00340a18ace1a6a031c6f71049001e2588935009222cc1ce830104b61a9434f86a90d5611cc3838a0f0f1e15b4004872d1656122c45f8a6904a2235c3268a9110562fbc46e8ab106ae0d3c003849107ca154c03183c080e7218c6714063862a2462024c6a50d3e055c05084b1153e0a040d8892d125e11cc13e828905220a4c494806300320bfc4a186df0272004c2b68a69045615bc493822900921d644598a351af1018e1c581b1125a105c03984b1153e09f4494829305221aac0d8892d125e018c2398a7b05fe1b7c6f980a3108e37940738a57071215b46bf407388e6041c2588a9f05260a440d8892d02ae0bfc4a180730ade249c04c8138845724941ac80370a4506261ac89a6813301fc04c891882730a4c1488df7140d041e4078b0081d322ac4578ab080c7018c0d8892d09622a7c0ab829105260c0c6a084b1153e0a4c148801f003224bc0d8892d02ae0284352869f041a08a438389270da615bc23985f919e60e52039c92d124a0d64044899f00e62c3a031c92f036224b42588a9f0502055c05086a50d3e275c2c2856f0aa2249413e828905220a4c181835914c224a41c88a2d183a04e4074820d045608a4031839481d3154416784210cea04e41c584390312233c28780e90dea25740838b6693af249c11484b1153e055c14882931a811d66075855303110e465f189d70eb1062621c8139031200740118a12836324bc0d8815709622a7c3558391166211d411489270b0215f45e982910526156c6f94df7826a0e520d8c4b1153e055c1c8812b166211d411489270ade24940d88a069453360c1498a289beb09f464f4df3928611826f5c39d1725233e467869a9bcb0bfc1e785810aee249c4928c7f0522360a073c3d10afa15cc493892519aa06f46f440a38b0a058c49340a189622b1a031c30b037e24941ac82770106298403180c90142039c0514395870e0e546614a2d924a28b424a4a4f8ef6293a41dc7bf1076023c06247a7925e186447e87a69bc7123c1c681329bb32e9410a4dcb8aa22a2a678c92f0a921fac47e879519e22f6268ec8fd1a3926ce38f86e688c326cc2304d1d8f2a211c68e4db7871a2c061d38845160104e62fc81390cdd36b627a82a10e8122de28788b69b23093c6d6468990a2125c28386889b13105c40749a7924a155c4d383a680a724a413e80529af724a46f18742808301044944a1b92520a0c50d4981829e26024e8c65313a10a9e601824f054d029601a80a49aa306740cb8af51aa2249a6b8c4750356248237ec9270ae220cc37e447f88f62c7423f46338c6624a25ffc35d17fd157e2af892c84db09b449645e58bca24a2679cde512491e1e4248cf28a371e1c49443df8a360f7a6afc2731b95336e496881d1b212d7e5af892c97f71e4466d49f58ca62fea0d2c1a513e91aee24c8dd889c3138435d476f830e1dba5aec1df1ae11d764c88b5c8eb71d6c3ae4d138f22357a4f6c7a513d9343647a8d1289db050c2764cb58c9237aa60ec82f1b111a2609f8c1c870b0e143444c67851232d25f6cbed12510b5e16882d686371e4418d4c219b6e24924f3c9e7124d057e1d1815e8c1b18346864c0b98ce2492537c79714dd0e0e1c1892c8a6314c44964b43968624b246cc8d9125926d66bd892c8da318f436847098e12116a33bc9b50ced137626e892680ab0a2c02a46938d263082471c28f181509464718250904f0e844134b418f2e2d022a6c7970a99187e007861e86f70d8c1bd4df1895209f4644425784ae0e226f7c03f01892dde5bb892c815b0efc056817a9bdb0a141458ad3050a2b545d28136929b211c6ef4901974a013246fc12b11bd20b6494803b1059202e405824891bf10a44a648cd835a2404466845a905b0b8415445c591be17123f7cd2d14950fce3f7882d07e537ae4898b208f07120c122878292cf0f844b383dc9bd3281c60d46cd8d9a002221ec393087914963bd85249bcf0d5c1a783e49b1308f41a54b0184960f024b7c12b090625bc61b4a138716) (q (ReplayFast.packedGroup 6 0x102e3ac876887fb1c346ba43f78a7a1a043f58568873f37044e542619316317a0f0c2910526103c2d6827d12521bbc1fe840f08160a4c1488879111612cc69682610a2624bc2ad830d0dce0f4c240890904c223ac144827d1252243c445888110f2102c4898291052634b4259848508be144c186892f0dce156c1e981e10c021dd45f187b3025a1af42a4839f0e920fda1cfc881111a21f408f839e89031cec240803f14151206319892487ef1d343f041e1925e2f8c49486ef0e8607843d983890a9e04b2130c27d12521bbc1fe840f10f2222c5b3827d05220a4c4898d2d0966102c440888d1116098434e83f7125e1b9c49487750ef634b43f78be30902065c4dc855b02be0424284887c8903159c29584c716c50fde23a845e84c324bc1488293122634b4484890f04fa24a4207840b096609844dc84750ab6117c091894f17c617e42478481070a1fa41fb4261925e09f4494877b05220a4c4898d2d0966102c3f785670a5611d4263845f04c21ea25b3ca731af6249401f8af896c7098409647a997c604b22d6cad10b59132639087a905fe2f0c40240138026003429484c896c31acc29f8cc696bb11e4254839d08cd25fe62f8b61194a25fa5acc35d179117ce49683690be52d16496879512f12cfe36785f70da52c3e00a82431a2d14d632c853495ef20745f6474191ce118218fc321063e0d8c127874095c71fc44974481870a36d430043f989020d5c1fc4acb84fa12a420843a98752335a09bcad3026e0e1a2d6c4b1042916a62d485ac8daf2b4c36b445d861a1e5422e49e5882e2792551c28104e6377c4944a838296257a52bcbf1125129561ea8ae2947306c455149418a16250251bc8fd1b6528b61ae8273190528ae42388b8943f055c3c445f18e4217c250dcb8708e11ed63da8b851427271c5bc4a1186c6261a4f4c6770d92371a21ac221043910c62188435127127961c98d9093af093c6d649ab87a61c5249dccdf1261128635886b7127511be2fc86c50c4910b6250842d08dd0c1e4968307143d267e1d18a2a933b11d41c68462932f27944f48ca518991d5626c875492f7142c3678a39145d25762a88941907216f23bbc4910dfd1a46359853f11ea2d72343cd4b125117ee2a6885b0bf50e163bc8777070a1a44343473d8e7a24a20a6c14d13550bb649786f505da1da43d8830d114d24d63878d7491c715dc2b98bba91bb1c3c54847cf86ee35620f4cbe303d11cf62b3873d0f9d233e48a87d48be317c445982eb0ed923363c88bb490772c541ae8344804724b43db881f107500760108023003a11cc6db48bf871a2f421b0c3611b3d016e0638b3d00b517ee41c85fb178921fe45987211125213641786f70b71050e0a189270d9e2bdc4198dca908322cc67e483d8d9e15444e0480f970a2e6a3edc3cd077d139e2738d1e8fab1c5c6ef47d1987e1df46a2469b836e1a6a3c0c9270d9e25023b9c8b317c91dbe35e86ac83d317e40f48b588eb307cc3b9472b924e1b1c2a88dd08e13244c3c047078aa220cc2e846a9974e126465c458d8b26163442142cf8d8e1544167469f9226037234dc48f0e1119e667289288c7f295449345e7825601322e7c429132e15b45414587825630e2097c50b025d145e30b85168a4324a41b4803d1421096661b84830256022c0268106847f08fc12c451f97c623f423144c78f2a1e646b444c1973e02b2251c927047a2ef45b1443b8e5610ea195c38915ca18320bcc841098e08cc1e440a58e2e037202ec76906561dc201ac929006a029402e8178888b203c0838021134d10de09180171a5a11d45cf43fb924e20e44f343918956312a1b6c679119a19c21b2c38d07ca0efa187c2ff141d0b4e3ca8b4512590a3e53c852b167e0f22143c9270aa220cc36385850b690a0e0d58aca84f7194c5df422b8bee1b1453c8676836305543c44139925e1bd4602412d8fb624ba073c22f0d8a085a053c92f0a561bd43c88aa680c706f466140078956001c0db848f1bd5014e3028b68800f12ac0ab80070956055c1e785810b1215dc4938925183231a41488a36800f001c2be85870ae6249c4928c1918d20a441498a36800f039c1ce892f00a60124352869f0d52001c053857b1be20bfc03185f70bce2f6c33b812d035611e40e986930a0222cc31240639252018c40040a7800e039c1ce84ab125e1a9435486ab124a029c1c486f702721bdc3728ae5097628141868800827304e44ce8928827330642608721049e31e2053c5e717b604b45a7406597c623f43844007873a12ac02981571b12105c23981070042029c1ce847300a6105c08383d501ce12ac49780490d4a1a7c354856f0af624d44938df105fe24a4459870f17ba35d42b3823d099a27245f78ab705220a4c3b78357069e143c09c894300ca08b41108adb0946317409681210c7e281c3028006814f24941b680a7036235ac21b8585050e0a3c4938943134e08741b2822d04422b6c2518c4102420c3c42b897a83630e742398053082e041c1ea84ab125e0124352869f0d5222cc3878bdd1aea06c411e8c6881cf06ac07389250aee15cc17f84ab092e1c1a073c4ab01ce06dc24782ff1079039e1ce84ab125e1a9434f827b0956014c0738d6b126a238c2c3858910c60e7425581571b12105c2398437020e125c14380211be6269c28f830f13c1) (ReplayFast.packedGroup 6 0x46a435c60f1166276236ac60f0da91d8e13c87628f2f00542d046bd987e35dc35e4763807a10a412189b68e8b12b45da46f38c1e1bc236cc92d0a5607c235ecc951b6229ba357c7a911fa2a4a0f9c1f31af907b60d581ec8a8b1bcc1e4852185ae3432246c909121e12f221cc9131455028e16780a2885f1a042a2432597ce34e421741ed924a07b449483250872123401e835d0a1e24bc56283d319ba287458a448d99aa249a21cc43919aa249a21cc92f064a153449281ed125200f448a87210a0e2b141cd886316c610ac4b481c91815105658d8926854b24a401e8369049a14844c182a4864b0c9466a8926864b13fc1928cd5124d0c960f68925125a24bc4948473071a0da429081191352123431e86c70aa2147c53682cf07921bd42e887d906062b8c192439b88720e7451142d183e6266a0f6c92f124a0e341cd853719421abc0f6884b10921abc497839b0232156c1e78bc519aa249a0f6c30d136a0e3428781190ab610546de81ed116a3434438897105a11abe497839b183e14de489884715d10e6e1c6892d19421cb2168c2d110da21ac33f86ef11ea18f416b86bd0d9223bc3db839b13d107c629b8797138907be5ba831a83db228c3878567112a22ac457875f0ec61ec43f287e90a5607bc0f881ed0e8a206c4778ab10d5e1b62562c9b31735288e0a78ac4882b0a4c5114165871a059420a4be58aaa15242484bdb92c6286220ac439082a2b2a1d4c3a917871b8c5974bbf8ab606925dac38d17691f1e47487950f8d2cd64088a10873724241cd497f92fe3212160cb3505812ef60d6864919410b865588676844706dc1114039925209cc17080388447088c10e46458c8a185465c443d851212a421e469f8e1e1a7a5dac2ff08e62f4200ac017002a2c546434b67925a1e545b34bab9146218c448406d80da041a4f6c8e713d92e9e126847300d92e86496836901060c72171cd7705c529be6198a6e9737141c5e24b99891a157236dcc970db52e566948d5294df23c45374325925a09342398324863b24b4126847306392e1635a8bd68dcb1c2c3724afb972a1322206c3a50c26103444745dd885210ac2ee892882b70e1c0ad8afa89eb262427a49478f52235a23ec2ff06aa11f2171cc9505c6251a5b9c1f518892dc63c8875096df122c2438938935f02344d74b67995624b25b1c61511212d664078b65170d2d2e242846080b3143c02c45a19a5a18da1b7c08f0b420dba109c4ad04251d6650387589693093c3a144438bd2110c28c44e3986a138a4cdc1ed0e7d102e205892e87bb105c65f43d987b2266c1ee4b29924e20cc2c28b1b8d8e303a502c78b1a4a040425b4741890a1d02372c6e514092c3e40e8c16960b105c0264af784fa3682562c41b15952a8e58e840880730d7401c4989965a2622537cc95128e25b66528c4881db249c1bb80ec89eb2c7426c44d5892e0ab2020c4f50081102626a8b49081225b43aa49cb925e15444e542138452084a518c1cb0189286e5938a308153201c05445c7924e0314066856f0b8e16a2246c4ad04fe156c0d2440b905e102a244c489091a0b7201cc0390551282e6a98c45115207d43374a098642011458d42c185822d224f0c92d11ea1efa02cc0590c4918e63f486310c71275617983110e7d272e497883918090ff641783fc8cdf2de4692449d8d8a19ba0fbc1f7093925f61df897d0775265e5c08b96931731dc496412f924e16140974989880a2cd42048b1d1965135e49686ef11ea31bc26b44bf93aa12fa4a3cc65165124c66328b4a9247318c5a548f197ee313a45bcbf5132d136e5cc84da91532e645d5447f88fe2dca005c47f001511ee23d8b70909b11ec5b947f988f6002a25cc4b912451e2e25c893089b312e45b744d589b21e2a18fc4d909a909b61ac826c837326240dc407580ea0c7a395c72b125d1aa631e86a8826f2e9409b46d7801a1b5a270c27f116d08ae322822a87bf13841ef47858f0a24ba3d1c417158918ce319892c8e230a24551446f84e62d621d4caf71251054e0a983a8826b04d423747078f462132276c707125d128e1bb84a2873723c445440638736018a053c1df014d0b4e3d282d2834b0e340d24149828213b208cc149023116a63fc892687ef15241fb45358f4214d2216c5a9124900460088b0e86cf0d9c216454b8a9619445044437801e10da306c7110c1919063208a6e825f04bc49344e9924e2abc57a84e8806700cc2568cd51b060c244ba49198aaa1d4213dc91313f209ea475c7ad14c51db6459876c897f25dc25f488d8e1e0ab225fca1b097d22064598884809f183c42040338066058413f804e880b101426a480f96f2263c40748798aa6171c37e47ef8c7a1b2c2b787e1095e2c823f0c34706f224ba3d9c92d05fe17ca3d4c795125d1e36362878c8a4709fc2914119826a0462291c35904f200f429141a38602068a1b7c925128e0dbc06447858fd6098c096476f83da31d20dcc1b90f1d1d6620b815b08211b861ae827d068d102e20586e08dcf12b46b540c38486030a24fc015001a34b40e744939ac624a21cac12102922784582817a836b127c1ab83488137056c1ca407f80fe026c18081b512310fc624983f0813b249c112809c8d3b249c6048cc08c6723d468141bb849e1bbc0dd45ad8356117a2b4c7851249120631e86af0edd))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c30b86150c0a30243d3414d8b2a24b2074c04f124d037e496847305fe06ac230405d925e20e43638a69059e0d644d380030146188c2a14033922612d4496838d05fe2932004c4ad125e017406f814d125200240748cbb187615bc019858e829b0a0426b87171831037e06f8929007a0d7402e8009125e32ec07486c70aa215bc019858f011a171a074c009125e017465d89290066249a06fc05d001224bc26b82ff114614dc65d8679151a09fc13c85a080bb28342568165125e07042a880e9125200246c2854d029a18f437788a301be110402a88f503da01740b1871b0e2a218c1e985ed18a6156c43485f903760d0c1f5823d1b8a0f620b1c9291b0a0d640b183630aa21b1c2a6863d0dde228c47a8a5714a61d0c0f789d30f26289c17d823d06f22a2c11b81e7156a17ac45e886883df154436386ef11462ffc16786ef11461f145ff87cb0f9a17ac5458b0282cb12b40b281c101d224a449780091b0a15340a680df00aa07b460c834503de154436389291b0a153431e88a3068e0d140b187e1047a1e642ad8581087a0f4c5e288630466151458141ef9356156a0e0c927095a01720b2c92f00ba264406f814d001203a449486ef114632043c888090e2e34ac0e0405d81be05340f7800901d224a4497805d122a05920f7c37700aa0d0c4cf855a829b0024497863d01d224a437788a301be23d4140814d0c2a185c2a081ef0a9a361436388630a422ffc2568055130e267c2ad41ef895a249c06f828500aa360a0e0c9290dde23d4410810f107d053649780e9029a002406f81c112520a0437788a311ea0d8c1ac8339066e294c3a181ef0cfe29e45ff852b06261e4c17d865f0cc621a4425848d085d07be2a886c70c7a19dc0dd8674838305340748929125e00246c280df00aa12b44c3899f0ab506ee1c68ca3076a11920a6c4ad124e037c14280551b0503a6074814d0b0a1b1c4978551106630846f084ad03d9053625680df04e601544cf855c81d3037c49384ad04e60d7402a8bc90612360a06fc0e9001224bc02e89b311ea06ec2a686c70aa220e424c814d0376002449789b306ba00f46058c2101be2c1c51881c1095a24bc41c80090a6e26cc0f6858f08c210f460487990b9a174c2f58c2d0791053649488a30dde1c3c6308891175622bc455884b0b02141c21786bb0902378435a803f019625544a580c7011e0d8c17d40df8d8e308449788390aa203fc06f84ad03da16f42c28c0907a605320ddcc23124d05964d981ef04e2212c18240e9925e12ec41c85510d8e00242a6863d096a07b44df89b311ea059449784bb107212d431e81ed121200244d988f506ba00f40748915006503a64f3843d0d2e30242f685eb018e043c16585d501d219aa0b2c92911461c3c0b284b5009d05964f3843d04ae1a5c11985ed03760592074c0e905d912ee25a8927009f06ac66a40098012017448a804e860b1c8448a88a316c60c1445c44b38a160fea004c4ad141a12cc494892f00ba24b417f83590c7a0d24546823d04f209fc26e8009096600cc4944009924e1b1c2a885a90e1223f400484bb0f5a1eac33a81ed09321a0c33e843d0872353c2ea889c8b5324a449682ff151a09fc13c85a089bb24b417f848511ce37ca259c4b300ba24bc49684dd0b2b06ac31b44dd8d3e1c2430a86170c0912ce49682ff03561d0221ec9270aa21372217cc090c41059641c884b0bd60f2437686f510d20c4c0b289cf0ed50f5e4948c290fa10b5e49682ff174220ea137ca4f152106ee493853d0a8e19ac13784dc82cb20e43b8405d91f612a421e805c82c71fac29e89b50c661e64508405d925e05940b18c23124e20e42a686c70aa223d431e81bb073624a4451870f10da07b4269823300ba249c363863d125e17bc16b878710d101762a184210b9210bc5f188ff11f217e41eb86f90ee2017430088ef17090786140870d0689058e0b1892d073a0e6c494870f1146001c17f892f124e20e4363863d07f6105468381ed0b7e16543ef82671001059621e8915096624bc0f0892702ca244c259891518360a4c14885a082cb24b42c7856f03da16a41ae827d096605941a245a98a6e24a4387839d125a24a449386c7096618f449788a30b520b5c4438d0c8b53249c41c85510d8e24b426e8233125218f42108be30a8626d43cc86fe846708cc2d444219252249c2a8883914da10842a185a9954229ca2c7c92d11ea249c363892f0aa220e41fd84150b5207b42c785950b321a445b0852b1025212649383fb0afa20e42a884dd0d8e18f453684210a861dc455085d30dee345406483d3010637a20f0c4b31092078454f4849896624544968c1b052228a233cc8490cf216541fb42e18c7a0b82182c61706091f8e0d58cd4860b0c1453d83888ce723e433944bb907215bc11886490d66099c47e85510d8e27d4534895d0f56214437b871f07921f8c17984ba80131b2400446458a9a24543228bfa92bb13fc2e0895c92e306f408c496d96f2263c4cb496991662ada498c41f05dd248e3c58d6691ef2e5c4384895849e0eea412c825071121c66148929187e1df464e486d8d8e15bc34885b311ed1f4661987d090931a4447b48138dda0bea0c4cbe3161900864248812803f248c4b689308033008400f8019031224922edcac30bb62b021d4c929103a0ea42b2411b8746) (ReplayFast.packedGroup 6 0x2b343c58a05033a247a0ddcb65165a359c6d283de815f038c012892d015e1cb449440e381c624b40d584ad0c6d038e07180250e4222cc42389110722223c3098c4281e72dbc5ae40e3925e249407987fb125a12b4009c013084609e410c8d4713320c04071895880270d541a38013068a0bf46a38ad1174a069c0dd80e5042d0f666588926870b216c4bd42458a121862079c929004a03cc45988a30e1e126c36184b50c261e240798025124a24a438788a311661b0c309849b096a08540d680e7048a26941254245925222cc24d84b50e1e228c361861301ce08540d6892911661c3c45186c30c22182c49781950dca0914494870f11461f7c12f892e849724a438788a311661b0c308860b125e06543728a6b048b10942fa83ec832b06740c1892f11fa18142a4826b13920652079c4b11895009601284ad01e50096496802509062892012c925004a091432e89290c1a196c57284d5035a24b41c5841702ae0962122c92d0906289401281ad125a120c494838511661c3c095856d173e0f6425a86591b1e10ac1db824504962e941c680ac87b324b424189290ada1c3c4598025035a351c10a82450c262c941db4385896200940d684ea841b173c46f40f3835624b424182ff08c102be13e84d0804b009449684831449019e17f81a4804b019c012892d0716105c0cf815704b1019e0128067125901d61c2867680cf24a4241838b082e03f43c1812b02ae05dc12c80ad15a20f540458027039a081425880e7125e1c3c459825f099a19dc2fa88dc804b0f64494870f116624b42418925025615b41f8860f0c1a1b1448982ad1b7e224c0a4885909aa2cac05e8807048a1ab44808ba510062c0412c8cc900820f540458beb166e08345688567015e019c01289d700ea03cc2cf87af0a950fc6494892d090615b438788b3095a0ea21f5c4ad007d0f6649682ff095a00fa1dacb79170231146d38a0a875306ac3018d470c26055459282451aad0e7e6548b14873708c40b4849684df20e4137434186ea129c1f8433f8aea2332197c57911990c8e5788d12862728cc685872f13e22ccc1578cef062633ec23b423789860f220fecd110e5d04f653e8aa103e607f45a340e984ba0e7a02dc13d06e2303202accf9191e01545558be709ca321464b805a80bf1b6c28c405b96662d5435189fb046d0026004828280371b245214009941a002400d892f01d23614494835d1066161431e86c70aa2052c3228429007a329c610868d00b637841a0833f162a001427f805f071a29e412d8bac81d3249c114814b0356256a054c429015100261c68009125a006c49783231066161448a84c908e61b1c2a880e90d510026004832f188e24b2197c92f003624b41ac832e81d31b7c074432f947a0a1a004c32f125a00246c4892d06b2002400e89a707350cbe197839b80360c8c2c284b3125d0cbe4968473003624b41ac8009122a1114215860f10fd0c8e4938229029606ac4ad4089925a02241978322864b27bc55582af064908de11b8d0b09be1cbc0f842d799de0b5a1cacc3f13d636c445b43798ba20f2219cc6f70a050c4e28889fc860b144467f42e3970627f216bcb8319fd0b2e64d89f2858b1fe44ee400b8016277213dc7f912ed08de69c896a83e334e449e41ef811e14ba0f6c3a91249079e357892e8383003c69841bb801a258a0dcc57b15f506be3f2863882cb148c4924163974e24b20a9c1f11259053632189ec8293105c2ee4143935e24b20a0cb0f125904fe09f8141028504e601984b8826310641fc4119835e054a074c707125d018e0a88062814f064405340df8e4a052202ec4b50ffd015617186bc8067102426c401b895a00cc184830b1436006a019c1a5003712b40198055026200cc02a801b08a204642ad401b80ba24bc31e8be3059e00cc6b58a171252006c50880e901bd04c609889710ab504c66b58a171252017400d892f142204c41c686fe826318f413380e98a9a244c6d78ae916ce160427b84ef0e36290206fc1ab183d00ce50b8929125e017400d80df142e24a4387892f00ba20e42a886c70c7a006c5f18491059e301409c80330d0629e445788ab0ebe1f8c07440df81be1c3c41c85510d8e18f42a68daf0d5e185c2c0850714bd03a6494870f107215442108a5b09a5037e0d5899c81471b1c2b7895c80db09fc3cb405d895a1f8c493404f882e281c4c0403f8356307a00dc01b125212b416b81230c3d006e00d86e71259006e256801a8067293c051401b941a24b41ac82ff00360d2411e838d08e624bc2328bbd0e1e00cc2b786c7059e257453480a30c46150a019c04f124d006e004838d125a2ef400e870f08e60bfc1ac892f08ca006c54f81b9183a0e6c2078d890066249c36382cf14d200fc441805c807f249c3638a69059e15441ac82ff183a105c387884909fe334402d83c910ea1d7c01f89d50fb1006e506801a80bb293c46e4033882e0d6400c8557072a15a4503401b80120e344968473125e0bfc2328bbd003a1c3c00d86150c2e053430280e90d8e20e42a886750d0a04c402e81630dee16e200dc009071a24b4239892f05fe11945de801d0e1e00cc1ac80df01d21b1c2a886750d0a04c400d805d0d320b144ff8d06803724b400e838d08e60bfc1ac827b029625c445c801b085601b402d824519e634fa0b1c92f0aa2)) (q (ReplayFast.packedGroup 6 0xf441594115925a0bfc39a830f071e15b44c3828b09162e941a783151a8604520bdc70f1682183426a417780260ddc23a892912b2254c185805f825610a402f40e38e2e20443d289110af627440718177100904a61d28ba511fa19dc33a85f90a9e0704094849682ef1ac435b856082b32444459872103261122073c0e70025052614f82a30771039e0cf812b08ea0e340ac8d71091e2e7c14581551662011c0ec8d0081c7183c44f88ad14e101d65b28aa316da2cb458e8755076901ce5cf80a880db2d945578b79165a2a5c58e875500da249c5518b6d170224946b380e30556176c0dd405582d208ec1c44013895a004a020cceb0791004e0128013035600fc184830b1a8d0096492802500820154009892f12562d043628929103a1834459860f1366107403981090656242448785f700e9038e5b28b1d165a2a5c3aa826b15462db45c08d67162e0fe202ac013124a24bc0128cbb06b6015413e841b073a12a43fd81ab08d6055c67a843508622b2a02ac4ad124a24bc0128b4101c62abc0738055152e2de45968149163a1d520a4c1ab16ca2a5c5518b6d170224943fd847502562e7c0368d67055612dc58e8b65165a2a5c49283df0bb60fe2036cb1d04d501560098925125e1fec02080251976039c5a080e3155e2de40bb806d18f62a5c18f8b6508f62a8c5c3827b029230ac4ca8b6d17021dfc398835b196e34444c68c3f1866312435e89f1035630fc02a8c5f08ea04ac4ce892118aa315c17b82f9173e0bd40fc8b6e82ef2d9454b8aa316da2e0418f847b170e24945cb84db034e24ea0a4c60f1166183455940e7802624aa071c60f116615bc41c87b907090106009804109520e4c23a8c8b0356118c23083c5079a0c2418581190eb101064978013004a2a5c4928d11197632dc07184ad002624944978025197601043fd40e392522074387825f095a0e346478cf916ca2a8c5b6892b16f22e04351831f08f62e1c13d8c29132a30fc494877d13d6263467681ab0c6e131c5778c7b011e1cc45e783250c3623da020c011071a11d401f85ad06160e3423a812b06b625f41e68ba500c62cc458a8cf515b5004e49280130082009430788b30a021b14314863b0006244c073812b029205ec0ab821101c604ac23a888d173e24a41c680a88083004c01280e7124a004c01280e30081039e48986531a3a24ba071c60f122622cc59581490256194c36286ad10a621441d2892f19e22d0423a84970656216c1dc850919d22ff4494824f0b46166c43e831111be21ba02fcba50351010649280e7124a004c36289130c1e22cc012805f0a6a1ee44ab812b0292055c0bb80e30081017e49280130ca61b14489860f1166009402f892f19e21e545a088fd0d9a2f741e48a6711ae14ac37a853911b62384096855303421c7c15a41a190561b1430788b30342143c284875701d60e2444d85f7184a0cf4172867683431b1430788b30c4a18a42fb8c73165e0df425086ac81cf1fec497404180821aea071c177160a0e2c000847503520ee4071892880bf0e3423a84ad17a2254c006c38d095a06845df800d1385004e00980e7035a12d44928025120a242c02f82170c2606ac10a42178a02061c45988e5042e0a0439284cb125e06ac10c822f0eba0daa10bc8b3125e06ac5ea8a7481cf085c4938025124a14d40734217835a12d449280251aba22cc02f88e5002624bc3ca89df136606ac10a82190c2608bc67883c917ba091416641c3924e0f242a38bd50c3906b602f80250722211c4978d1d095a196432a8b2319ed017e256805e83271c840d6405f924a009402f853501cd05661c681a1177d039e45987b910b61b3c4978cf119b1017e5d18b65152e2a8c5b68b2d124a249c5578d5d16f22e040ac81c3124e35745578cb701ce34446768a97063e2d9423d8aa3174612fc5c38471072a004c63d8731004a30fc35e8193186a31241308c85125e323c4c682cb192e2f7c157851500bd05660ac83b48387039c4598025124a1e6c40687210356310c577838d1ae2184c1ff81c30892231404941ad905e1784197849683532a045688b3882b3056462281a78bb6139a02fcced0d460b8c67c8a331a16323c02f40e7871612c4012892502ae13ac20b812b01ce06a40d385e702ee281c20883c701c624a41218baf1b19038e12780410256105c459881d0e1e0a8439d868717da21ec664847514aa0f22057c52b19b5004e0128925072202bc009892f12221c8441789b310820cfc212401381c612b41c880af108e00944598925002624a4442881d0c26085c3c48215045e06b412540e3924a1fec49740af895a120c51289290e1e15b445983a8804b009420488b301c6183c69a892d015e103c256806d80da3222207c8b30c1e0bfc494870f071a27642578a4c881324b405784ab035611e417f8460815f009405780e3125a244c435872d0502183c4598d3505fa24a2180c56f0d960c0217ec4ad191109ae54b892505fa3492057c92501c609ac05743f1972e2c5c1f8426b8ca61b140ab892f105e1e943fd88fd0952271c390860f116609ac53a8bdd153a0f221fccb65152e2a8c5b68b81124a0fe40cb819d055610221fccb6515462db45c08b2d0eaa12dc50283f88813247c49143f987be139c6b343f1972e136c15584b71a4902be25880ae8603151c2df894085fb) (q (ReplayFast.packedGroup 6 0x9449784d705fe11cc256846080433754497892d0e8a24a403380af12520094029803f095a366c033805f124e08641108925125a0bfc59a870f06ee190c0108473071a119c243848b071e23f45348d6f04a223540798ba507a2026424b84f1014615e438c843b085a20141e4850f105220c4178842b113e041c55881031a922eb2079c03f188502be44b88b281470ddc1c684ad05fe11cc4c381b5069e379c4c98939083e041c0cc82ee80bf190c492825104620e6c0b48b3f146e1c5444b86050d0619f432688b1179a206455886610cca017a033c03f095a2f1a02fc3f30bb229e2029c4ad125a0bfc2398460804300940298929125a12b402f8021014a0374633871b00c2192c496874512520094492892704622cfc38a405f80a600944738847179a1eac3d6842480a712b431b892c807f24944948025007e183c35986f10aee15cc38784d4809712b41c68ca0807f24b42568636804b12b4012848f124a00ec01f899d1252024c0478aee807f019c012c03b007e2494012892f125a24a445186ef1b3a1c3c40e8b4113660e242f5873d070602bc186879516950096494803b114600fc4928637108e244c025870f087236f451f8b630c2e22bc029805f007e308c0124053925e249c363856f00a61714683405f8c6e249401d803f0096194c489884705fe24a445188cf0c1e377c362871100c2331459a8ddd124e1ab4497823d09461544133859111fa03f442e404b807e18dc32982ff125200ec451892516ba2f8c497870f00be00fc49289290096308c012405f924e05f42b785511072028c36382cf0fbe16d42c98a6a80970a241ce892f05fe2d745f186370d8a2bfc209804b02ae04c417f843500be03ca025c9270aa205a422380b70c0a012a057c92d0fd602ba0a0c68f1239024e49687a9028100fe049875d007d024e494803b124a0514301814b0126004a0a2c92d0f5205040478aee8253052449740fd92521bac5758738815f14ec17d404d815e24b201dc03b009a0044214812b08ea052c0d440ad922a06e200ac92f02ba0584241824d002a14a41aa8b27015a021419340d9925e20e43d58338815b24bc1aa852913322fbc2a98bd8809b00ec49281a1009a02b407e892f1252145c495838d0356036207ec04d125a0bfc1f540d98aa2028c41c86c708ea12b4263851f0b72374c54940ad835612b40a3408b895a2b1a026c03b009a052c2568222809b24a40d381a1009a24942b7803b0ca614d4095814b0a2e1a24056808b085603640c78267125d02b6492856f1252194c0a5812b082e03640c78267125d022e48989290e1e2d8c45c8899033e0e2456e86e30e8e35ea026c92f124a24a40d081a7125a022c02685170e1e25bc047812909a90136497838d0342069c3638653146e154449280a304ce20e401d89290296244c496808b0a2e1c3c0958483015a05140c0885316c627d421580bd009a0f9c1008beb031502b647e8605032a0de2045c1a700760684496838b029e105c07e817f025624b424186c70ca602b404581cd040a28dc49741a7895a24bc01d892515061fea0d0c03b1846249a0cfc929103a244c3d0879f093222e40cf84968317052c0c585e716b60eda0cfc9290e1e1794361415f827a2dba027c15f071612a454f804f05220a4c18589b8831f24a440e870f1b2e159c6ed8965031e1ba439b819f079105f62b7817c833f17040bd417f89622b1a0bec6c70b6505ee27f852480bf0dcc02f4177820204e20bac389021217dc33b4159829605f20a4c7a511fa16ea09ec41f06c904a63d6817e822b093c56f403b895a00ea073c50f0c5d038e0d7862881b3249440e853b0b7e100a049c483071e15b45d2406d835618da030c3770e69017e1a7834c80ab0e4c1ee8c8b01b2105c09584750356055c260404b8ade194c6e18342807700ec6ea8012807700ec02a81ab183e0c2c1848d468077015401d82ff007d00ee492892f0ff62494496892f1976015401d8013196e06ac4ce804b18522a5c18f8b6508f62a8c5c3827b132a01541c6892f125a131c5b68925007624ac5bc8b81191e1a8c67c881d131a31ec3078d1119da2cb458e875507e222dc398832514de01b4577808f11660c040518c2714a1012e139838d06ee11d40958a8712fa0a741e583c505b2012c5cf80a8807700ec0094055925e004c49280e70126249c0718055125a0e3c1c681ab090602dc0b48605025615b400e8aef173e2e94056808f085605fc24b871510ca244c4b94055925e039c0498927016e249407181690c0a111c2a886cf0026207429a805507121c5400086e308ea06ac1c68aef011e0454095805f029201844c34115822a0bfc18c8986822b20fc3e188c70f9204f40f340e38076004a05bc655167d00ee4948273071a06ac23a812b1ae210a41ad807312fa2ebc59c803b105a0f8c0a8817506a2258405b8b6e812724940ac892d01ce024c497811500260e3c488838d035611d46b8856d1a8e2e9430786530d8a038c12c869502521e8a0acc925125e024c08a85e10e2e24445f981930e2501ce1c681ab08ea04ac0394115925224bc0498925035611d41068429125a2ce430981588127004c1bb838d035611d40958aef022a249400981ab15de05dc497881d0f2a06ac4598bf30e1e05ec621861302a20ffc3ae8d2f13b6024c56a88c3118a) (ReplayFast.packedGroup 6 0xfc0068913095e012c1c68ca08097003401f86a10d5624944948025125a2074359853f0aca0e5c025830d125e298c6368b5f0dc605d2025c00d007e1a843558925125200942578913125a20744d186b30a7e1594025848508c1014e496852b103a14fc52883c900a61172025c92d103a14fc31e804b14f20f2414682630f8219d41868188809724b440e853f0a5a2d5c4e9892e807f00fc3a2804b124a24a4012800d095e019c01f8c91124e234449688d90dc605a405c8231125d012e494802500ce0034468892f007e12bc64889270096230c48587450296184c4928251125a013c29f881d09e613f44e285ff04321ae41178b9101c5012e00684af0c0500fe1c88067001a244468888c911a623445d184af004a24a449280fd043208bc110822d14b2310c0a8875d071a1c3c49780af007e007c2398a0f090e04c4025819109e6097c4c38061069e379c4518b6f1326146c39d841f07ea093c0b583c2809724bc012800d00ce234c257891101fa086411788c9045229644de80af0792310c5d188d11a2205443ae803f191e169c494870f1852263c54b831f16f20b143138aa3109a203c23888b7165a08b41108cb71216249458e8755009624a41288a3707e602d4544404b955e017c5ce8c3311e2101c4f780f318fa29bc5558be709ca028c08188eb1252228c08182390095028e4de838d141e121c64786a3196e3444676806105c60f5c6428c97166633bc182844280c3018456a8099014500fe49486a31852263c54b831f16f20b143138229154621344078471116e2cb465b8925125a31ec01f88d9009e14fc40e898d0e6233b437486e30bb613cc55f8cf9191e27bc15789fb028a02dc4444145955e13d45ce8c3314de2aac5f38a331a1614642f48cef1666325c6428bb1163a133a098cb3506f622cc49a41039252228c28286eb05e235ec27882eb1049040644f8a7281fb0094006806711a6249c25780fd1b362494494816911a214cc461892f016e28dc1c48685000211d45d2812b0cce075c042898a81e714fc29580f281fb00342578602816b0bcc17480b4809724a437588231af50086496838d091e252448c401f86ae109a006c021004a007c4928929001a24bc51a872d091e0e3408184a9061e24b440e87a912f20f72006c92f0042009400f8925001a24a41c681010952012c247830f01f9012e08086490d8a23f4534856711661c3c55b85010096013a081c60d0c921acc44682510e1e183c462849716561b54356874502a6227c35f892c82031c3c6c940fd92521c3c49286b3125a013c29f881d0ef61dbc4b4401f803e0084494800d004a2494564892701fa24bc118870f02d232f437b80b881fb003400f8ac912522494497870f095a03f2049c183012503f649388390a16333c12f8093833a070a00fc093003d02be2a486811759024e25681570429013e496881d16cd007e0128021095a366c321801f1ade24ba00fc92900420034387894d0d460e3461480251746013c5968a97163a1d5449284ad1b36024c557805f173a30cc61f831f15462134407847118e20f5c00f8927043208b41108ced116634443be8b79131e0b1431389eb080e190c67c80af05fe11cc5078be3125e323c12f89bd14d235d455583fd17de32dc6f38be707820c4c18b8ace815f24a43878925125a14fc40e87a911d224bc12f855881271c3c45986430a161ee40b48195125e35bc667404f924a052c10987fb125d00fe496853f0125008625689290e1e019c012892f00421c0451a4021807e24bc00680fd1252019c012803f193224b41cb8925103a14fc1c9892f0d661b14010804f007d008601084f303da169430480ae81fb24944948c99125a2074012853f0726123c4a48555179e2dec3bd850111662ada057c5f7040d0086496852b0042150422e822b00a712145ab404b8d66001c379403f925e24940128067001a24a438788b304be183c6df8ca11252307c18685e3004324b429f881d179e28d41158b4116be1b8c195400d809600940298021007e24a4492892f103a1d145a28827196a00344934053925600fa025c92f00420094025803f124a2b244938929046205a45e9404b925600fe49289290042009401f804b072e24bc5a08dae8097009401f8643124a24a4010881d0a7e24bc57488fd10a212b46cd8d6f14d2012c2f08bd3084a15e438c852b01e60f22025c025004200fc4978ae9124a24a402580530736249c2568219045a088455788fd0c86366c5348d6f0f521a8c6ea8cf919da0e945d18cb7191e03f423982ff015e261a07ecb79152e0c7c4c782c51852189c551884d16b211c445b8b2d1a2226344928929103a14fc63d8bcf0e62247c4f184f5173a30cc5378aab17ce0c4c64b8c8517622c7426740f38dd21f1a057c3171bce0f02029c4ad02960852025c6431a3900fe01f8925004a1b44033403f9baa12b40128925007e014c033403f804200940338925125e00fc1c68c8f0d4633e42b78aaf0d8a28d4025863d1a2232dc67680af00ce24942b78c23124d02be6148b79152e0c7c012898f058a2a8c4268b59132a2cb463d898d124a24a440e853f163a1d5402f8b8112da22dc398832514de359c23a84c70a3e2f3c53489e31b71019e3ae83ea80bf2a5c551892509ea34a45618ac10202175c25b40538d661bca01fc9251252)))) (q (q (ReplayFast.packedGroup 6 0x11cc5f1864903262f440578191079105166b2863d0d8a064423986df028a1e940d58460829305241858309035637620cec8b30c5224b44978a75156e14ac14783c906fa0ca403582e70f0a23fc3de41799166249c3dc850b0be21db441a82cd145e05e43dd826915e21ff43fb4149871a05246cc4197925a22cc37788f517762ff428487750ace18a41478a69033a0b9c47f88f9103618020a2c92f1ade20bc057814482930524309816a8293002445981b5114e06e446081490c8606ec52c82bf125e29d453483c90dea065c1c6807a837708bc2d541b982ae05aa0dac4590eb905260db81b1162206e40db8b110362156c45380091a7a249c0a48a47143e22cc15f88c1036906e62ad848f161906d6493850b125e20e451785470f7604b20d9c9270d960f620d7c70f11660b34667417f8c8619fc1f78d6f02fe23f41178927175a0ddc6a64021836e0082032c7fd00c906b6247838d08be2a14494827306ba0b7458c8ae116a20f8c1d783b30fb906a6053835d193e0d1c186823d1859069e11e882f0dc1064e49788b305fe30ec5f782bf0325068e5a1826e82ff23f4321855102fd06864968b430ace2adc280852b0ea20dbc4e2419f925a1ea44748b430ace35d455b85010a122d9c36c8389199a0dea0cec92d0a7a1fac17d41999252159c0ab84b106960d145f781e105220a4c6ba8d7310ea036c55d8a72831324b43408be5168500ce01989271ace284c0c4417582ea28445b341978f4a102a0cac5cb046d02de047859d016d064e37a8ad6828b1c8c0a241778482249c01e836902a205545d28527010609dc43c80cc827331140bb8139188906464598a75137608d2068c08304ee03440664183905e339a0b1c5490ce104e60b181830271063e59e803482eb05d4496418b9b56086a0c4c927155e2bd449940b58ece02d20c2cddb182a29ca099c1330491060e6a884b6807f2abc58e803e810b2cb4659893b1aa2281202cc92713820b842a980f100b20cb4042417f83be065c0c386cf01f905f647e84ec82eb20245b840618f8601844e2416b83560852071c0e308fd058e5ca816282d31b042af416396e619bc45440f391ca03ca0b0c27f06890576271897e829f0e342aa4149845e1b2c10c4093832e024a0a3cba5023504fe488813f17a503f653c83c90bea19ea06fc0d301be137a079c9110ae2203439484fa80cb249c4198473071a1a6c0d589270d9e15442308065060620f42fa89ac801b003449287fb125d039e21f82270681038e4c484050581038668581fc81bf344469040d39a221c0a05bcdef12490216117818501cd01be1d18bda80d72714079405d920e037a025c4ab00b900ee3628d9a806713a44938aaf15ea00ca00fc90d0291005e252801e802b06cc69940138ec624a2006c4ad002e003423e804b002e0bfc256800d12b20dcc071801319120a046f880b7124a0d9c00a801700960bfc256800d06aa24bc5f780e3016e004c32188fd19120a046f88925116614146c98d9b1a7a086452c8a690452240c3028a9d07922f1c53a401588e609341c683c115b6364c10c4013816e012c497800d095a005c644827906aa0bfc01d8013002a322413f82791a5a11e447e835505fe194c016899f00d6051c07e808512360c1c4ac81d10aa60384069824705360a6450a806f04022eb200ac95f164e021400a831c809712b405b892f0f4a005c0a7864311fa11cc0a6892505fe012c0068355117e0e340b1882f0e4202a400188b30da202bc0d58d9b153a29641e4414f9846004a0a4c8b10b6d051e58a8c88828b24bc4178a9d08160f2437b8d0f015d038e0de81bf162a0bf206fc81511421f5a05bc4ad002e06ac31b40b58eca1892020c041125901761ce80b4805b1ea442388e512262da200bc4ad125a24bc02e8017035602dc3ae83ea802f24b401d89b3001a24945a08cbb0932308c00988b304e600b41e98017074605441c481c10a1204d205bc03b001a1ea447287091846312c62180130c260544139802d12222102033c38d13721bfc12188bb0796334a02ec4ad01c606ac497800d1846019c61188b303562494496892f0a7e00343d4864311d223f44898911121624146ae8bc71b3635bc3ae8959047a0ddc54a8a750a0201743148d5b1805019e0a38145125a26cc45981ab124a003431e8b411976183c36288e30d2202dc5dd83cf01be14246748149061a11844ac8da3039608f43b48be10fa6019c05783a10dae28620a2c75d183d038e0d58925125a24bc00680e3124a24b4006835b03561ea432188e9179a347402583a5002211d4095897d028a08646a38adb06160dcc4ac40e3828e26cc071875d183d0526496852b11ea277c2c6828e828f06ac008838d08ea267460f812b061625f45d78ba5070e0f340e041458d662cac379402d805a156c4ed401b921e006a098c54102072cbc60340fd990e068c58a40f3854e1efa071c6b311c61bca05bc71f0e4a1b145dd875b002502d613a8dd6803720dc00d400d83560032051c70f0ef222ac55b40678d0215243bb4061849e3582025c9110326012a02fc6310989012e474891111fa251a012c847004900fe0198b80804b24443ea400d807e0094025800d071a24bc51a84af1226178a025c04b007e0034489892a80a724b429f881d179e014c53c828f0ab2098c24885548097) (q (ReplayFast.packedGroup 6 0x22943f48169011102660da800700fe24a447482d300f2244457483a510a2214c191892700de05d400187170012007c2368a47043200ec116822115b6022441383c10e0a37642268433083e215c4054089925220241278ad916ee07cc44f88a510e607ea041c62510e62e2a037c3e9036a0d64239838f00dd01fe003835d08de261c493879d027d01e600382d3029a261c1ae8035125100764978007125a35ac0a6847306b206d41c7838d00f224bc003892d1ad605341c6801d0c860b4c47e847306b202bc0da86cf107a15440be8129146e17e407e80890d0a000c42283a7020e02cc093844b08aa05bc10a4079924e0fa4037c18b128a250c5d280d1013200dc0b9810680db0d4c23681b7091e0e341b087f5132604cc1f0871d04ba04da033c1b7148e0b4c488883311da160c2bf8497091e22fc1c68897116a04cc38e8ded01d204da00ac2d31ad6244403387170029019e6b587891a7a06dc0bb892880a724a41ae803d04e6147201fc873154a124a01ac50504d9005e428860f13f235b45e24015871e00546ea80e7002e24bc1ac8789036228e43098ba50a522b4c493807f00f2020c10c8c01187a07940ed80c9008a078c062810502e205b4059844b1b7e0e9c45a8dc8800f05244978035146a00240a480350d8a001c184830b174a0bfc496892f061a183c459803f05021c3c43087210e3e1c941a38929047a06a402985010c4a18a42fb863b10b625445a081c91815014e004892f1166219c31e8a8f04560a3c08180ff184100fe0048b2d006a263c5bc800b02921b1431e800705fe24b4497898d06120c2c5d28c7b191e183c4598c3f032229d40338cb7013601bc3be8145014633e46768aaf0d46262407187b5007e002445981490c1e01bc01a86c5000e24bc1c68a750c7a0644033830906162e941ae839f015a0d1c24280ea807f30a44ca89eb1b9a0abc4fd806d00122cb403780a3155e038c003830906162e940a48035125e06444c487b51166183c36282ff071a2bd453a863d131e2de41868b97035600fc0298a9880db21c45558be71466038406984df03e20ab4474806d17e6214c36c8be880df05240038035001224bc0c888b30d8a183c53a806706120c2c5d282ff125a0c34494835d007a043c053848508520e7c1a381a9033a08f428784e1152a250c037851e814f24a4496803d0a56008c127893e8137002445981490d8a183c003892f14ea0bfc496830d014e24a404d836313ca2d7a04dc0090292183c00382ff116600d4362892f14ea18f40538929028a105c1ce819100ce0c241858ba5125a02b424280eb068e0a4c5038943013604843ed814e81d724bc17f892d0a560c2418688b3047a0cec6168a950f6224d453c8be30a3e1be41ea867712860f6c0178844815b24bc17f892d0a560c241858ba5061a22cc0268b43034227141e480f701f2023c0028afd074e156c4a1811a8147001c49781490036002436282ff125a0c3430788b30a16025c0d1883904de0bb405188f911e606541fb40a78292001c01a8009125e064445986c50c1e29d417f892d0a5618f4186835d007a09f40d381a90836043c54787b104560a3c0ce8bf901fe14240818c2080cf24bc17f892d0a560c3448a80ad154e029c37b822b051e2dd407f831b184224a201ac00706120c2c5d282ff125a24bc00481490c1e22cc0db89c301d6087449382810e1e2184390871f0e4a08bc2858d27107224a432385fb007a0f4c15e8b9900ce1c9438f86470e1e24a449382811116106c5908b3d0069019e03386ab0aa216c2033c60f11722c84215818e809f311c00c8473020d001e0a4892f000e069451a4007925e229c00481490c1e22cc09780070d8a29d4033892902c200240a4860f125e04bc00388a70d8a22cc53a806703220fac494892d125e33c45b3804f06c606620b0c3eb125a24bc5b3837b02c9051649689b311ea1b640cb4067801222cc45381490c1e24bc0978007125a019c3628a7503220d7401e897502c237d464f895904f22fbc4ad816501b603340e58df281d7183c45981b71aca0874493822f0a16349c41c8cbd0a9a29fc1ec82690dee099435286991812123c158814f0cd5019e497812f000e24b445380090292183c459815702a2055410782110c7a1b1453a814501d600240a488a7125e04bc0ab81551166183c3628a75000e24b41ae8bef02ca019a075c92900da2c345f18461015e12142b381af04de24d45fe850f047a0dec07587510aa61e342a041919166249c6ca886682cb24bc47e82bf152905164538149000e2e64494806d091e2c32036c8b3055a21440cf4007914e00240a488b306b22fbc0a280071aca18f403680090292229c1ac8bef028a001c530803d12ea256c06d808d019901b64948935015e23f403640078c1e22cc49381b31a4e32f400385811b7615f415e8606828b0d645f78a6118fe0524459815104221d1431e814506b200f40b28b150ff609dc0418cae828b24a449a80af17c623f4586412f925e229c00481490c1e22cc097882f122a05144968cbb0f22064c4978145125a1e440a48915105e229c004860f11660844206819104b62a520c9cd650322029c295828f04562a9c07f86f718422dd418d8928828b0524497882f0012183c45388b3025e0d640a28915125e20bc30788b302ae0844206830f1942) (ReplayFast.packedGroup 6 0xfb424b84ef01f602f453940438d66207429f84f312ca2f0c2d7403d88ea013a01dcaa911461bbc39f82d103fe18ba00ec017000e006449383e90ab60484184894306162e9408d8a19004a24bc00a8021146a0bfc4968c930852007436883bd0aae308201cc017000e006449383e90ab6018c2fc81211baa0c244a1830b174a046c18682ff125e00fc0128015004218f450c81891ae60ddc51a892d0c1e14ac1e480050dd2155c5af836f1036205c00f89e10e1e12140a7851f079a01641df890f1162348a00fc92d0a560f244e280050aae0dba00cc025002a008431e801705fe24b4497803f000e361400c83e90f9e156c03185f903d21b4c4ce4019803200fc00a80210c7a005c497800906120c2c5d2860f003e010c00b892f001200540128007007e0c2c17f892d06122e9401d803906c615342fc85f700c61c542ad83cf178a1b8c101812b0079010e369883d00862f8c01889431339010e0218984807b10ac0e2403b8c1e0a0456a8063024217e44c28aa90c7607fc6ed8a728073002427e801705fe24b40128015125e36142a8803f0c1e001c1a387ef047a2a6c21e89850ba617e406380630062156a00fc38d002e0bfc4968025002a24bc6c280210aa2153431e8a35061a00fc003801f06c60cd43a88b5f13621b8c5288c6d031230bc1e78d58803f006401f8015004218f400b892f004a0e3400382ff125a36142a8830b061a007c2428039125e08f454981ab0a3d00e61a38a7715aa053c0f48062803f005c4978015004228d417f892d0a5615442a680250c7a0c3401f804d138a1d4404780b710362bf42ad83d300c61c542fc8677107a19cc33e88ff11de12f40804019871a005c17f892d004a00544978d85004228d4184830b174a0c3401f800706ba00f41398c93021e0d1c00f8017125e00540108a35004a0c3401a82ff125a23d4003804b0031007e11e803909fa1fbc00f843c807324bc2a8863d125a14ac54989c517c612140a78943008e015c6c380a8804b001c4948273007a0d7400b892f002a008451a830906162e9417f892d00720aa401d852b004a001c02983e91952357a029c00705b60e34139803d06ba005c184830b174a24bc00a84fd16520d1c3f782bb056e0ae459e8a011711009649383e91abe28b44a1811b0da2009201dc007125209cc2148d37049e0e341ae801705fe24b401e810f061a00544f080230f861214403802506be16642514021802e0c241858ba5036e087411389c3124e087c17f892d125e00fc00480150c1e001c247803b1b0a11b41c68ded026e31440188abd07ca143c05985f90c4a2c2c45a8967059226840218d3b0041010e31d8a3a8033005c17f892d0dde228c00a892f124e1534186803f007a043c0118a490a561ccc00c86ab0b0227da01dc01706120c2c5d281b7043a089c4e18927043e0054003846d1bc606b465a80248033249c27e885f003e18fa00bc92f003224b400b87a907d5005e1f580070076261c1ae8929034a005451a8035003224b4508891311d22ba45b3885110a6000c0218343050229dc1458285002e249c1c68aed08ea013c42283cd00c601f2027c929078202f408a4043847a0ddc49385510d3900ee00c892d00761e44497403b925e0064003801500761b440218a3507d624b413888090e2e183c6d78b670b1235b2021c929004a0d7401e827308de30841f7834d055224bc143806b06e20dd416f811108021b7a01dc019125a123c00a803f0c1e001c6f1838d1b0232e4012803b1b0a24ba01dc1b7124e089401d4025925201a40294019925e0064003838f08e635ac3d28df307d2019200cc007071e0e346ea847308da1d1402180151ad61b441ac806714ee11842338025125e2f8c2458487146a01ac00c8c47009e36dc20f8b3b0ad2051c56a406b924e1614395406788e61d140038d6b06b200fc00a8af3179224bc11e8927165228d436f85850bf9010e1528006807f1b1400a403b88da249c1f48d6502a2156c1bb80ed013a378c24780e7071a09241d38043086603bc04f89c31bda08fa00ac1ab002a1d741f5401f8ba6308200ec8a30dde23d43c888090e2e280c01a8d8a802b24bc00381b5003e005401f864302fe05ac6b781550076250c53b8457047d00564978007125a005400e401f925e007c4978007036a06dc69e81b1143e08645228927044e005449688e900d605d4001806700da261a035c007002a24b447481b70432089c52282d3036a24a41ae803d04e6043c236801300720aa421482dd1bb20b6c2448d3700d611a4021871d074e1fb41d581f6803f190c47e80af003a007c1c681ab036a01fc4948643000e0b4c01d807b0e1d00fe1f781b5000e06dc69e81b1143e005410c8a45124e089c037803f036e291c4748007122220240338d13006e160c2bf80b9092e0e340c0823b112e2c7c37c88b5021e0d844b3403f807e261a037c01300a61c746ec403f86a611b403688bf06c211a42008993019e24c200fc1b500fe24a403c88e9000e0b4c0048911003e1c5c57483a510a2214c191892707d201bc0ba8089036a001c03f892911d201e44888ae9074a21444298323124e01bc0ba800310121c5c0048a77050a291c01d8dd907a2215c5e9884509de13e404185f9016611341e0824f007e2b62044cbc906a602644a18827049e2b645bb8877113e))) (q (ReplayFast.packedGroup 6 0x6ac256800f003624bc00283eb092a24b40168aef191a008c387865308de007c46282ac803f2d34523892d0f52023c0958019071a11d44e28027030e000c422804f003e2842014c25f111a009c46289c4804f1f9c0a0862b0a55008e0d58475002b24a40038ca90b0e073c0aa8013070d003e003892f000a0fac23a81ab095a143414185ab045e291c0078007002a06ac2568a470b5608842868005071a2bb4243848b07d62e94459846d02561c3c1c684750d862c9445180bd1a5e0d941f180bb06e63032007c9290be60d74237872711662fbc53a83ff02ca0fbc0078034803f2df4052889516d5006e00284ad0349003e13c839901850016184830b174a00146548022800b008c00389290052001408f8bb6800b001c17f892d00460c2c0078a19125200a401c84ad166208a400288b3005e08bc286892f061a06ac018881f103a268440d8817047a036c064801f090a071c62d894f0fd61fa42fc8a470036017c49a401f8046047c00381ab095a0c2c011800f143224bc28f82ff125a24a40148039166222cc286830d129e009c307811d07a608a44e3822f125e24b409a85090a0226cc00f4027895a0bfc4968929000e008c185800f143200a401c8b31045222cc0d5811d07a6271c117850d061a183c09a85090a02007c013870b0d4e015436a4039849e1bbc23a843702462152018c4ad166208a401188b3125208bc286870f0c1e080c3a1868b0616003c50c850d05fe24b4186892f19c2047c2fc8135182a13143a687490c6a332a017c029125200141858023001e28642568007166208a411782ff125a0c340d58377148e22cc38789a1005e107423a8437024621141dd8bb7169100be49787750e9e1d2c3a987b10fd621f2014c1ab00460c2c0078a19095a2cc4114822f0a1a34142fc860f00121312013c0050616008c0078a19000e12b44e38b31045e24bc17f892d061a0c240d581231a0a2b9c2fc86770d1e05040c180270dea14e440f8346800b12b40d5850d166208a401182810616003c50c822f05fe24b4186800505120b1c1618273148e00a4459800708a61b0c1f0842b086e179c4224029925222cc4978475024634144ce851f0bf204d41e684c5016a1d843a980bd185a2c4c5398a5d18290016286860f05fe24b400284ad061a1434011830b001e28641408337005209f44948b31045208bc497802f0a021dec55b8875023229cc2fc81ff098900be1858023001e286425682ff125a0014186850d05020cdc014827d116624b449486ef001e28640d5811d07a62cc411489c7045e24bc01789b3003f24bc1c481090a9e232c00f402f8a1204d4670401f925a24bc295854f025a147c24287b70a62007a014c00703560f4c5988229138e08bc497886b148e22cc53a89b30d4e1aac0148ce10bf201dc09a86770a120e2409881ef008a1a4c0ea402987a6153c1c48509026a3382002c2810616008c0078a19095a001c5988229138e08bc286892f06120bfc0d58475024634140e985f9000a0a042568007166208bc286892f03560fb402a84d5148e22cc6354005933a0f344be83bb077e10ac002800700a9001614a86d5148e22cc53a82970d4e095433b8253000a0502013c00f000e06ac23a81230072074c0478bcf14a205040b14023807e156c2568007166208a4117892f06160c3417f81ab005e2b5458a833b004e00a449488b3148e097c0118a211475008e494838d125e24b4295803104de0f242b380050dd2008c242851f025a154c0788557024a06140558c8c806324bc4968cf10a9204b45f1899c805f12b40038b31045206ac523855b005e00fc117892f05fe24b41868051157a00c428780d501ca22cc1668a750a56010449680070356213c0d7838d007a023c29d80ca808324a403981a918420d7c020403f895a2cc42ad803f12521c3a01fc28106ba245c0728721068d00f649687c3108636441d88060807702c407a813b127100e65688b53070d00d60e78033974a161a012c037031a0562010c41715f1007658e8138803323f449740178c26037200ac475093d002e49683590285002601b819b1475001e2568025002e24bc00a8021146a0c241858ba505fe24b418680070032249c1f489430ab635cc21a822d08da04840058353006a0024242815f029d002600583630042005c49780150c7a00fc0038019124e0fa42ad80630bf219dc33e83d3004a0bfc49680090c1e00744e687150c82153c0a986ab0d3212745eb88ff0c59007600b892f002a008451a8025061a002c01a8019124e0c241858ba5000e0fa44a184351ae608b41b08363003a286417f803c8017005c184830b174a002400c89270042007400383e90ab6018c2fc80150c1e00fc01c8207155224bc31e867702420bfc01283d3125a1c3c021800b196e19a400480150c1e00fc00b82ff125a00940038019124e0fa42ad80630bf200e400e870f00760c241858ba5004211b44978a35061a28646b9822d10121b4407d803c801733e43518009002a183c01f801705fe24b401280070032249c1f4855b00c617e401c801d0e1e00ec676892f131a323c63d8c2906120c2c5d28b2d155e038c4c487b50042263c5bc800b132a2afc5548b1d1966346c5cb88b71b9a0abc4fd8dd508da28646b9822d153200cc5378aab17ce28cc07080d309be07c4489844f15d2) (q (ReplayFast.packedGroup 5 0x4e49388390025005e40f880d06f6261c009ca47124e22cc28588a7012628ba008c011061212b40d5830b1bb1004654c800b18f62e8c006800716ca0014556840508f60a0c4c48b8708e212fc0d584ad148e16ac1178003124e00444948c29116e004c676847507d61ea41c68aed162235c40e7812b03ba2de458e8017010a29bc00d8cb7003a2e8c0ae8937171e229c3b9866d00f500760058c7b003212b400186a3125e323c4c68dcd15560abc5f382e3192e2ccc16b80e101be342467c8090803703d4058846d027608bc38b817915aa016c09e803a802f2cb458e8cb313122d9403a81f50039004e00883eb125212b400c81ab148e211c4404011801a0d742868019035612b423a8dcf0102006c1a28dd902aa0e64009801117962df438b8016803706ac2568283148e16ac117850d00060014493828104e600ac68c8bcb11662f8c3d4809680170034003850d169e0d64046801b095a06ac0018005124e002c31b8bb8803705c4062400b801a0d6417f81ab095a0a0c52385ab045e00144938c191ad60d24140823d0dba22cc2858ba9145d000e0068007035624b417f847906b20234050800b06422f0406b83a70036000c497401b806e0332001c00d000e24b417f800b169e0eb40068007125a02840d5847905fe0d6404683211782002c06b83a7021604340018c59022600142568b93003624b40068007035612b452582ff000a249c1ac80a108f202341908bc10016035c1d38045088e1ecc494401b9ad60d2408b837f0702082c19983310fe21a3c24782088033003400381ab0032006c49682ff08f20d6462c808d0142162c00580711411006e006801f06120c2c0b3850d000a249c1c980210a16006c0d588b30c1e18942fc8d0502b5007e1c98475000a249c010850b003e006c0d584ad1ad22bb43d48be30f1e24bc04a855114ca2ae42fa80d906da07ac16a862e804323ec0028927073a24bc41c85510506007c00d81ab095a11d4263851f1526272c35286510c9e30441fd401f925e001400f8283124e012420a8838803f06ac2568a4702ae007c31d8da8803f00144938cad0037001449384ad001d006600680070356055c01080bf15dd003e11786cb0b5500160068007035600140438aee800b003c6aa81ab08ea00544978005095a06ac00783931ad2006400381ab00aa04ac6184019800a12b40d5800f072635a4329801b000a12b400381ab001e0e4c6b48019169a125420b8c8d15de24b46c88bb30f522dac62d8b0915ee1bec013881f103a061c0cc400f8036001400381ab095a0fac4978019001e194c011870f092a3234577892d011e1ea45a68029000e) (ReplayFast.packedGroup 4 0x1a001c0d58475039e24bc0058005000622cc0048ba50002219a004c00d035612b40018a47000a249c0078cad08ea00540958009000a249c2858019001a001c0d584ad148e24bc41c800b0f021aac5db85de80070014493892f1072003400381ab08ea00543878aef011e04ac0058003095a022c50b814b004a304c2a8838d176e131c28f85b90a961bdc24c82570cae2a4c1198a9b154205ea005c00d08ea06ac00a8017001a001c00984750022002c0d584ad0506291c2d5850d000a2c440aa81cf025632343ae8ad51a322dfc00d8344802f00440d584ad0506291c2d5822f000a0074006801706120c2c0194017801a001449382830a1622cc00881ab095a291c2d5822f114e005c30e8ba9145d0076494870f125e22cc49388390ad60f62009c013125d005e11e883512b1004e0068007035612b43ae8005050600442d5822f124e004c00b885f0ae2261c0608aee802f12b4002800d0356000c14185ab045e00443ae80170016291c493801d0f22007c1d288470a26116c2b18b8d17c616ec2a885f50dfa19c42cb85c305aa01745c887f2803f007400180050022249c07981ab0eba0faa00ec00d000e12b42d581ab0eba0014141822f0022004c4c380c115dd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000080000080900000000000000800a0084000001820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000080000080900000000000000800a0084000001820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000080000080900000000000000800a0084000001820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 60, 86, 91, 101, 103, 115, 172, 175, 183, 207, 230, 235] 0x840000080000080900000000000000800a0084000001820200004000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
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
