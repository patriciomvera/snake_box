import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14224447889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xbd5732e4)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2f45682d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdb5af24a)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1141d3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xba1540e815)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x121812)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xe65c5250)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b43284d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239454869)) (.fork (leaf 0x16a2644a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc4d82302)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2844f897) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xe05b9370)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439863) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x123896)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744888d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb4561234)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c22844f891) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xecdd2254)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b43582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x5a034)) (.fork (leaf 0x10f1a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a22c448889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xc157b2f4)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646a899)) (.fork (leaf 0xee19c2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5582f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xdd5b3364)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c437869) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722644b889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x122894)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca31452865)) (.fork (leaf 0x19623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3cc6b8d3)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1298a2)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc8589310)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf37c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21d439865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10c147) (leaf 0xba15426845)) (.fork (leaf 0x15a2ac4682d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852))) (.fork (.fork (leaf 0xce19431843) (leaf 0x124898)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb8569236)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15629451883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16224446889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbf57723a)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x105163) (leaf 0xdc5b1360)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ba35469855)) (.fork (leaf 0x10716f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22c454889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xce595242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3b472865)) (.fork (leaf 0x1922a444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1de39c678c7)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xe75c738c)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e234467891)) (.fork (leaf 0xfa1b43282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc6d8623e)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021f43a83d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2844f81f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe25bd24e)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x114a27)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd5da4246)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee39c638a7)) (.fork (leaf 0x11218d) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb6565234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e891) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x73066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a472869)) (.fork (leaf 0x1a625c49883) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc357f23c)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646a899)) (.fork (leaf 0x106a0b) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1de33c5788f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c434851) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22644a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd1d9c336)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15626c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb255d2b8)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xeadce252)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13a2340e80d)) (.fork (leaf 0x15229c52889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023846e8d1)) (.fork (leaf 0x14624c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe45c1380)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ae31c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xba56d236)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf25dd256)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21c434865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a224447889) (leaf 0x126645488))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x11d80a)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd219c32863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17a2844e88d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdbdb035e)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b2354698c5)) (.fork (leaf 0x10116f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcd593242)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15226444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xe6dc6250)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c234467891)) (.fork (leaf 0xe21b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16a2744a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11f88e)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x102a03) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe0dba372)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61dc39863) (leaf 0x10760740c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd4da2246)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d239c638a7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb5563234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844e899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeddd4254)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x6a054)) (.fork (leaf 0x1161a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d239c64869)) (.fork (leaf 0x13625449883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11e88c)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xdedb624c)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c437831) (leaf 0x131832))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19416825)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644a889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd159b244)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb155b2b4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe9dcc252)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x19222424809)) (.fork (leaf 0x1101a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x120890)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x116a2b)) (.fork (leaf 0x14622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x148689510))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xe3dc037e)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ee35c63897)) (.fork (leaf 0xfa1d439865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2f4588ad) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744d895) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd85a9248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb956b236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x110a1f)) (.fork (leaf 0x1662ac51883) (leaf 0x148860))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf15db256)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x1ca2d452825) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e23a473869)) (.fork (leaf 0x16228448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc05792f0)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2744a81d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xdcdb2362)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10a16f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1181ed)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcf597242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da39462865)) (.fork (leaf 0x13623445883) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1de3ac678cb)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xe7dc838e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a233c48851)) (.fork (leaf 0x1da1b43284d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc53827) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc758730c)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3785f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e26c4b88f) (leaf 0x144858))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe37a)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61cc29833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1121ab) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd65a5348)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11b806)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227448821) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12b826)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac3284d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a472869)) (.fork (leaf 0x1a626c49883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc3d802fe)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b22844c889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a2444688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb355f2bc)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1101f7)) (.fork (leaf 0x1c22844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12a824)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xcb58f240)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x202384688a1)) (.fork (leaf 0x18628c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622bc54831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1288a0)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d432855) (leaf 0x133836))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2944682d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12581a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e27c4780f) (leaf 0x125643274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbc5712e0)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12c8a8)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de3446788f)) (.fork (leaf 0xe21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x16224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x20238440861)) (.fork (leaf 0x1da2b44682d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ba2844e895) (leaf 0x142854))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdbdb024a)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x121892)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63cc5d8b3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1458da))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xe65c5388)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c64851)) (.fork (leaf 0xe21b43282d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2644a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11f80e)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2844f897) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe0dba24c)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439833) (leaf 0x107607262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2744d893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd45a1246)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3a473867)) (.fork (leaf 0x15a2744680d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb4d62234)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844e899) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xed5d3254)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61bc35863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x5b036)) (.fork (leaf 0x1111a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23a473869)) (.fork (leaf 0x340580a012223846010) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11e80c)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2c45782f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12681c)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235462855)) (.fork (leaf 0x1021c437851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b22644b889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd0d9a244)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb0d5a2b2)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xe95cb252)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15222414809)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x120810)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12622c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622bc56891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xe3dc024e)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d439855) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xea1942a845)) (.fork (leaf 0x1da2c4568a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023c4688b1)) (.fork (leaf 0x17627c4d81b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8d6a236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x10ea1b)) (.fork (leaf 0x15629c51883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf0dda256)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d21a432829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x87)) (.fork (leaf 0x16a2b452825) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a224446889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc69873)) (.fork (leaf 0x13a2544681d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xdcdb224a)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa34c62855)) (.fork (leaf 0x108a0f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1161ed)) (.fork (leaf 0x110197) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xced96242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da394628a5)) (.fork (leaf 0x11e23445883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xe7dc8250)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e234467851)) (.fork (leaf 0xda1942682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16a2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc758723e)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da394568a5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe2dbe24e)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1722dc1c837)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762744d893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4346)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee39c63867)) (.fork (leaf 0x11518d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6d66234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1c22844e891) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b435865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16626c49883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc357f2fc)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e43a869) (leaf 0x110619430))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e29c4782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xdfdb824c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c428831) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1722844c889) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd259d338)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1822844f899) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeb5cf252)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xda1341680d)) (.fork (leaf 0x1622a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae27c4c897) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x2023846c8d1)) (.fork (leaf 0x18624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3945a875)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x128820)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d439855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2b45288d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd9dac248)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbbd702de)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12c828)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x14224446889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11d88a)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xdc5b124a)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b235469855)) (.fork (leaf 0x10616f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3945686d)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcdd94242)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3a472865)) (.fork (leaf 0x19226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c678c7)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe75c7250)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b43284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc658523e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43a86d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12781e)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61dc39833) (leaf 0x132834))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd55a3246)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239c63867)) (.fork (leaf 0x10f18d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb5d64234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744c821) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d5254)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x72064)) (.fork (leaf 0x1171a5) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x1a625449883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc2d7e23c)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2bc5582f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xdf5b724c)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c436831) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b45582b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644a889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd1d9c244)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb1d5c2b6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xea5cd252)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10813f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1111a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc9d8c240)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x2023846f8d9)) (.fork (leaf 0x18622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622bc56831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d439855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee19c2b847)) (.fork (leaf 0x1da2c45688d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2744d895) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb9d6c236)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023f4768dd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xf1ddc256)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61b43584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5702e)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a228448889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xea19431825) (leaf 0xdd5b324a)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021c43786d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x122814)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da39452865)) (.fork (leaf 0x15623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x129822)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc7d8830e)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3783f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1be27c4d897) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe35bf24e)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10960b414))) (.fork (.fork (leaf 0x109147) (leaf 0x20230440841)) (.fork (leaf 0x15a2ac5282d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023c4768b1)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x124818)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce31c53867)) (.fork (leaf 0x15e27c4888f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb7d68236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12b8a6)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239464869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc4581300)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021e43a839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4d897) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xe05b924c)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x123816)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11a804)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x112a23)) (.fork (leaf 0x1822844f891) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12a8a4)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x10d1d3)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x130830))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13224444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e27c4781f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe5dc4250)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2b45282d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63dc798d3)) (.fork (leaf 0x17a2744d81d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12589a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x12223c46889) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbcd722e2)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf3de0258)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x264a1d5ca0f0c4e1a821d1c325064208fa0c1c183141d0e7e40a8ac910310e764d589af05d90e6e3fa895510210b5e1b7846e85ab0b5416b823a873301b43824397941e1aac55886a4872b284c2468083039d0e4e3df890311a90e3e50a8859033e21721c6cead1d790ace1598cf487030acc679437f856633c21b6c2b319dd0dae1598cec84d709ac603436784d630121adc26b18050d3e1358c00869709ac5ff427984f22fe21a3c27917ed0cfe13c8bf4867709e45f9433984f22fc213ec27d17b50cd613e8bd8862309f45eb430d84fa2f52185c27d17a50c260058bca860f0a745bc4303853a2dda17fc29d16e90bf614e8b7285f7033c5ab428185022d1a17cc28116890a161428b38853f0a1459b427796520a7c13b8b1a85df0a7c58b42eb940e183a174ca0709c909b6504826c808b2824022425984b21f0450b42e7935614c438742e3939a0b763ec88f085b30b3c11d42c78c421aa2161c6af0c061a2a160c5df0bc22892025c04b04750aee68587db1a190ace674800119d50abe5ee860b17bd05fe0bf8a0e852f2d3c5a8827f8a662842043c087142509f65e7824717a109e65f68bef021b18bc507810d142509d65ee8a5717bd09ce6048c0b026f04dc0a08a0d0cae283a135cbfb04962ff2068cbbd177629445c940bf817e2e9a005c00b176e2e9c132800b04f60a745db80d116d22de45c5800b053a033c5db80d117722e7c5d08b93170e2ddc1578b6684cb2df45278b7e81a32e9c5af8a4716c1002e15980d1053a2dec13d8b6d052e2d741408b4d04e609ac13a827904fa09940058ebb1d722b72005c00b15d509961328af884fb09f4581427984f22c4213ac275164109ae1358b3084e709fc59f40d1853a09ec0678281050a2e3c5c88b7f16f22da45b58b6116b22d1c59c82bb04ee09cc58c8b1b162a2c240688b0685772ca42d68b2485670a7413d80cf17462e945c982a117162de45b582af96ae2d3c5218b5085432e4c5be8a4d16fd0a7e14f8b0504862c1a14fc27316110a765b7824916e109ee067829716b5033e14e829f04f609dc1398b2b165a2c9458c8b1b162a2c240678b06853f0a1459d429d85022d2214bc297050a09fc59e429785022d2a142cb3300062cd2140cb41048a2d0a13fc26b04f62cba135c27504d62c7a13ac27904ea2c3a13cc27d04f22c0213ec27d04fe3ae475b8ada84ff002c574427d84ca2bda13dc26b04ee2c72135c27504d62c3213ac27904ea2bfa13cc27904f63adc75a8ad884f7002c573427984ca2bd213bc26b04e62c2a135c27504d62bf213ac27504ee3ad47598ad684ef002c572427584ca2bca139c26b15f609cc13a8eb11d5e2b4a13ac00b15c109ce1328aee84d709ac1398eb31d622b52139c00b15c509ae578826594122bb2005ca0515bd00260048a910015098e0048a8f0015097e0048a8d001509760048a8b0015096e0048a830015001e0048a6f001500160028a35000d092e0028a33000d09260028a31000d000e0028a2f000d00060008a2d0005091e0008a2b000509160008a290005090e0008a27000509065058a07144108fe5048a05143d08f65038a0b143908ee5028a09143508de0058a03001108d60058a01001108c600589ff0011088e4fd800a843b27dc00541fd93ca002a0fbc973001507c64b7800a83df25b400541eb92d6002a0f2c8bb0015076e45c800a83a322dc00541cd8fda001a0e4c7eb000d068e3f48006833f1f9c003419d8fca001a0cdc7e3000d065e3f08006832b1f7c00341858fba001a0bdc7b3000505e63d8800282ef1ebc00141758f5a000a0b9c7a9001505c6325800682df1924003416d8c8e001a0b4c645000d059e321800682cb190400341638c7e001a0a9c63d000d052e31d8006828f18e400341438bea000a09dc5f1000504962f780028247157c00341218aba001a08fc55b000d04762ac80068237155c00341198aaa001a08bc553000d04562a880068227153c00341118a9a001a087c51d0005040e28d800281f3146400140e98a2e000a073c511000d0396287800681c7142c00340e18a12001a06fc507000d0376282800681b7136400140d989aa000a06bc4d300050356268800281a7133c00140d1899a000a067c4cb0005033600384c90009032e00384c70009032600384c50009031e00384c30009031600384c10009030e00384bf000902f600184bd000102de00184bb0001029e00184b90001026e00184b70001026600184b50001025e00184b3000102562578008812712b4004409189520022047c49f0011023622d800881171154004408988a60022040c451001101fe140800480f709fc002407584fa0012039c279000901a613b800480c709d400240618492000202fc24100110176092800480b7048c00240598242001202bc11f0009015608e800480a7046c002405182320012027c1170009013607480008097039c000404781c60002021c0dd0001010606b8000807f0264002403d8126001201cc091000900be0478004805b0234002402b81120012014c0570009009e0298004804b01440024023805a0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801300050036000800f0005) (q (ReplayFast.packedGroup 6 0x192141c00505050ec61d88a16874f0e9c50b43ad875a285a22ec25d08b906060c08a0e82c30584506415b82b628320abc157141905760ae8a0c82bf057c5064585848e17da0e9c1d3142507560ea8a1283af075c509458391ae285a2bfc8d9142d15e63428a0c8aef1a2c506455b8d0e2832258c8db142d0c4613189f885ff1c145084285848a147a132c0090961028618880a1178a2eec2ec8bbc8143156c17f8ba704ca0bfc5d3855b01420a145cc8b8105fa142414b82f9053e14741778b1314722c52132cb93172e099414240a196fa02845bf4159942214c44d5860b0e0902be0ac8a0c815b02bc056823a8aeb1de429885988ae3283c07f818b031115b661f86b718810bde15c83a305ed0de61bc823a858f283c35782c6872f283c1cb849b0d6609022afc8911132289228ec51d164d0bfe17f8bae87930f24740455d879239fa2adc2ff17610a5e14b8b528a1314245b1455983261b1c5074557929e24da2aac28d0522257c498423394260214119850c8aa71a8c507455192a224e40f788168a9f39744ac8e5e8553356c1548d5c8a9b36b44428dae8a971b140d882410a93001411f4547999e08ac66645459946321c63f45439126289229fca13092201f4286453d9286134229cca15074614d650a82b906920bd20c3c187141d14ce4d289a11449136e15c8344861329e41a2430392be116449842fb89221432150c6590cba08f2115c22b14250a7610a820484fb071c0e2823a84f7199c334823c84f3090c26d42758cc6197c11e426b94221c345568708819f28444d486010e0902fe191831f1445002e13a853304d609e41408beb04fa0c0c17d800b019e09ec14e8bcb17762f345be82a1017e2dfc5de857516a102fe5ab8b6b017e2dfc5de859f16c102fe5bc8b6716ee2e345cf80bf17650bee17d8b87061203445cd4303861203441818b9f176a002c5e6453384e6305213acc29184e14cc60b8275183114ce1408be7068e0d9c19ac27318250a0619a853305fe2ed41408303174114ce5e482ff175e2e9c5e38bbd14a62eea17fc281173a2e6c150828584ee2e0a140c27705f62e2213bc2ff0a6614d414082850a3a09da29ac29716a914ce2848b648a3b2c8c27e8b248a37336c0038cdc8a3334640028d1a8a2f0a4469345159bce22cc6f445118a2a144450b8e53128e395228aca0d1ca610c472a45119ca610b472a43c9879239f42348e7a87930f2450b450f9d3a098c74f43079d4a0024753430385f62e34183850904f62da217dc3030a1e0a5c17d450f8a122d9a286c1cf1425142e50889a90c121c12284cb5f010e2d82283cbbb177a17b42f382408a0b35546b48d6b1ab635746a78a7d1a8d140e1208501849208fa27fc6210d4d13a6408881b09e2136412088211449139640d8815033613c412044d9903e132a26bc9eb128a24ca26ac951127e24d2269ca110c1228444d487870e15134649b8acd1265133e3858a10899b182438544cb904a0902264c9431269131e50b81cd033a2352262c56509be136a261c8370a4e147a260c5a10b3112fe0868087039d12f623384bb8ac6159411e44b9942a14b42b2885b02ea08f225bca0f12be0eac25b87d5096912de22c8810896b0eac11e44b38a5a091441b853705e112be50889ab0e0d12b65088153028e1c1a0b2ca1101ce09040b2816d0e0d12a650786a50936039c12044a7942a127c567885e8947285c46b8ac511b1128608b81210b89127e42b8a14893b1c0c50841b38366288a24dca0f087a052c3524495856e0ab411f41dd9426075c0e7807d047e07840ee8a228927324c64a875d1421121e6d68daf07f2226c50a421d8f1208741db448393222b3c4cb42d985960b620ecc1d9142511ee4998ab9127111ce4e6899080d30c4c034831888db283c0a381650d4511a64dd8a1088cf171c08984658ba60902230c9a71331116e08481ce88b31fc43f9823c88af283c40888e90d450fb61f683ef047d115650a885d158a217a089c5c70226170a229c85914290dd623c837508dd11464698a16889f17a42f58a248897241448088ff120609042f185e51449112671c89071c75110644b889d048110f63508a0e887719d433b8592886f324c0f48c94886b1b2c3678a2488530f9447d44259d06125c74243c99cf639f41e489ad142910863548a950d4d106e3e788f71212243c512441387762642208cc4518b510362ea85d707c9101e54b85cc880b218450a4183941e062452d8182880323d456488f887ff399c12e8e6887fb29a410243fb844a0f021fccdad064e36ba1fbce391c76245448b824087eb195449a43f39afe36521f8cdf504b637da1f4ce8707d10fae3ea88f6878b0f1474843e9878a3a3a0cfc19f14290f9e48088ff14490ece327862707650f964e389bf14490f8e3cb87a30782284a1f0c5c9152a172a1efc9ef138e1e644fe43dd91ee23c448889c714490f6e45984fb07850bc62b1851e833f0bc453982f2823b04740cf43d38d621aa21e7c6b10d6a28921e5ce3907e238ea1e4ce7b090239f21e2ce8b04be3a321ddc83b07750f0e2e18aa50b890f060de8202877720e411e41898312283a1dcc11f02ce09021dbc595154a164a0cfc19f0481077e64981df19290ed6116820c80e301c429a8a14873301ac1cc89ab14290ece12386e50bfa17da1d7c6e51356) (ReplayFast.packedGroup 6 0x13aa328c6510ee51bae506815b14aa0582374ca1504a60c8417a44c18a4e13041ef46dd810e02142e146db8f761f242db46d9902220540ca84a882430484091800686e30dcc1b8823a8daf19844af89308dab01f40e946d384960e8a367c115023e172235bc52d0ba2166235ac6070481068e2bf81a308a11aae3bb865b0ee51aa650a852f0bba048c2c9448181561202353c48d092e2642352c903120a0902291c5370a451a8e4d4899280af285450b825507520ec402b85388d43284c0eb8a4903b10de632d894312750dde1bb83788d3f03d40af469d837a284a346c1c3038208ea345c18b031e0e8a344c1050b190e0e1c2838304751a1e0ab8a5f015d1a160c5818f047d19be1be866d88f211ba240c225042a04ac107446988d2120450b466b941a00d40c7815c8a7b196c29e456f934e264a14ac56f05090a4e1498295047518d63e985b68c5336ec6de83f91b4218766c18d8c8c37385c71746179c2e38aa1b6ce091bba0db2309cdb31b8d183e6c48da28c1b36246ce45ff9ac235da2fdcd371a95146e69b8d508a2f146c28b45f7993232b21a5c34b190517d66368c828be731b464443398672316a051c0a3186d152e60e8c368a8f028c6184519983a30c2288c36b0c3a36d21b5c33b0c36367a19dc33b0c26362a19dc2f90c1e35e217cc2bb0a8e358a15dc2bb0a32353215dc2bb05f20cec1b58cfe85770aec69c42f98a1e0be43068cc48a1f140c2ff8cae8a0712e42fd8c9a89730d2c2fb8c8486970d2c2fa8c6e86970ce42f98c5c82f7032c06484a108ce158c25e817b09710ce6139834b188d09ce05183391865028e1858273183d019612280a300d606ec03244eb856e208c41682ad0a05129635e81a90a950bc641d8525048a1b9c2a082f089331e9430b43ff916a13aa1b4c9f50da508e64fa8634809308e4024426f86d209ba1c4c499071106de25281b684ef09dc314429f84ee2eac14f851117850c2e13b830b0a1e2eb21e4c3ff0791147628e83c88c470ffc311465d8a3a188a32cce371c8d195e71a8e468c9f38dc722464d9c6a3912325ce111c4919267088e228c8f374c1c046459b563702321cda91b8119066d58dbe8c7f36a46df463d9afe365a31dcd591ad918e66ac8d6e8c6f0d6c6a142b399720aca319ccbb056518c66488ca68c5f318c63c462d98ca31ea005c00b18a518ae0058c508c532eac18542778c5209dc5c2462997022e62183ce95060d0d9e7498306868f3a5474c43359d263a62050c0a118750bbe0508c38801702840058c3c85030bbc61040a18c520cd41b3834701420a045f4462985de3092312c2ef18450c1e74b8306878b3a241e243c99cf20f22311ce770791157673a855c8c3f39cc2ae43ff9ca20ffa28ece4f07fd1456726851c8a13392c28443819bca0e021bfcde306fd0fc66f083f10a2a37ba1f8c3f11bf918766cd861b9b0e184e6ba860f9abe151e6a48519857634d21adcd0706b50d3e681834e867f340419f451799fa0cea15dc36b0a2e146467d82bb1a1d146628c8d1c8a2f145c69442b399960aca186ccc906190bf666382fc8a37330c17c436b8c1a0dac28d8cc10a8e334228dc51b19bd183665585ff992e17ee64085f798d617d662c85f398860d2e617833984e6306a185cbc1053d09ce288827306960ce45f08bbf061509ce1398c0c8a232ea4287cb8117290a5e58a8296871b2c4c14b4307871a0c1c2878ea2860f0c1c755438d871a14442878ea08a230c1c75443ff87fe39942888e5a87ff0ffc737451d8a3a398c2888e588a3b0ffc73645098a1239842888e568a130ffc7354381870214546f9438187e238021bfc37f0a2a37c21bfc3f11bfd0db61b685151bd90db61f88dfa86b70d6c1b682bb1a2d0db628c8d2486b7145c698434f869e0d6c15d8d1486b71464691434f8a2e34ba19fc33f069e0aec689434f8a32348219fc5171a590cee19d833f0576344219fc5191a3d0cee28b8d2a85670acc19d854719b10cee28d8ce6861b0e04186854719ad0c3628d8ce485fb0dfc17e854719a90bf628d8ce285f30db417c854719a50be628d8ce085df0bbc1ad80a117ca0cfa177c27318210a7e14f834f06760c345f1429f84e6303a14bc2fd0a120a5c17c829f05de14722f8c60d142117be30086e50b09150e6ec83531bad147e3f884bb08b2091429388370982147a262c2a108b208f427b84c4890f36b46d784870a85148e12285230a3d13fe50786af09fd17b61688365061117ae1a484da8bd322cc1a240eb848e0dcc07880ea8987091426145e7848a158c26145e584861312227c24501060192225c8ff1202113c225425b84b6224445f45e3848a01ac15f8064820f091c09c810701d50f7e12282f0801300241ef43d1927e253c49a42c3858628320e7ca1307a20f5c0e745978b2e2a742ce4127840a298c104410184960fbc080818b01ea049a2b0c52f04921d6444c85608bc31e840048965116227f22efc6a5141d17763848a108bb71c1c50845cf8e1a2842003c0070f5516fe3538a0e8b7b1aa450742ed85da28522dbc0010f6d16b612e89748b53235450b44ab84be27a2131c2630955169612485608b43216c50a459f821a282c319459390ba2852289c0030a25164612d88be87530ea450b458d848e03aa17ac2f514290bce1798a148b17092c3264589848a))) (q (ReplayFast.packedGroup 6 0xd3e395834e8c6f1cac31b42ef855e0bba41ec2af0501028e14b82af0145028615780a086770a5c39582af0676367215dc2af0e560a5c15d434b855e0a5c1a544b9855e0a5c25c436b852e1cac157836a85f30a5c157872b05f235da2a3c297055e151a287c2af052e143a419c297055e140c6564339855e0a5c19c4273855e0a5c139430b855e0a5c18540d1855e0a5c068462f801618ba316c00b0c5919762a7865c8793153c1e446238a9e188a28ac54f0a29192e702864a8c933814324437f8a860dfa1c0c5431baa0e02415ce051c1920967028e0e903304242c6426784760b6413383128fd71de43f5480f827204f411d480d942a09541a482b905d9202e08581d69013159433182789003199418147ff8dc6284c112820a8ffb15146338c708ff724f44a08a248ff3031c27784668fdf1d6c3ab82408fdb090435287cf11ed1fae3cb86610ee51fa641a883704791f9e4d389948fcb285415c83a3033d1f8e6ad84eb1ab91f8627d896310211f7e11581d48fbb27c409347d785160a3c11d44db869a136a3e8c13105391f264f886d68bb32ef42ec8bba8f8f2df42b48b7e853f28546c283f9053d1f1635284008f87021c509849703a91f06352857e8f77089410547b99c8211223dbc7bf04811ed6113809d04111ece14b82af04e6104419c856d18591ec650782250216061a106c6e3142606fc112820c8d9730fc3c086cb141911a62a78e3308d2196431185150f5b0f1430f83e90f5d18ae13d893080170abc31587b118560e343d6800a8f630bbc005438d8f02305a157cbdd071a2f745ef87b1055e28423d8c0f714190e3650b85f117bd0a5e3d8829709c60e323d8ca0d071a00ec14b47af9d360c1a3d6c28101411d0e04e822d0e851eae2b68c18821f043c07c85c28d3f062c34f46738ce623e23d4c27f0a620bca3d3c5d301c6166a3d2c5d50bae2892202ca9d08091e8e13f8531033d1e7e0e4819d0b411e7612084f108cd1e6e507895f09f609d436c479986c2257c39b47758baa1e0c2ce473592be13ec4084619826628322fcc23d04ea18642fc47298f161e14103812b1419059e17f81670bb91c5650887850e290d661ac88a314291c96041806480f3054c2a9406780f2019a339c19b11e113a6238846e89b3044439a43999af6086e6c98da50e4901de245846e80e301dc033403381560d441a2871f116600cc10d8215141a1ca450983650ce628440558225040604e409f8023026e25541e884d7126227b4145823b089e020c038806b0732285430189ab0bba1dd4459875d0eb61d4c2748a250f9e136439d82408eeb1dd43784673941e1c044af84fb0db2177c08887950b9e19cc14689348f2b045408f85c48f271abc12046b18d62177a399c0870a191ca620c8a128ceb38cc32c872108d3390472183cb1c4e38b220cc28f05161d1a036c7b90b6d00ce03680ab06a21c7c1a288b30e52049c1028a0f08321c044af8935085a13ec40a86d90bbe1ccc26486750ce6046c01989ab142100ce50a846904aa015c01981188e6702ac1a8834511661ca4104871f024e283c380820512be284c11384fb0db2044408984a100462834098828b0476113c0358a11142a26ac2c0859282330adc1514111823204442e247298156284c534820700460a2c3a341a1987e0684620452f8ada30b428c44d3884e11fc131429f9b1a36846db42779422176c55485dc81a309dc068829e80db02ac50b879300da086c10a8733142228344d4894309a6046c0d1857f02e209042ad8701026e283c1018225142501b63c98a1701560d4438f83451166049c1028a0f0832008c332895f126224d426489ed13d628341458037086204c411d83650e6e13ec39486d91426113c035806d142226a4508852f1196095c08d85db054605cc3ac80a88f270a3c145874714251cce10a873314211e3e69d8d4e8d9330fc3648c408f0f1e14173406f942a01bc192819e8f0330fc0c98c40866336b41988dae8eff283411f868500621baa3bac48d092e26522deca0f0c4223e40b785bc8ecf386c7164765866a0d9a3afcc3f0d8a31023a6c115048111066d684411b5d1d2e08b81110b251d2627d8a0e8e8f06e40dd823a8e8b205456388168e87085409582068e83054c0b888f68e7f30fc35e8c408e7b324c3ab8c948e7722cc278839e8e4b191431486471b9e19241bf87248e73021c1894737916613ec40a47358942164a399c60914191cc60b484ce845f08bc21c82648bf308f42fc85848a5f285429784a10b411cbe6d28dba80cf019c2c4472d818e030c06e84a88e5733dc12b8cf88e5324a449185de8ab7156c07085768e4f24fc4a28a248e4b193470787211c3e38c472047238fb2255440d47218cba14541e2861f066a0fa41b3471f94f60d1238ecc71190d1c6e279895f102d1c66279895f10291c5e29482848e2b180c17f47138a4a0a12388c0ab069a0d12386c20314c20822385c5d10a761722384c5dd05fe1c1e2e983b88e0714c43c285948e031954332829d1419084e109821f041119463be86508dfb284c248810b046509664de84691429046e17f811b099d02a641588271449029605280a90475095e12c82571429132e26587570eb61bf2265c7530eb61d743ab84cb14491bf641482408df7254449e89388de3074c52c81d48ddf06f424046ed8316) (q (ReplayFast.packedGroup 6 0x35a42828d5b1aba270469d88230c16280e17e8c9d196128066ad86751ab927fe4bc87130d4e1ce24fec0470a1927ee01d82a293f30c4c53f831493ef03dc05742a98a360aa21f7ca1701ea0fbc1d349f58d7a154a4f9ca150a6227a24f7c10901d50bf641282fc8a2f209428b430d904a0c32319c8250c650ace41282b28577209415d42f9904a0be24f4ca151356114a4f3c99d0f49279650a823f0746093c17949e38c0e11924f0c2870e69277e44381b914252776248807d062d276e3f786a093b3255449c49d593d627b43d2483f9c4e0d6c71885430cb2386c41f8e15089239022feca110a6217f24e8c225040511de23b82629147257c451402f863a00bc18949cf935620c44ca49cb8ace1de43b949c9817a029c50784fb12b1270e3f78a108d9b30fc3668c409383356c4168d5c9173327c63385f48aef156c45c8576937b209471385f3193a32c417e8d3b1a9e35946bd8d8d1b4236dc1f8835b1c6219642fa85f70a2e17ec2ff860d0c2638747168e430a2a0f241e2876507d215742848e3d1c7e112470a8616937738e471d891710d503de07b8a108a53284429486e705fd13ce27986b30bbd26de0f481d68b8715042e149b58456082a4d9c78b05fd26c6113850c935f05041fd49ad9356266c4bcc6e50dce08f24bac701141d10b62168431142e250c5064973810a0d941894825997e1e2c65e40a1904a02844b88c34814302846264971987e31046168a67185525be6b982d11ae121ae71c886b1c7525b650889a905fd094e50886e3135614c407b877905fd050e12983a68207040c0a1823c88bf096422f899692d713dc11e495392a620a4409418d83220634511496992722adc49845fd942226ac3c286e50bf91a0633f868105fd259e13e88d70b19259660c854b141a31246258781185614624aece2711d9256e0558215040d0ff6507822b09f6177a103c3fd040d25665078275087925462b387728a9b36dc6dc854d1b3218323c9c9570f26195435648b7807609e22f2c09b0bc921ce3f488b68a5b14b42e8859a8f6f285c4d386a50f8221cc30287b68bcb0a842f242a99aca0aa442d46ed936212aa318c631191631fa325cba70f8e0342072c0e501ba172a2f8c609141a17c430386ed02b9192650b83e7144a26c42d446478c8e192a1c0c3810c950cfe1c0864885fb0bf419f42ef85de3132412c0a1189d192e412864a86b72094710434f869e1cac1ad8d44928f0d3c6a0493b869e34fa1bfcdd106fd242605989088d870fe450a84410d861afc243478b8f162842483c0c5120d24ce05e845904ae16da3e0c7c1142d1fae2b387ea8d531aa4508469f8d3e28323fcc0c50ff11ca63bc87288c331de43c587850c32081a39bc3610e6d1cee1b0873a8e03198438042958dc214a414a43938726285a329c4f50ca519d64118495105a19d2435c40b10d524b60dd80b3059e113a202c19d142a0724202879e89a70d5426946cb8d9631022a5c6250a9524ae1f3844b0f061662492c9cd1331248e058834492431b8c4c945fd8bfa0bfa48fca110a621e14285491d9b9e0dfa48dc4fb0879246650789570935241e4838a16921f10bc1314909816a08ea483c6a50c0e16a247ac6010b0907665098225020a0762404c4f51011237650788dd0e690b8e4aa82e291bf149c1ef48dd8fa61e6a188c9b70621236e115870c91b306f403b48d786f60df411d48d58cda19bc1bd823a911f223c50b45898166162225ec23d0456089c1128a0f09ea09d424d84bc91a7089450748c18c8e192245fc2b1056a288a45ec273067210443c08c2a905736dc1f8c82b1b960fc221acc3f086a3102378c6f1142522ee2cc8a930b351e4e3598792917305bc12047b98456171a3d7ca171c26386c71986590cba0f143d783e90c3e1ee428a42b59ab60ad46ae48b78f7a16da158cd5d0562356a45acd5b14fa3572309c61306d9205627d8814915f199c49848ab8fb20e6a0b0ca0d02c228ec0af425984b2284216ec95505b9229e0988133047522964ab88a384ea24c2447c6091286114203ac075047d22366438c9c852702cc14941df886e077c511488b857a12341ba48898d4a23e2329c6530bc9221e509849108b5182e64987ef192906be506821502b506ae0d581af144503de07b860b141921ae204823f122a21aa442c8251c3d220618c8a75062d21fe129823e90fb0414286487991f62ac447a4873942e269c43948778ef2284243ac6e31356266a439c5a9155612c2438c003065a08fa437c9ab05fd21ae001824090cf054c2df48659352266a430c7770235217e4b182e281e7284407980f105fe26a450b477b941a03dc0ae47778eee1dec0ad40f781ee17c450b485d80d208fa42dcd471ace34cc2fd41bf837e284a358ca0f0f221ac20d8cc3f188206a40d8823e90b3021418944658ba2119242bc9a9073a095450b4053815e014c0ad484d89f6171a420c0fd0b19178e04185e28e4315a42cc4675849609022a7ca15080a16822a1c5430a9e19d22a1ca170a9e38cc32c87b90e410e662a785431c0a35ac6be8d6507310a061578c2d141e283460c8781050230d4624421b8a9e150c702821a907f153c390451d8a9e1472323c5430c8d0db6702854306d914262a7850887e3150c1f84625855e189228bc72b0a2d0cfe395833e8a070abc14b85031965) (ReplayFast.packedGroup 6 0x287a0abc1a902ad2c560178075805201d2589cc4914e12c462168936961f02cc3eb4b0d826227ba50fc2d9143d2c2e438882a961312946204a1d92120812169c2d314392c1e5618b059aca29d2581c9ab0dce264a580c037035d0b0616086a495fb327457e4aff8a3210421c3c061070d06ae6d68daf151a0cbc19581aa95fb353c65882fd1a7524e649a8abb127108ce082823295f72ae471d40ad86ca02b41844ae79a8e34cc6cc85f70a2e216c53a8d8d0c52368448e88851c62390428a83c9078a1d941f4855d0a1238f47168e1b07e236dc573854c95f328346ad87e305320a6c0c5815c95ef1044639406980d20c4c136c7db04d92aae3338aab04f5114e46688c908a52bd620885f495e70d94058830895e324743f18aef884a17fc576c54d07e12bae2848ae98aba0fa251eca3d0bfd2b9e60c8a0d1b5a36bc198832d113a06c41a585f70a2e2b962fd8a010bfd2b8e70a8ac295c334f46a74adf80760ba225aca0f04ea12d20daca0f1c7238ec02d8915081206d2566ca0f1c7238ec02d807b122a06d60da8acd047d2b763f88a0f08b2189c4ac4a5594aa074a56dcda115b3359453a8d8c95af0f944cd4ad58ba21d2c2e64ad3987e31040d88acd84921af2561cd991b262b0a565cda110552b1e65882fc958b10446398c8686972e4c5d385d906952b0e6d286450c522304560c91d0c9a221471886239c8214543114abd881a1e944cf89988a1f143c28b4ab98812102c11f4ab78fb60c4a38cc82d0e311cae4f8837889e713cc507454d9b1e36842a6872b1b6d20962ee85db0f16209255ac1c114892376559860c8b87283c46e84fb115a170a43ac9f1139a21d2559c5fb0bfd2ac641187fc924326ac4904a6d88b229b2557cc930aea3252354ca110f0a1c543548240955711645424aa98fe225e2552c7cf10252a8e4df8998936326c45094a699ab602a46ae47cb89c2174c2cb406d8f9601b21cbc2c7141e0904277839687630ec41d6825914d1127e0ce849e954312743ae8a9f8ea6289254ec4650b2d037e06f8598953723a42df4a998e6a06542334a93942214c4067472d941e1cb438c44f989f209e231ac7bd0c692a463c580f28e7315d411f4079942226e4298860702ce12bc3c58779136a01e21c9ca0f09f6285c50889b90a62163407b80f3095e0e4c3c58779041608ac03c846708ca22cc45687390b992a3e45888a907cd2a36198823f065b36b41968dae95172a1411e4a89818e1e72438cdad1b5e0cc443884408f83285c06280c90c0e1f0251fca170f7e28fa542c7bd15071f542db4461892e123423048678f7a114a362c0f7142e269c3df84c714c6066e0cd87fc8d7b1af4362824082db05b44334a7f8faa205a46ec45911b929f66498c9c94f711942cc4a7784920902236c46d093a01e60b6807891bb283c27d88ad022623724dec7890f0628924b7c3b7141e1e2c3ff44e9890a13a245ec211043e082a41fc90d12262892412c0f702bd1ff640b8a9710350886108822104151f1e4118240852f184c14b872b87f2360a30fc4f9116d144630f83e888e311c423a8a22884b109441f436d884a25bc4de42af8ffa1f1c45e429792de1f1c3fe882506da1cac14b82af0a22371a3d7c4250f5d150e212854288d31094234439992de10941cc47b38ffa1f1c3d9421b884a086a2ffc96f0bfd140e3e387fd0a0518f64b7863c87e725bc1f940a38f8e028a19dc96f0f8e1ff4412833a86971f1c3fe834a89731f1c3fe84b886d725bc3fe87c7104a0daa2a3c7c70a8d143e3e387fd0a1d20ce3e387fd10650ce63e387fd067109ce3e3827281a31f1c06844118ffa1042317c7fd0c5d002e3fe800b18c631ea1e2c42507890fa621283e894eb25bc6bd4a738ffa3182538c7fd18bd29be4b78d7c880f101c2e448f382ba1dec07a849d09d6054c0b888f294db22b427b881094d71f6447d4a6981ee0bfa3d6c8ad0e6905a631082f911ee05a424e42a5854a20b438d42f982a605c447b42bb8ffa25bc3e382bb0bfe292c17c4623884a188c3d64a678e8e1202531c0f70b510ca6194823e94bb13ec52cc1130db1295e50784fb12be177a52ac10d0879294e4d4892094a32834078842b015d293e509810b0d4103f607e80ed0b19293621582a2949722d46a34425884a284a316c7fd18c218b22a2cc8d0a8929264f889968e6305c4398457583ce284a1dcc6ff0aea165406f83b8825f19940978a0e948f0bfc1dc85dc948b03c434447fd98aa06fc62b448f98fe322c3fe4265891e0992520c7cf147110c62188a40945b13ec5164a43910a38c2520c42b147f285c48184b0947b17ec271c5f70a2d0afe271803b1419019604182bf00c9017610b84d280a3014402e86a0947718343094a3989f2205a18dc31b14920c7243cc195039a21e236ac48d0da928d664981e319290836055812b042a0832519c1e718ce3254638888c946306fc5618a2f844e02c43864a2d91660d844b187cf10f207344094a2b81ea0572514c7c7174e1764139430b8f8e0c2a513cc73190e22e24d8c0851361288649d8d52813f027c1a24a1f84762876041831294371b7c370823c861717641854a1992ae24d2083c383020d16163338584941723dc56588f89413166c2cc88bb00761e2c05748598922216243fc87f074608fc1f68282940f356c24a8d5c940b)))) (q (q (ReplayFast.packedGroup 6 0xe1a020ca1118ce26ac50b80db1a6632a460c883d014229cc63a8a0d142606f4517864b12ca29c42478cb5061a24ec63f8c71190e2e9c4c68983059a12346e189eb13da18b431882b30c6e25545c985d9055e17d445c8cb105fa34ec2828d5514de18e431e82871a8e353c1488a8500820a446a38a170892384c7138d991c9210b414c8a3f1ab6359453a8d931b4a191431488c1123a19344428e311c8214541e483c50eca0fa42ae85091c7a38b470d83f10a9a17fc2fd85170bee324c64a860b03c6132c0018a8d0ffa1cec6db87db063a36841d1861c8083013c49480410ad212ec38688f50c4e234a020ca0d142606f45178a111356285c29885910e92119453c828b05220b342468041113e1d4407682bf0eea16741f3878b11f6082c10287db045608941a08313141e021c27d85cc81db283450981bd059a28bc1458a79142226ac50b85310b221d2423287510546283450981bd145e28444d58a170a6216443a48465059a1234076889f142214c450b89ab142628341a08909041a163c13582ff01e623143bd80af080223ec0f6810d0fb6075c18e802f03c601d2106ca0d145e28444d58a170a6216443a484650eea16741f3878b080223ec10580af021a1f6c1128043072503b638683fb0bd21182020ca111356285c29885910e9208344fd8a2f08ca01040958131141e242427d83090e1a22cc3dc4041942214c423285990f1628745088531145e11942cc8a090f1601040768043041613ac11287fd0fb60e4a027c291141a284c50b8935025e013c2b484bb167a081a027ca0d025e284c0de8a2f142226ac3e08a3f08ca29e4166848d04b6261c44f8a0d025e28444d587c1147e119453c828b0a62285c50983411212013c15f87750b3a0f9c3c588fb04161f6c1128313141e021c2f38274809f091c44f8a1113561f0451f84650a62285c50682a313ee163c069826b05fe03cc11e877b015e130c0f680870a1a075418c804f0aea01d24fbc531142e1dd42ce83e70f1627dc25149878e1a17a44d7846084b711942988a17141a166c5048599007603dc3c587830546128c1058053151e0f9c11584eb04b61e721d5ce71130e02ac4ad812f025604c40998291050e106450782d90fae2c643868309048a1c94542822b116613ec3cd83ab02f61f824c3cd33183220f4050862d14e631d43188ca9056618dc63f8a13141a2e4c185896514e2123c6388cb5190e0c3449d82870832351c5178d53167225d65c98c19141a2e9c2ec82ae9207284c6998c19107a02845398c7518fe2e4c185896514e231c4643848f196a0c3449d8a0d174e176428382af196217d417e821b1a7635523a8c12b0262283c48484fb0e1a17a43dc474992061f3c47d4591818a032425687c488c308ac3a485c6841b284429889ab0b3614b42e9844b0f8a23ec25687cf08c9036e50b8a11135628344aa80db142628344aa81bd041a1bbc0558975166508365098a1712aa0a1c59f8291150a24c40ec85690ac626bc4518a0e81b7264c4cc8b03075e06fc4e3845913b22a1437d8931114625044bc812f141e034c06d87ff041a1e2c55e859683b328341488931025e27644a086fb150a0a2c5088531142606f44d581d90dce261c4bc88a301a6283c11287ff135e1e2c4848597020a174c2e886a511f61f3c5a2824083b328340978291150a29e45088531142606f416684611356266c2c8889f07ca1e0c3ba80cf04d60bfc0b3803b01a608f43a9875101ee0a8c12284c3015e1f5c04387c303b2074c0f68a0f021a17a438c87ec8b2306f420689c7137e29e41488531059a166c2cc803b0f161e0c151820507ca02a41a088a90b22224c5a187fc968b276c303849c96871f6c18d4b41881a0f9444f859a92df1b9c4bc88a301a625ba59fc42d0522276259ec78b15252cee0948ab4967318e459bc5f51172086a35ac6b50945086e6998cb1140a0bf45378d3b0c7a086a59ac29112610e6606680c701961fb210dcd991b86086c53a82a90a2e17dc6498c950e7a078c3f183991a9e0a1c6a34b2598fe327445c8b250c15141e63f8c19141a327445c873d0a0e0aba311ce3108d2196470d8e150892188a04fc365013d2cce148893096630d6c7184b2f9c7238ec48981eb14492bc61ff82e895df356c4138d5c855b353c6998e27055a38e471d840b122a245c20487e310e22b4c6b2863f082229d446085f51b2617dc6d285170c5217ec48e8aee855b086c1cc8a751ab635741548823055a145c5698af50bed12e66a78d33183220f4050862d14e631d431882b30c6e322c6508cb5061a24ec6a986390c7a389c50682af097217d453a85f71b26086c28b8da51c7238ec2fd86450c52102c48b88c115e112e66b28d5b183228341548d650a2e35742fb8823055a2b4c25c4a87875a2a1c1d34b2d8e7e1f8a595cc19141a0aa428b85f70bea176415747c79ab635744e087c6965309d4593c7d50fc12c963af8410855334cc154490b92161e9206fc0df0b292c2e3ed89f895ff389c561891d1c7238ec212840b122e2c2a45acc19141a283c616878115fd216e53a88b510b52c8e055829c865f353c5824329863600bc194432b9b5a36bc195832f14452c8615c80bf063905f6616817d1855066e0e6819a963f04c43eb4b1d996a0c3258dc9ef12112c661b280b105b20c2258bc1330262) (q (ReplayFast.packedGroup 6 0xa42ee82ff02ce1c1c2ce81b5092e179c3e1808703c6079c42e41b58102385459b8e391c76016c47081ca8293356c5268d65057e29d43ba8d93168236943228629123a0e0421283f10a9a17fc2fd85170bee324c64a873d0c16132c23284f10a2616742ac81d8812b081c38689d10f1608ac04a817d05fe059c21f8445036e052407b8a0f09f634cc60c883d014218b45398c750c620acc31b8639141a10ac71389551c92022414d815d005206d459b8e15150a233c50c82750966090435e82a511d2154a0a4cd5b149a35940a48a75187e364c4198da50a2e191431485fb123a17fc1c08aed0849078654984ba83b31e2c0b041cb89d61ff2040ca85119e08f4069893480d328345098a11135601042988287007627ac4f6802f12aa29e414881cb00d206fc5188981010204bc530812b026204cc50782d909f60a2c4848209061208ac4598102810334cc6548a1118fe319c5c9830b12ca29c46388c8712aa26ac2988a0d14260104143802f183220f40508a7318ea123c65a830d127600ec6a38a790522072c4f689eb00d228c45d3850719620bf469d8a290dca1b9c4c081bf0c5a18c415986371aa618e45028a6f0c7a39c46e18d991c9207641458a13141a22f44ba8955142226ac29881cb1a66306441e80a10c5a29cc6338c750c6232a4159863717260c2c4b28a71091e32d4186893b1a8e354c31c8c7f18e2321c2158e271c92022414d81e1142214c4506842b1356389c6338569121203c45288a090f16174c2e8846507ee020448141e1840e1c344e8878b0456283c22184fb088a11b40db84650b3212ec3ea8a850ffa23cc70a82b7036a2cda0ecca4d057e0edc3c586f70ffe325450782ad10122a2c70a41038b7a03b423340819c2a22243038153093901a650889ab0a62072c7388a0d14262654034828f051610640978a61025604c45178a0f05b2242427d8309041222cc11586d901da044a034ca0d1426284429880691c7238ec48b891511c2102c23287fd09d6293415f83b70b361e2c2b4820680d334cc60c883d014218b45398c6718ea18c465482b30c6e2e4c185896514e2123c65a830d1276351c6a986391c4e392420c81d908320a2c5088531141a040c542828b142214c414d80750102284429889ab141a078412384bb00d1078620c828b0fae242412285eb040e1c34459878b152612f2040c9f311a225b43c580808207293415f83b70f161e0c103820b0ad22424112859b168203c4507844b127a058427d855900f2040c2d641d9945e385448141cb8f9e1ff40e4819d10c5040e41084648103081c528890880eb1f3c5584069941a10ac0788a5114121e2c384403b8bb234cc6548c19107a02845398c6718ea2e4c185896514e2123c65a830d127631fc6388c87142200bc7388a0d1b8601043168631056618dc4d58a131b322554724899313322c0c1d781bf137e271c22c8a2f13b224c45d38975025e22e465882fd1a7614146aa8a6f0c7218f41438d471a9e00ec1a9889f114201a42b4856502061c344e887d500da2a140be8a0f0ffa385407d84b880d314c4506842b00ea11644988531053601a411b877501a608f43ea8a850ffa25244168af1129501d66ad8a4d1aca0afc53a877500e900ee6998ca917260c2c4b28a7118e2321c50681bf145e25d445c8cb105fa34ec6a38d4f183220f4050862d14e631d431882b30c6e355431c850514de18f42fa8931025e2e9c2988dc31c4e3664724896f0faa01b454287fd1c2a086c71c8e3b122e102c27587e310e2359431f8a751182364c6d28dbb15fe36846c68d83069200ec5268569057e020207dcc9309963252040c20d076d01d67138e490ff62cbc571403b8a622e4c7138a0d0f4e182c5958a75158638e471d83f70816245c29684eb00762932034ce271c9202a43fd8b2f1aba3854583402f941a01045098955091a06f4166802f006e0d4410a80ab12b60a443778a4d04120c243e88213025e283c044822b012a0d7c3eb84fb0e6e11c40418067087a243c24a810d144607840e9402f941a28441668af3142606f402089ab12aa14c4143806913062634148828f051629e401788b306821c341158225141e03b427d8a2d0e6e119c08984ad010100be166848d141a10ac18485690166242446b88a7048e03c455a8967141e043407d88f10fb61f5418e8313005e021c2f38275047a187c03a8a4c810305942a9407580ea0572034ca0d142226ac50982cd15e614c414381bd12aa0a44498812f00d222cc1a0870d135e08141158a0f01da1e2c27d89e1022611b43e7879c80d328344aa8291126204bc145828f1a6632a463f8a1318ce0b34579864b12ca29c46388c8712ea22e465882fd1a760104215848d050e351c6a78c19107a02843168a7318ea18c41598637091e32d4186893b1aaa18e42828a6f0c7a17d45c98ba7037a370c7138d991c920c242b480b31212076446a88d701e22ad44b38e151b060eb461580fb1b2202046d284430c8a1134460826f00d2072c6498b2b14ea18a448e88851c6219645738e3b122e1f8c438836c841b1e2c10240ed941e13ec2b1856501b72b7459484b6809f078c39c4041942226ac5098e2718ce28344aa8e49142e384c22483ab01b6284c5068955037a0b344c680410dde02ac14387f506121f443868093045610fc01984470712) (ReplayFast.packedGroup 6 0x14fc587878b042e03f434480f702a2053c0a2849d0546060c0f4802502ae288a0e5cd4f141a284c5178ba71a66284401989ab1ce232a46338d99183239244ca856f044627ac0da8149185605f409589d104162c3c0dbc78b01e61a220dacc3f18821cfc0d486c30fc618fc6b288c114ea364c6d28629123a22142a18e1b07e215342ff85fb0a2e17dc6498c950eb6079c2524157855608fa0a4cd331066145c2fd82a914ea364c6d286450c52230448e88850a86386c1f8854d0bfe0aec6ad8d5d1926325441184ca8207283c6168781057503ae58a831c818f0d84134849105162c5c4f78289143d025623284bb0b350226325830b0e862e4a03dc4ef0b9901e62088005146606c2034c3c90a120f142ae834707d20c1a019c029141a284c1e382cd037a255403480ab16461fd4386812f126208ac0194069850e0f5424482cd12e606f41eb895500d204bc0958b1f141e09141ca82d309f608ac45980ed15ba2962034c3c7059a284414383d5091225cc29881bd13560f5c4aa8089131a01a450784fb052201e433680eb161e081c18483e30f1622cc39b80ed08da10142334079941e13ec1668489142e01ec03c830907c622cc0404089878e0b3414383d5091225cc0de83d712aa0a44498808901d62c3c18483fb1166283c3eb8245165102261668a11142e2a140448a110a6206f424489ab059a2c3c2b4858d01ee1b1404a822500d2082c4bc878b01a612742ce85d313b502565088a0f00f6198c4bc408986120fec4598a0f0e6a198c47589ac80672634019408181da1cd43e7846680f72c3c2b4839280d306f41fd8225161e082c548858c80cf03dc2bf405b86be288a020c129148900ee4f88920805f38e471d83f708161024280402994222834509802913e2248401782910f921bbc507402f805227c450889ab0dc6266c4e38a13124228344aa87790a620b342ee82ff02ce03dc01d842b05221f2449c88af1262233c33482eb0c22185424c823907fe25342cf8567005e227c4508949046e07bc0f5841b11ee1f6c3ea827b13fe12cc39d8240807728444f889210dc6284c3538a17166a19845558a0f048a15ac2618225010e1f5c0e0887c805f14c43bc8a0d077216540638ade8053284c5068955008210ac014803706a208540558291149a0a3c145841912b6299c10487d1025e229c50783fd05b2019c184873702ae1252014ca11141a284c4aa803b050e01a41a98095037e28c44c086e70dca11640ec8029025e298409581310266283c16c84fb0516242410485e90456040a014ca0d142628440208531050e351c6998ca918fe319c5c9830b12ca29c46388c87007602545188975117232c417e8d3b1a9e17d437386e508b226040348353183220f4050862d14e631d431882b30c6e123c65a830d1276354c31c8a0514de18f44f589ed005e39c46e18d9912aa39240e5828b051e06fc50688bd1a6632a46338b93061625945388c71190e25d445c8cb105fa34ec50886e70dca11645d3889f06a6351c6a98a0514de306441e80a10c5a29cc63a8631056618dc31c85311b8610ac4d58e271b3225547248089053606dc6998c6717260c2c4b28a7118e2321c45c8cb105fa34ec50886e70dca11646a38d53140a29bc60c883d014218b45398c750c620acc31b86390a62370c506842b1c4e36644aa8e490ad224240788a5102ba1e2c0f6802900b6284437386e508b206fc29889ab12aa2a144bc807b0102034c26e849d126a276c46381b480f706fc5088531172626ac63381490b2e04142e98b4508c9016e70a8b371c7238ec489807b00b6243448b8a25047e13ac3ba82490ffa09043ea84dd12f106de103870d13a21e2c1158a0f0886052427d84450af6161c23681b70b8e17342f482d901e205740148acd166e3854542808112f2127426e874c8397356c5268d65057e29d46c98da50c8a18a448e8381084a0fc42a685ff0bf6145c2fb8c93192a1cf437b84cb08ca1ff40e5859c82af03d40ab41e181061f5a0ecc7cf033623ea0e5c7d5097506d608688f882931b9c37284590bb239245078c2b101225e43ea8a85054a385430584b8812b01a444f83531a66306441e80a10c5a29cc6338c750c6232a4159863717260c2c4b28a71091e32d4186893b141a284c50889ab00820a1c6a38d530c7200ec4f589ed18fe31c4643802f1ce225547248995137e0a44147828b083228bc4ba80951a8e354c50885311c4e319c06380cb0f9e01b403a83f70ffa293459b8821057e3854512878303c21dd204ac095025e29840958131141e0b6448484fb041217a4115873511d210f204aca1312aa31fc6548041141a28440178e711a66306441e80a114e6319c63a8b9306162594538848f196a0c3449d803b13da27ac4d58531050e01a41a989951a8e0a4420c88bd18e2321c5178975117232c417e8d3b1a9e2e9c3168631056618dc6a98639140a29bc31e85d91b86366472480951a8e34cc6338b93061625945388c71190e22e465882fd1a76353c2fa84190516306441e80a10c5a29cc63a8631056618dc6a9863914222814537863d0a62370c6cc8a0d1c920d0c2b483411212091c07881490ad234cc60c883d014218b45398c6718ea18c415986371a8e354c31c8b93061625945388c71190e28442988a0d085626ac7138e49053602bc0ae878b03da))) (q (q (ReplayFast.packedGroup 6 0x28342b68a0f0342066231bc3191166204231ac9090e8e2742319ca0d07461a2c515462d8fb222b4408461d942226a42ed4615844e1d1c386445d8a661172308c10d11ed0bee509810b05f518163cb86508c03020c2be45f7942e250c2fb45ff87e618fa2fcc6c90d9a09022fbca170c0a241425145e58f7a223a2bbc5770afd171637189ab132516f62e58aa70b89167e3be89508333066411f445192861142255c3f115b636da154cd3b0a0a35541f686391b4a0ffc32282a888bb12ac512440388061172197c32f0b230e34589458189be165a160c8ff12020b022beca130916042c286457b9426122c405452f911a2b1a197c54b162614bc1f440699b320cbc31483f106fe01a2155c2ab1c7115be4dc86010a621de4382455d993a0c322acc42d1271154e3b787711261145e18585168a9b1e942e44543931624c22a0c017002a00643bf452d9ad20ffa14bc33b052d145e2a58b128a272c0450645078dd61dec4d945038f1614c417f45018186110225ec7d30f590d1e35f83e6860f0d1c18344b98662184a25bc7d9115a1f82137cc7f04dd12b63bc826a893336dc1bf449392120fea238c9471aa511a66dc837e8467284c24681c104650d9e4e68a6a866b0cd41b344638ef60bfa169c48d05a501e603c8a7c88c31ae435d8a24889b034428c44479ad20fb2222c12b0f75110e582803b138217ec30584e2887f369c6dd41ad987e06b4620407998fe284c5928079117107165848c3e820f181c2c5400f838a003c0834425813602f4439434f8c660d3a159c2b3069d10463198636878b0acc31b4347878a0d1a19ac3c506690ffe537863c87fb29bc6c943ed94de3642177c2ef14e502860508a72861b32dc18643e9989629c21edc49714250f5e1c786a8878f09dc41243bd92f217e21dcc82f0c690ec636a8a128757025c2f243938192241a1c4c22507f90e1e05b893286fb06fc3ff42a78f120a9a1b6c37d1675011627e8044865f153414f406793de019c40c420d841a145a194ca87142d0c4e41f8e3a838707040e187d6823300d408c4311941623ec4eb84be825b04b4094823a85fb20cc28b42eb942612340ea42ad95f638e2155c90d1c750aa64608dbb15810a9e4508310854b181c38242998a1a00b40eb429598fe289a144c8cd1192153a140c627139109be28182fc84b71f6453642398c4e17ba11bcc93192a124c54f4223882217ca10dc5f515a61042014c3f100510836633883283d725e44e741cb88b2072a034c8851c3638c47168e411c7a145403441e9837a28ba0f3c54107c1072e3ec87ac82bf057c51b815c836b021c2e4417d850229c20a8c96514e100ee6b38a748053386c1ad8468804b00944f88025005200ec50840c7892a1ff2014c151142e28440148025018e06d450986e314221de42988a0d142e10ac1d883bd13961fac34e822b141e0e5458f817c836b28440128a0d02a2285c01480c70cc204bc5078a5b142605f650887790a62283450b842b0dc6094c1d882250cd60ea41f684630a7d05460148025142605420abc8cf127105462b38a110ef214c44dc848912aa06f40a481510ace28443bc85311372198433387690ed6283c135816714b608942868a4f010e1d6c14a827b08b21b6c232824109e217320a8c9310fe61fc450d82ff0fd61dcc3008a0f0456116452d873311bd05261668af2818f0dbc01d40819a760cba019c1bb04cd00965098029141a009450b828b0292284c20c8029141a284c0128a1705162554063803309f6020409781310266229c48482d9048a1c34184822b116610f40764081941a284c0148a2f004a285c06384fb051600cc5088531135625544f789090e1a081c115878b08da0a3c16c823b061209144598add010105265078419006503b627d8add11de1f82012ca0d0052284c012828b083200cc5078029141a284c012828b006628345098029145e13ec012828b054e2844298849113562554076812f026204cc453890905b2020c3868309045622cc1ed843d021a074c148873713c224d439686d9032a233446787ef022e044c24e857d10c503b61538a13141a00a451784fb142200941458531135625544f789090e1a081c115878b08da0a3c16c830911660a4439b89e1032a119c076403382562c6c4e84025854e28345098a11135625541488a79051e0a2c20c8a2f004a256c0558a670fa204bc453870d141e0b64392822b09f60d1445983db0db21d2c2c08112804b28340148a13083229e4508853113560f1c01282a71a8e34cc6548c7f142628340148033083228bc325896514e225d45138cb105fa34ec6a78c670bea39245088e711c260f1c5c98c19107a02843168a7318ea18c41598637091e32d4186893b1aa618e46388c87140a29bc31e85d9174e29e41488dc30a6212444d58d9912aa072c0ab89eb13da06d40a48c2b02fa10cc52d84390256293c3ff822113a21e2c10b8b0f06860d0407e868901ee05440a786c5093a0a8c4ed81e9054a000c51187db0651055e5088531141a00a45098dc318fe0a9c6a38e13083228bc2ec8d331952306441e80a114e6319c63a864b12ca29c42478cb5061a24ec6388c871aa62814537862d0c620acc31b86390c7a2e4c1e389750bea289c65882fd1a76072c373829111462a12012ca0f0866296c21c812b044a293c11089d10416) (ReplayFast.packedGroup 6 0x1d840ad84f11386149c04385e7142a0ae41a487c313c9149e50989f105f614341ed86a7091a23ec07c8a4911fe1ce42e444978eda05844d387e90a4e125c4cd426588b2099420f81608af702cc3eb426588b22044212896a82c3001400f8019142a0ae41a4824f13ca14e4508827f04b21de40b382ff08ca03dc3b1826482b715ec50940558d4228344f8868502c2015411f803502b6107c3b687f10ed6160c13d468f942601f42868a1107b6123438445838d42284c50689f10d0a058402a823f006a056c3b687690cc2062427e857b821e1b74353850c882b284c082828b12110d9e07b826480c301843718a1080c3054450b89f114260d9c03081ff082a27c441d883904f6255414682911261105620a89cc8a9b00d40c7815a882b26443dd899a86cf28444f883670a9a02c40a88a17040207ec2b989cd0d3a18141788839082a13cc50b4415915a0b74392810d09fa10540bf454d850e22b43ec84f10735037606e881a86cf0d9c148828d0f910d9e0a88a1706ce15345078151142e07fc0fd89f110ee284437189a9001e133c3ab857a86cf24144aa83668a9b054450b86071421128e50886e3099d018650886e300c1105e2588aad0b050e2e304868e84df319c137402d8a1a075c016868486231d743504153942e26e451f89e309450186030815103fe07ec2b980b1121227c420b8a1702a60e140074153942e0a4445689550df61f643be8931127213c43b489410e16284c352815311f60c444e2854c86ef06340b041518166054443780b506ee27c41c5883b107209ec148877e871727c446b877114210dc622c877e82a308040fa888d0cb619845068a0f02a210ac34f4151911a1984507865b141a08040fa8151031e00d43754151816a21bc05988d713e20dc4446865b141a02c40558b9306161894050800b174e1764051815118ee18c44ba8c730a8a19845078781183230b414a830d069e19a43338e711c4e0ddc7248d99071627c42908a10871722541c8838b18ce385471c8dc304de251c69982a8912b285412a8538911b21bc05980b506ee27c4148877e88bf0f6c22f459f8cb6167a43dca0d085621ea2a4ca350a92182a43dc87b141921f63308957126121be14881ff01660a343eb89f10efe198432d8a0f141a21ba43dc69f0d160e8c01a86ea90eb246c5074415852209ec20a877e84cf284c443826690e711e416b484181de2102438c479057a1234237486f8082284a374ca1505721ba2390c4df057e02ba252c5310e41054e3ec89d312c223ea0a3c14702a506be6208c3f19263254557875b094900c611f8685006206ba0a9c153099d18063008a1290cb095c12a8a170d4a16a2221cd4f160a110c6ae4833955e20ca133c49104cd0aa650a8d8507f20aa2244c89504810b5e24482d690bb13ec250485981060bea336c2c50cd920fe48f8835106e25e43728243098920ce3058a13000628d411f482f8d9229dc0cc41378cb6195409b89d1141d209632a882392ae24da405c95508b224d2131c21904c50fd6215842d07ea28323ffc13312b513ce4aa87488123283c4af84f2811f28444d585310bb9017e02f808f0122288a2bbca0d142e18244a181a3054215da3f2ca15069a1f923f5c2bd1325003e4d4800e8f8709fc13541a3942e18244a181a28f7709644d38077058a28523dcc8a7053913b640783fa84f313b413c47b392aa0d9a3d8c01b0fc51dfe4aa89308efb0a1c455409b8136025c315c9550c551dc64e68925157e2642221cb050886208c6ad476f87e20fe46db43b98fe20ee2004c9610011130641b84c0801322c4004431b8fb61f6418d4763857e1672398ca0d01ea062c0af45218fd224821ddc3bb08e50a16290853705090abe3d982af141909a613487628dbf0b64056464b8f161de410242ef85de30fc050883d1832305c5328c4085d30afc174456f8dbe15ba0a1c143142d0ce619c864a8d730ce435c46058dc61cc212dc09704b507260e48a16830f061c50745598ace181220fc41f0ab11db620f8b108d7b20c443a45e9870a070440c400f932e2b444c9400d801a003a1acc3590bd1054635e815080b7016c5904413813602f44e684128ecb006400a81988037007c00d81988ec7124418a475182261e543b1876d0bb91d3632a84c88e87283c09587b08e0b02ec05746878a661c12025c53315ad008e0308023009509963438a0c817f099405f4497850a284c0438225092e1432026c04d13f91cf6508860912f21e144b647399346279a399ca13044a21f2398c9f10fd5050e55c8143047d1c9623282410a76172a384c6e31352265a383c4650b3901ae50a834d00d60bb237bc2270e8e080a12dc95504b5060652f8180865f250c01b8a0c82a30cbc0a846d5942e18244d481a2839318244d4857e832f065c0e488128d8b369c32288c10c9a197418385110a2a39047188885123a1afe1fc8dba8d7b2c4c2b681508d771f6c3ec831688ff28541aa847f04aa0bd235cc64b158d1aa66dc83f080b30164350469d8dc6219218cc86f1421061e0c580ff030d00f608d8731048100ae01e802b06310cbe3128a0f185a30d41974659821a1432328c2d910b1192e1858625186a2c4c14a463d9c4e238a189ca930fd1027e15c809e85fb31fc17e41b1862638e20d0c8ad0a7621ea0afc15f1419066661f8c410362)) (q (ReplayFast.packedGroup 6 0x285412a847900d515ee5d385d90a8d15ce589838d01a115661ad86230f5d14ce29983e5132d116e57a838d08390a0e50a89b90b410636127818d050507060e0845a8a9b0284247452f9a66111c1f687e31a9e006c51a8d3b15ee14ba068c0d116260fa44b8844c8a970a4c61a83e90ade30642264517941a305c2b68516813b18bc04e4205885e0284318848f0409058600e816080d301a450a4379906e0de2051c29301450fb66b583ec87fb35ac1fe43ff9ad60ffa28fc9470a3d15264a38d548a8724ec28f453d92763552186cc9f0619140e64f8ac685df0bbc63a448185de31da005c2ef001502860508c76885f028400542af855e17ca20ec2af0be90fee1578c7286170c2c2a543f586161892068c0d10a950f8e5078099017a029c4ab84b481db283c4ab80ec867300443eb4031825600c2137c33904dd04460888750878b229c2bf4129891a04a21dac7cf073507d605b81f487570af44394355883a0fd2195c355085d096e04c825a856703142bd40899a66022204ec63101390a7610a8572840b2c74159409d8a9a0aca044ca11013a0f1465484110112306441e80a118ce31d4247860502f902760448c19107a0284005863118ce31d2044c29d014218940688ba705de30ac04e883d182e08546168a1106560224102432b876a1064509408993e2022214ec00b18ce31d431883c5053a27c4654429d851a0a444b4895483571fcc0d5415182a2283a149c0d10c4908163718558838f27c429e41ab89ee0eaa0d2caaf0eca1b342a4413b9c26233c70a4135835606940d3832a82530f6c524412588d618041c140eb825204140c4406380c603aa069c0d3106a20dc13d898b0d4d034e50880d3048e049405987d6824b1a3c092812b01a6091c4c78acf026a0a4414680d30276150c4aa4135826a071c3eb41358a060812092c0d30d1e263c5678837106a0a741238293141e04d41f18a1104ea257c43a8a13024a140c103429d941e262c41b88350522228a069c0d31425014e0f6805281a70a340de87e90d1e26144c7898b159e20dc41a829d097611644518a0f025611141fd878b142202cc29882ff02ce03dc14380d30bd21f5a069c45906e2255406981d915390c66508853106310a760de80ab053a12040978303141d1a3e34785fd14191a9e148828d0efd1a3e41b88350fd2090c2628a0c8c8b189c42f4557927e155a31dc5ad07e118e600189e4813f0d3404f45fb892a0a8a2e5c4190e1916b66cc829e85af0b3416b458394221dec43040dd81ba204219bc85b160900ee582803b149617ea199c8ff0b59063619b8333031909e626e82788aff1d1c4f7823a894b17543c184a48af703344e144cd9b5a224c6d742f394221e142664181830205fa01fc03f00720bca22dca130916116a25ec45909790ed609583b48ae704d4103456f941e30ac2b684ac8a9b123c58e45378bae22a42e54527901e27420d0c883034111de2a68a0c88530f9c214440f852210b4207847a885f085c21784768a3f18e431d8a4b1aa5146618585188a1314942e7450583261ab203cc079158d12b661a8b12882f105c50b43d3941e1e441e943c986e621021bfc1bd08890aa63788a5482df0c7418b88b30dba284a034cd991b0a36346d386bf067e0a7c1bf88850c9e01a208fc115023e0f820a5c14b02de1002152c21f0452288a14aca170c0e05c43aa874f0ff615fa100c7910f4228920ffcc3f18821b043638a2483f7255c47c41f5812e28443bc8a1b0a4a181c17f404b80961814508415192be21d2025c04b142503a64f886a680ab1b34417404b80aa012c5648151142e0a44395404b816230b41778a0f141a1e0460c883d186a2c4c63b8ba701a222d46398545001618c40a88a17089201540308d991c261f540558b930bb20a54186834f1b860a3472489f11a6624ec2c18a1113520aa40308151142e0a344f88583142202ac3bc8c2d05de283c5068781183220f461a8b1318ee2e9c06888b518e615145c98295061a34cc49d8e491b86002c318834f0bb20154564800908923664709820103fe07ec2b981f500962844146858302a2285c4f880550faa1f3c50781ff03f615cc475810b0d3a03a44f8805515921da4148893081d3272c293827b13b603a4256404b9c4e09bc69d85051aaa18e41ff82a50ed21e3449884d1100e1fdc3f98941127a351c6ae8d4f160a0ff46d286450c52230448e864d110a38c4720851507920cd457485091c7a38b470d83f1053e15bc3f4851f113e012a152cac90ef2160c4f887d50f9e28344e5853704f615ec29289a9130a0a14152879c8af71a742008837021e0434402868f083e15ea154ce711492294c475826f1c4e0aa42b788370d4f09ec1b845c994022c122c1c9f10ed61bd437983708a6f149c3ea8ac90f9e2414352846508ce172440284f70a6e22bc11e45278186149a2bdc1610b0512b650886e30959149e0628a88892f0f94512899d133506d6509848d0a1a26c40da41538ff6054a20ac1df0a1d015602a8a0f0c0a28421bcc5230f6d0996482862111ed0156143805482b70f6c246899680ab054450b89f100aa2554148837880ab25540fd81ff02a2285c2b980b1015627c420a868f040207d402a857b048e284437189f10d1e283413289f10d1e28340538097092e001400f801913e21a3c35080090ed2) (ReplayFast.packedGroup 6 0x305c1fd855c805b01a42b585250dc2025c12280a71a660bb43bc802d00d21b8404b80a7028e1de403486e100c2284c1128525048a13f4162828d037a0a1c184829105161f5c45989550fb2206c407810501ba050c36b8a1700e224e450680ad065604dc108818904d6024c045848506be288a016c17d0572284c11284fd037a12344aa84fb152e13c4025828d0fea0a2c14787d711aa041450b81b500e226a45238a0d000a00b20bece7113e21dcc35585210d3205045068c1902fa30b4509822505160fc20a3c9f1077501a62b38068815b1a6c0e64069942634cc1768779082a0bb450981bd1a6613f42ec84fb152e13c427b814700d21de41a482c50fea284c246895506ea1b8c4f88181044a18ac05687d501a60922034ca171c261fd41198ba7052610bc27d8c2d186a15cc0508631091e10446cc8a97050e351c509848d07f225546e184fd044a012c146807105160a3c5068c1914ce1e04095844d172615c4633830d04de150c5108d3b055218fc6a38c7f09f630b41378d3b1a9e255449c893d1282392422484f11c4e27c4004862b0faa10943fe86111b0a2c14347806915660be428744159ce21b8c4f882250d561dcc5068c1901b21a64333827b028217143668c2d02fa00041f8c83d085e0284318848f08220fe415c8d991b0a1e0463f8a131b86389c1438af31a8e2e9c2ec8a97089a012c186828d0612150c724835f06c60a3c20c8c6707e6299c107863f1726085c1378d3b0d1e353c6d28dbb123a0e042ac83f10b5a2c1401d82b508290be6649812719290926047806d05f108ce119828b051e1b7a0a3c2870fb22554456828d0fea037440d8143028e285a0e6c9550732282c4d488c50079051e4f889cd0d3a20e431541438fea0a3450981bd044a1f644aa84fd08f2273416e88fb1272043434d8163039a231c21682410492050c146865a8287283409586d70ae206240a2818f0285046e0a3811b04810be63f782f90de2090404286ce8daf0894030820e861b2bdc18646119aba281c3f1880305322414308412d990e1b12016ca13047604b4082802d03111b3633383ba8d8f0b1423c88d88023004c00887d68c472c141fe4585851a188a013c02705450c3663f8c870b0a0c3232dc9f10cb6188a362ca03034a04ba347cd3b0d1d0b4e63f8a131a66288429782d30d9204bc69d417392aa05ca2bfcaf70afd1b0650684630d7f00dc3b146a791ba184a176c9f10ed20a3431140ad941a04ac176827f142a283408a868b0ae206241d1810d006a02b20c0c65b13e206043fa89308d1f1524169463b9ce2361450a8d8d1b4e1afc362891d1c2a0e042ac800f0c7517163f485c48ce720dc2e2455d98fe321c509855d061a06942c2cc6715e90c46188845c8947255445744898abe122208aca1504aa11e417a40ad92aa28543bc842b015a1dec4be89770b0a128c47c88f10ce605c412081150e261f5411e462f8eb209022e7c0370e090bb650a825508f20bb2251c5cf094609fc42b43d987aa0f6409b4625941e04ac34581828c470a444aa89308bb725544b48024814b28444dc826b04ee02942ed45f5883a138c6998ab30f620aea2f9c38f15aa0902241c48301a6266a2f1cc950df228422eecab3146a2abc50345a1906628f22bfcc87025d152e3ea80dc8a7b34ec29e4485942612144db451b811e2852283ca110dc60c62272c4e3034a083226ccd3d0a3512861d187a8889f157c120440381a62a121f6c5d90839069e0d3840287d3258c51c42a98a5a0aa41ff435182a215bc60c430b9856152a16ac05515e90b4e22383ed0553292c6a741db89c20eda0e1c22b0f2e080a0c0c1bd111505ce22c896882a30c2c58983e912e2146209bc181141d04be633850318fe2bd2088c77708c502b6506842b0a0d02963c5836680d71f5c14580a5051e0b54146828703860a441a8895500d6285c0978a0f0e9a283409b828f05aa0d441468291025e283c14386d7051602941a288b30cc22554056897b09f61e5c08886d8826f07a4380870d09f624c449a822b0bc6113c50a897b04fe0d1445986d910ba1e54069898d095e232c2a7412f8522070c146828b051e02940358a1712aa01c45338a0c824f1fbc3a9875d103e2892063c8b3068901c609b84c880d70a1c146828b014a0a3c16a87d703860d440358071018e049c4d7812e818f01c43eb828f05aa01ac143828d051602940e18351015a0a44507834511662c9c27d839b0e021dfc4c6898313da27ac3cc8955126a07bc069844f04fe178c1228a1113560544508870112aa0a442f1848d0106113c13f83451356034c3bf84d709f61e643cf89ed131a09dc26580c682a32834386822b07121e6c250815109b21e5447281db0bba05cc22e412f8f161bbc5068a11044a2554148848d0106113c17d839503aa09fc1a289ab0efe135c08688b313da260c4c684010ce609dc0b384cb0eb61392063c7df055101c61468071141a255414889f112d101c62d0842b006e0d442bf82a3050e0a344aa87d703860a2c052828f05aa01c41228291018e10ac143828d12aa0a4445989f10c561f2449889690faa283c097881b0e621252063c2d30fb627c449889690dae04bc5078731018d16863eb828f05aa01ac35e8a108aff1f5c14782d500d60a34122829113e2095c4aa893104f61f5406985b680d7))))) (q (q (q (ReplayFast.packedGroup 6 0x29a2024c6c90be901160738578807330b4081820d192632541118ab30eb61f1a01bc813032e127a002c28d000900d6005863118ce0bba018c2d509c500ae1fa8c35039a151c045812c805303ec2714021942e26e451f86a50d69007e63f8d471b3202b457a8d3b0886353c1fe8da50c5100661c280fc80130d944914005850e27c44aa8233141a04ac1488021142e27c44d486e31426056c00c8779141a2554025887d13b222bc37d841f128200241128029142a05841a48005141a255420f89f1115e1b8c001818f006a1dec088858310ca149408c8a7f01d10016002824b003e03fc0c58571030e013c40888b3115200ac45980c10bd500ae01883d505160a3c136802b008900c64fc831d010e0c7c1938031028626a40ad89550baa10a40de843908660cac0ee40319152159c0048a1713521de437189f10d821734292878d01d2125c54783e502f2117437f8648805701241384005942a159c506841f07460644043808500fa08fc4f28005049e09fc0b384650d7e1b042de82a31166018a014c9f10ace08944ec8941141a255420f86fb13521de437185310906051c20684030b321b04315889f0326130c1f280870f1a06f4003875303a90086148803113e20ae42b380090042283421580190ef2012c12a8349007200a412c89a513420e7429a853904fe18cc12587630f4a035c2324029809600c44f88567069200e401080190056306441e842f172605440508631141a1e0443e8c2d0a322bdc2a28d330822284c11282b90bb200dc738895513b236141fc842b0ef2351c3718e491b32056c524830d1b86150c1f9863f00ae021403e8ba7055a09bc69d81f51a9e36946dd891d070200a4125818b01ea061c0ae82bf009e1544037852b14022c1431d8e27087210cc02f87a280df1b0410e840c8053095415c8d990746281c3d48b0505fe0a7c09d802880af0ae40c883a301fe07cc286404f8ace1de437189f10f9e1f54232862b0a4a1b0201cc25513e2283421589550cd60464145828f01e2205c11d87d5048a18aa01bc0210062283421580190ef2284c0258567091a0db423c8037135225dc506895504aa0d24406853504fe00e412a803505461f5c15b8083020100e631983a30ec6092c1f781d908c900de4f88a13044a00c423c8021141a10ac3bc89550dc609541a4880d0a6a00dc13f868b02220bfc01a814f02ae0e8c02b83a708d60142010c29113e21b8c4d5803102c2284c0ad8a0d04a614c4215895510fa22bc04d81470fd211e4112834904aa19ac2ed818705ee00843bc895502ae141a010c021075201f401c846b03a900c614889f10dc628544d58a1302b62834129853108561de44aa887d115e026c0a387e9059a08940188a1512aa055c2834031804201f40478575037a0752010ca0d06da19ac0188685047e05741e380ff0ae2061c010804f03ae0094126868c80630944194807f00e6078418b401985220acc4aa8a1300961b8c4f88031142e26a40ad816104d6284c1598031142e283437189a913e2006450686ef028d00664ec832f085a2554457819f132600640c5851280330d3450b89f10dc626a40b08779141a01bc00c8321049e27943d4896d01ee173a037ca17135228343718685047e057c2c1811100061494352820f01d100c64f889d9085a0acc506873105520d3415c806f01720964374803081731b8c15c834d00de10b43988779141a0854018854106421f943d180b906ce0bfa159c291142a284c50686ef028d0aa650981470dde2832135c07d064a0642107c17914c5067e3778a0c83231aec31b4101873e205c4598b0a80bf0954506831f10f60e8c08081e300be023c1f787c31019058616487ea81af1f3c2a84037941a04ac01b802a80ef34f46a78336809700b44f88a13044a1b8c17689cb028213f4302810b02fe10e42cf8a0d030606440c78077142a189420c8491152e012c06b82170bd60d7c0ee86a1049e017c29a40d78832083a015ca1504aa283421582b90ace1de4371816110f611dc34f87a308fe067c29a823f04b211f422f82ff005603dc1b1835f06ed01de3bc86e313e20bb406b85671396199c3f48077124109263fa877e84670a444b44223992a0acc649401d803e00745034211818603143e34017819603343e34015802a005c50341f59a661a3a007c6e3001d07362c88150836b28546c283f9147500de50a82bd06ae00dc21581150a8218ca0c4c94f127a0cca06cc439026d035e06c80d70ee501de37182ed142606f4016848b021608940eb84fd059a0e5427d8a9700960624107817f087210cc184835f00be01dc1c287d683131de40a089f10ee506063ab8603093905f61b786c682c727344e7414793e2128c04d85208287175c2ea8532825f088c097409780763632007c9f1001d00b60168a1505da050c4f88779012e1b84176856b02922a5c4aa84f109f600b450a8a13037a089429884fd0ee61aac0a08a0d0ae2051c509824506da1f5a0a3ca17137209ac0fa82ff0d9e090407b87ed000a1efc218866b021a08fc02783b082871b8c4f889ab0ce6264c41a827b139502b663f857e812f159c0168a1505da2a5c2788955142612343bc81bd0dc627c406987730cce09ec22c87d50491024e3ec895511f6058c16e408b87f60e3457b4069974e03442ec8a29052615341868781141a) (q (ReplayFast.packedGroup 6 0x25620cccd47172630645148ba701161e3c6338d991b060fd403180a101fa01fc58e836714422834129839d1182112450a82d5035e025c6d080ff123a044400d860d0d52040c1dd83c71c7a0eac3098dad1b5e0cc419683c3113a20cc0cc81808037351c5c9835b00362aca1e9c423104a25144ab86550aae1e141d98a151356034c29881730dce1c5c0ed899b010e227c47683e508060f4a211c287141a28544d581bd12ae14c427d82cd03d20a44147828b0b0a11ec32f8665084616143328663051e0a4427d8a151356034c24581bd12ae14c4542894104ea25e4122899b0bce0e0c3eb89c711d6021c084858d102e074c07b840509961872211ca1704be0f1418e84110612192c12288b308da0fb220fc459164d10562718c6705a909be1398063015a09bc65480051855062e0c5876683b7076c1eb441392f226343f88930882308ac3cb870c8807284c0de82250af90ffe32f84bd04e9026e009830f013624221fec7850f950fee598861307610fbe48e82a114861d9c71e865702f20fba1f9c3bb1486247416e83f19a6600ea1d3cd3307090e7e10684e31832068c3054307873e38f41d3830687df0e9c1cf830687630ec40bc839f066a0e9c71e844887db11641ea41858336131c2d481850ff90f564af84fb153220521e7c0971b4203fc48e8a4307760e7c19a83a71c7a071c3b343c3878628521e3c39f074e0cd202fc3f900bd0f0e3df88970a9d0be617c876682c30fd40b081c082f3390c0bc43bb9c8205e21d8ce1d1c590eae70d861a875334f42a443a79c922baa07ace4901e90e7e724851c82030ffc080439d87e604021cac52d0c7d0e361ff863e87170ffc320407f80fe151201dc03b07f90e1601d8d8e86ef2c146c7437583722c321b3c34f029d027658e809d029d06ce50a89b910cd022e6338b93183205446388a0d011628420d6cc3f188206b40d940499a8e0122164c2c904190d961dc81ea86b7351c10685dd041d0d5e145828f0c69046e50882ad0dca19543c288ad0c1226a44a183170bde046c3e682910e690ab6178845905590126024820e862f1e1418b42ad8f5a1f4c17882ac827f250c09f431d8516284c112831c86a30f3c44f843a849b257c4d585310caa17f41a881bf0dce1c3422c824d07110d46340829112690d360d585fd0fd1020639780ff1b5a36bc1988da1113a28040e28d8d0d72020219cc4df0e050cde41b8b028067284c113808513be12441b286fd051e00ca199c3651426021411389df0ca10c7618e823a865f284c112841910b21f5a031c06303810ca6508895f0caa247c0d58aa90991070e0e18309116607ca00dc01b16590c763a38858862f1acc270838a86030a3c58c42f9866220aa17bca0d141e1e0461685d9174e30646548b9318ce0bf2177cab303690bb6633829685bb36641fc872e85ab2e4c5d385d908390a5e6168a0f0bb20a5a0dacd9903690b2600e801700a9022e5c9808a857b111c347801d002e2b4c056425387ea0544050807f0a8a2c74347844704a61ae2045c5d901150aa663f8b9302a22e9c514807f05510aee03f8c868567197c11c40cf819e08f2157c2b9094108b61d5851a835f138c0d7820c825f08b44078202811704bc2b681af1832022a128c0c301960942156c65304790aa664380788543183c3b7429f87f210fa14cc23d08b201b2136c465122209b214bcb93174e098422d427b817a05ca138c9090a4d09b6485846484d7284c085822509160a6206bc66901ad098e4cf8aa2846730ac5078b93183214641194261972615ea10dc01d0435097e05980b504750966089879a84672bd43d5823284a7007400b8ad280ef01dc6c6425184821c9429d856911b60f0a0c0cd991a8e184c0c08296849f121c415424d8cf224d2124ca0f0c4227d211dc28b0789075632289cd012607542b181ca84672e4c1f641159c3a0452091c12302da0902107cd33057507ce52e8a0e83cf044422441e1857200220eac4fb12be19144e687d9115a072c40981e710f211920e6c6130285071e41586a906622b9430641c187ea0d4205dc0bb047d069e240848e828f285c44787bd0aed04fe15084d0827b39240a340bb84c221fa027c04f015602ec509841913a100c64198030817704e409e8141027e0924055828b0fae284c496874701761f720cfc25704aa285c30489a908a1064e04380e6832322cc26d418f88ea098a0c5c0150955061e02a84ac8117022c5014181866228020b0c16102a105e67248514808b038c0224127824e20843f74161871a12b2068cda104222b62031c0d1071a018a0a3c657028d057e075833482b7195c08881578796389a081ce1b0205053e6998542828f03d472083350a2a03aa0a1c6171c7d04b61ad864e822b0d6c7194111910a193a081c8851c6504066d2864281ff36946de40fd885e18c2005c00b0c6103d6738865c81d739c428840e98e8a0402073c8810321035e55d86cc8027004c19c40c181d6283a05cc1811421028e21181a681370704509408b855e01fe0a883fa809f013c4f880050dc6104c239883b04f60a34148877e809f001435e804e80e703740ec8240809f013c50b8a15058a0d3400280ab068a0c0408a406f8df21bb2031c0a31625017e1f9864080af17246c6404f9426001400786ef141a0a340e340078ea6001a025c8bf04be) (ReplayFast.packedGroup 6 0x2c4121861483d307446548b93183205441fa82050a9a2c7450b8d330a86020415984491c26370c63f8a0d142a26ac2ec89571b062bcc154853d0d1e0a1c6a381cb08b22a143c78d99033209d411e810104f22304220860b0e5e247408880f5066a03ac1dd81031056368404b84e318ce0b5206ac2b3142a26ac4ab853108aa06cc1c7809504ea08f423284f509ba03542cc82410be624d43c487830f4224f42af41d1942e284c50a80811356255c2988b0305e2158c37389ed13d6130c4ca808707b626fc0f486210f82241449e89270f4a094c44f8455047207440f28799102a0c5413487db04c907a60408a1513561b9c4ca89bf0ac60a141788d99160627ac4f680b719522e4c60c815107ea08142a68b1d142e34cc2a182b30892384c6e18a13141a17646c187c703d21994494802109de0a04165821f045a0aa4347839d118208cc6d08ad90f1e0a1c6a342818ac602043738285142a2c0c0f48929004224bc3e389ab132a0bc46cc8ca9172630640a883f5040a153458e8a171a66150c2248e131b8628342ec85311b062bcc14382a91a8e1a3c3c7839d15b223046d080ff123a044407a833501d60eec52181031c4e18f441588eb096236bc38d884f0f4d094e50b8461052a041a11cca150a6211542cc88930f061fea119ce1301fe247408880f5066a03ac1dd8a43020618f441584b1109e36ba0f4ca13183228342ec8ca9043e0aa427d8e131b8602041788d991b0632a45c9815107ea08142a68b1d1a66150c347839d1182158c37382850f8e28544d5899509862c0c4f589ed050e07a2116ca150a6211541c78465048202542cc80e10f4e1e2c3c18189040e289405a81d10e8e26d42e3421f883228ba0f4c9bf142e112470989571b0628546a3878f15b2368407f891d022203d419a80eb0776290c0818e2712ba20ac47584cd08821b0c35682010b72254a0d6c5650ad20c244598361023d01ee2e9807a810302045094175877605e41e58e270ecd022e1818459150a09d2040c081035a022a0b8c4ff152a0b1a045c081141a07a4045816b850e0752040c08102d6022c16681710ac615942b4830911660d841d9811e82e30a1c50a80d302ea228444f83b313561e1432a89570a6206ac2098199043e180c31082c30e1e24fc0b8874f07ca23e210fc3fd0f0a195429884650482165c142880b0cf60bfa0ccc4050f9e0a443fe4175942a26ac3c2865512ae14c445d833913d20e3c2eb85d508ca180c31082c3128a24fc20683dd11f205d40b889790f0d05ae50a8957010219540d58413135614c434082911269048e095836d06ad0206506816b024501fe60c8b9307ea0544050807f163a351c5108a0d1b06094c0408a1482d706f42b185650ad20b3418488b306c2036a091ca0d02d6048c095836d06ad048e1438c2b02d632a460c8b9307ea054405085d9141a07a45d3807f163a28a450a80fd1b32022c7138d831a8e0d9c6e18c7f055207d4238839d024638544608c67046606bc570821f0186066210fc21f01921104397891d1486195c69981c4843f370c6c183f70c9a34cc1e741c5812e006c6d0860d1056184c3b3814302f20f1a0cccd991b062e4c1fa8151014203f42ec807f163a0d9c1ce8dc3118231fc6a382110ebe2b646998da10036007c306891d0d52290c3b3865702f20f3c1e389bb0972050a091c4fb02d62854069808b12ae14c415981231a8e28340f48c190bb232a40458a15055234cc3c784491b32360c5c983f502a2028407e8ba700fe2c741b381f5073a31fc6e18c2b1356034c71386e7050a319c11981af012e006c6d0860d01fe11a43548381025a2cc41d886131b5a0cc419683c30331048e22c8a85114a09d411e898d1306202c13c84f90e92233c22982890b1e048c1734199838a0606419818082d72854506808b037a285c0b58225088a04ac386878b016602920b5cca9142a034c50681e9142e384c69982870331029615989ab01a6283424689570a6207e422c8a8504ea08f4452880b0c3e09e44c68983085a02943a4846302d6276a0fcc6e70bce021c28681050fad075e3c185d50b31066661585d9142a26ac6e18c7f033106de208870d044a177a092c8ad01b5022e0458125035b0ecc14382ac82b3255c14085c2824b022c50681bd050e0bc412d81cb07fe22b411c80db04be285a045c1bd0116158c2b28569059a0c24459836101b628341d9811f883e08f206dc4fb12ae1044386822501b5022e1e989ed13d626340a4808b050e28541fe87850caa0b344d580d3091606f44ab853109f60ca450b836f051608b41eb81590e2a227c08f835912120a44084800d1032135435881f9144a1d740eb408b850e32a45c983f50bb20f4c0a48ba700c6028460c807f163a28a450680fd059a370c4f589ed1b3206f46c18a151a8e0d9c04584fb141a0f4c16681491b86263450a80d3037a17644ab8291051e2a140928e1304be08ec18e8411061209144598422824b0a3c50a85311a6628344d580d3037a32a463f819918560894222812b065e04940db408b942e38541e5836f05ae13a412f8c67011611d4208870d061207d4112821f045222cc1af839d185622fc511884d035a230412e85d505fa121c570872f15b224746d081111056040c1dd83c71c7a0eac309860d1a662aca08fc11f04821014552442381da))) (q (ReplayFast.packedGroup 6 0x2b6c0c9c0150422057a03fc21f142a020403f8d9902c61b9414381ca80ff283450980c3050e01fa0bac10302b603d419a817501d5057e220802f02671cbc326891d01ea290c0af40c3883228ba03fcca9172630640a883f50a9a2c7450a81331a66351c51082050a86035470a807d1b8631fc5098a0d010217646c18ba714520aa4297878f073a23040c5829108320a3c208870d07aa08941ac8c2b059e01fc11d8229123a389c06180cb18ce290c220860b05aa056c27181c48317360c1ce88c1142a097c0598e270452030c220872f123a290c0ad80f5066a03ac1dd8179031600ba099ca13141a285404089ab0a620e3c2c98465026636640b1886910da06fc51783e082670a1c6548b93183205441fa82050a9a2c740408a150a6226ac1c784651a66150c0cb878b01aa385403e8dc3142628342ec8d4709f604cc6548b93183205441fa854d163a020450a8531135634cc6a38a21040a150c0cb87830f12164c06a8e1500fa370c63f8a13141a17646c180b3016228a4154852f0f1e08a41ce8899118229a456d81928267081c098813305b20c244598b190b8e0f8415484110e9606ec114421f81aa3854506807d1b8632a45c98c1902a20fd42a68b1d040a284c04085d9048a0bc43738d99050a34cc2a1821f055208a41438d46845334cc3e38d831442111c1ce88c10f1e2b646d080ff123a07447138a4302b603d419a80eb077605e417c886a83a30dd43eb4197871e29ea0c9c78b0f0604d4713818981fe2474521815b01ea0cd407583bb02f20aac1278766826b097c14588a7040d035650a82b301aa158c2b284bb0fd209a206ac07d01aa0a1c50a82b30fd213d4331883705a2284c50684590606202c27c8279131225fc49e88cd119e04d42c78318826b0acc22c8af3142a045c4ab8531094e04d412f84a503b2113a09ac30911660fb40cb8791089d035650a80d5022f27ac4a082a681ab045c1438ca9172630640a883f5040a153458e8081056634cc2a18a15106e1b9c14287c7135626544df83db0986021c1788d99160627ac05b82450892283403e842b1b8631fc50985d912ae14c46c18d4709f62884223839d01aa227c0ff81d10596229c10f8ba705521e3c56c8da101fe24741c08189040e319c1488419051e1e2c10b84110e1a274411d83d5045230ac71385a306b61934360860d026a064a0e8ca1512ae020415980b7106e0bc458189eb13561b9c4ca82850986021c27d80d5113e26fc1ed8531033209040e8892f02de1e6455b871a83a3255c0e888cf0ff61e0c18c41d1852224d208bc07d141a0a1c04082b3142628544d589570a6213ec045845904d209d411e880b09f209e449e828908a6161c44f81d10fce06fc5178117048210145204239877603aa0f4c2b304ea227c04581d11015045e2af81170f2217320e8c9bf1302233c3fd87830631064e35483fa831332a45c98c1902a20fd4102854d163a150c5108447073a03fc48e838118fe284c506825f016a242471387470e66193461580f5041a0cd455980eb0c1a0eec3548b3082df038c414877507c903561ed8a15135614c422a838f08ca090404a85990f4e03843c1818907ca22a444988130fb61aec540831480fb32a45c98c1902a20fd4102854d163a020450a8a17056601f43f48d330a86198c4188d99106e0b442248e131b8628344d585d91b062bcc154868f073a230406a86210f820e4c4828941108a36bc397891d022203d419a80eb0776040c4158da1050e05bc50b8d4706061e3c4bf8ad915de0a54376825281ab285450b82b300fa1fa43318837050e03540b7c9ed060503567098dc30102285403e88311b32360c6548b93183205441fa82050a9a2c7450b82b30fd234cc2a185d9141a0b4457982a90d1e0e7446086630aca20dc2248c7f1a8e116418182790f1e27ac220872f123a044407a833501d60eec081882b1b422b6404b8d5d002e03ec20a407d942a02044d5822d03d2035416b8287141a07a40e88a17142a02044d580d507261ef413a83bd09ea0acc22c88b7039636646548b93183205441fa854d163a34cc6a38a2104861f044a089050c421cfc064822d040a150c2248e131b8631fc50985d90a62360c22a82c71b5a05bc2ff82cb05b223043a38a2f174e28a415482bd0f1e1cbc48e811101ea0cd407583bb1486040c713882b0922368456c80971402083403e8733185505be50a89ab045a188450b89050f8225042988455058e0e4c12b842d04960324062895715e605bc50b8a1513561f0449e8941120a18844ab83db137e10341298239032614da0b7c7e7111223f40df84910fb60c6c4ee82e70fb60c6c0b7833d08210b9e2fd879885af285c4d587c1128224141c98621113e213c14a8253137e1bb2163c89b1126094a0f4ca1503a2285c15982690975035650a81d1142e0acc06a826904e903561438a15141a284c50b81d103d20b2c06a88a1113e32a45c98c1902a20fd4102854d163a34cc2a18081056611247098dc318fe17646c18d470396022c22c8a85101628846cc89ed047a24f41218279046e1d1c2208a2f0bfe28a415488c10a5e1e3c397891d022203d419a80eb0776040c4158da1012e138c63382d48503141421e426988b22a12132c111020608ce07a815f8776057a116c9ed138e266206ac2b3142a14c40d980d5047a) (q (ReplayFast.packedGroup 6 0x112409680c5022a0eec1d883c71c4e38f411d80cc81bf285c1b687d6819b384c1d540c5942a26e45c986131b5a36bc19683c3113a060203bcd4700ed026611280b512121d1c08289db093902064d5852880670a1c019407f8bca285a028c4fb071219642df4033806606ac27d83b30f0a195450a809900a2032406686af0c0618841618793128a24fc06a889f01be0802028cca9010228544d58033076606ac3f48b9307ea026428b82051a66153458e8543182e01fc509822d1b860ab46cc84fb1a8e1e1432a89570a62360c080889f06a603144058459047a047c14c894300021f5445984651c2a205c1c385b7109e36bc2ff88c100a215a40d685b10b5e0b3c20c8527072e1ac42b0872680a310b44a18a151a6632a45c983f50a9a2c745108c7f14261e1429883fd0b2e1d8c33b82a308320a3c1c482b709d6014409082cf06860b6410180ef00460eb2090ce151b86360c50a8ca917262bcc1a28a29121214bc077815f075a0dcc7134101942a06ac3f48655071e164c1db819708ca13842b1824102e6202c08f8891113227ac1a885b102421c9a06fc7551222162a06ac53101aa047c2d885a70b3103562b186e70981031650a89ab076606ac3f489570ac61b9c1fe82850332090204cca15006601fc4d581ab14261e144ab85310132180c38a824d093a25e412f87d50e81026650a8033076606ac3f48a130f0a195404c8a1513560ecc0d587e909f61e144ab85630dce0ff42618285048210143e788130b46165c33e85288133202c14c868308ca165c2b4824c80ff06ac1d986551356255c50b888f0e9a250c3de8459062e25e425d837880fb20cc06140379b0628544158501006d00ce03e8033018a03241fb82231b8632a45c98c1902a20fd42a68b1d040a284c5068a15010226ac2ec85311b06035415480c30a3e0ea403f8d3309b2025c347828701be20c44218d991b5e04046d0872f09320e0404c40df942a049406f8d98824b360c50a8d33012e284c0808da101fe00dc48e838102ea04b470a80f505660cd407583bb1662389c12f837503a209140dd82cf05220cbc134841106b21e6a03fcca9172630640a883f50a9a2c742ec8a0d142a14c404089ab142600cc06a82a90446030c1d482050a3e01f46e18d8300fe20c46cc8d3309b2025c34781011b4203fc48e8381050e026203fc2870102285406f8033142a14c44d58a0d1426035460c8ca9010200cc111807d1b8628342ec82a9018634cc03f4099942a20dc41a83bd1a6613d4121809904ea20c46cc86210192031450689570a62360c01b880b06e205d409d898912fe38543e2831d02da12ba06fc2f102c61b940e540d5844e2bcc51780b1059606fc3a3861902cd01fe6cc8d8317260fd460c8151014203f42a68ca9163a0d9c0fa839d1a8e11c406280c907ee1e3c06a8c19172628a46cc89f30e7e088c0648c7f142605445068a15135614c46c18ca918ce0b5400f84e3123a025c1c08da1006e05d470a82b3119a181c0d9807e81ab389c04b8da101fe00dc48e8b31070204f2061cc7f183232a420a407f80fe09d4405407f848a14a43c58134806f351c0e34033806627b44e385e080672854019807f0ad215942b1807d142628344ab80c305220a1c20c84110e1a036c27d822506b212d416882cf00da074471380d480670a1c03f8569142a26ac4ab853109f6064c16885ed061222cc01b80df1426283403f85650ad2158c040819305a20c244598a150a62255c4d584fb006e049401940df9c4e035606a8e151b8628540408a0d142601fc2b185650ad204946cc8d8317260fd460c8151014203f42a68ca9163a0d9c2ec82a903ea0e744608d4700fa34cc06f878f1b5e06220c9ca1501022834509807f0ac615942b48125135614c41c7859301be28bc0dc8300824b058c0df812481bf035470a80331c4e36646548b93183205441fa854d163a351c6998a21014203f41b3807d1b8631fc5098a0d010217646c18a1514520aa4297878f073a23040c48dad066222744dd8c6701bd00ce27d807f0aca158c06a8e1500fa370c04085d919520f2c63380df0b6616d401983e3023d037e6cc8b93183205441fa854d163a351c6998a21014203f41b38c7f142628346c18a2905520b5429781931b32351c6c18a150f1e037c6cc8d4704221d7c56c801f1b42247408880f5066a03ac1dd810310561aa419685a10c19037e220860b0e5e138c06f4193873a230206fc91d012e04446d080f510560cd4081823880ff035470a807d1b8632a45c98c1902a20fd42a68b1d040a284c50680810bb2360c50a807f10620b446cc8af30552147c06f88431a660a1c6d7868f1a8e17fc27d878f11820624713825f03a20d640dd8411076a119a06fc28701bd0626397891d1b0628540c98a4315b2056c6d080f510560cd43b3817901d5037e6548b93183205441fa82050a9a2c742ec8a0d142a01fc41882d115e60aa428f8837106a09d46cc80d51c2a01f46e18a131356255c2988d831a8e07d427d839d118234cc3c78189046a08c44f58789054e08741b886b701be166404c862704820ba401b84e70b4e0da435682810da1062627d8af31b86285404089ab12ae14c41038d991b06285412f84a51c4e07140c44207861222cc01b828b040d00de3e78036840f119423385990456104430c8746838b) (ReplayFast.packedGroup 6 0x3cc12085e90e91008e507848d037a13ec506895701ce03a402882df05b6046423783a3004606a4360408b8a62075c50b893d085a14c404580870a6e24ac3fd80af10a61efc22e87550c5d02be43183930911022e29880e701d20c9419382db10c60a8c46180a90cea209c3ac845c8087283c06a803305720a3c50784fb12ae284c0de848d0116034c1228a13091a06f46548b9307ea07042a68b1d00660a1c6a38a0f141a0d2415c8009183217641548471174e14c4615803506ce0fe46cc8dc318fe26ac37384b309060f7c4df89c7010e037c05a804311aa227c42a88a1142e384c16b8d3303fe11243e3878f041a0e543118ab311820b741c2891d1b420444415810307760f1c71e8767075618f4309841718ce24f411b833a808714c401982b9016a129446a8a17022e010c2eb844b02a5010e27d82b9141a255c2cc859b0f160afc148828b0fae103c07388a7015e0b7c021846e81bf06f41438a0f09f6255c2f587f5082222cc3cc8457076a0592045c0cd11aa285c069808a81ab0cdc06a883504ea155206ac337135600cc1438a0f09f614c450689570116098c1d7822d142e200422c830308562294331800100da1f542db8b270aa2215445988a9137a17ac06a85950b32242415f846501e209240ae40cd891a06f415c80830b120a4417080e681170acc04540c9942606f401982b9091a23547098dc3185600d45c983f5038215346548b1d050e0d9c1fc8d991a8e283c5068349001230642ec82a908e20e544608a1708921e3c31182dd123a04445d38c7f15b23684415810307760f1c71e83ab0c261834633801b05aa06ba019c287006500de08a815b019100ce06f8a15006e00cc50780cd01de04060b186e50dce11640df8831135627343ec89550f0a14c412d88ad03420a6406e82410126284c11280b9149d03be4e6883113561f643c282f10342051c41887d9139a068445682f112aa17f40808459012601ca06fc2870066283c5068037019b284c11287d912aa04ac50a8531135620c44e680cf02c606fc37286e706fa1c3422c878b016602d431687fd04b60684278840503d603341208001142e0f1404940cf942604ac298837f0f160bc412d80cd142e0db41458492819b0ee44bc80ce8197285c709844904c903261d58179078e38f40ab8142818b05d45988e150cae11241194037850e00da03fc9ab0f0a285c2fb81a300fe119406685650b0100de50a8033141e03145098123069a031450a8ca90066283c2ec8b9318fe284c6168ba70056032c0408dc318ce0a5c01b8c17083228540198a0f018a032c0408e151b8636646c18b9307ea30b40b080a101fa15346548b1d06ce07d41ce88c11a66351c3c789ab045a037c450889f142e1e1450982250a621c3412f80bd0ad2389c3ba818b03620324111864d09c60f3a01bce151b32360c5c983f502c2028407e854d163a0d9c0fa839d1182285469985d9142e31fc50984e500ee03bc6d086c901fe00dc090412381622bcc16582cf0832149a06fc0c5142a00cc5078a1301be02c457982cb059e04bc147874681bf0d3450a8033018a1e1406589ab0a620edc05e8c17010232a46e18ba70f0a285429883b709c226ac1c7860b0b2627cc11681ab0bb2255463f8c2d141e360c5c98c670bfa076c14b89790dce138c0bb87d502e603bc3fe89eb18821b2c2fc81f70abd02f633886830cfa17f4294880a81031e14304883f010206ac06680bd04d1032e1438149006631fc5078a1301be285c6338297142a03142fe8d991b0632a45c98c2d02c20fd4102854d163a2e9c2ec802b0a3e34cc347839d1b86385446082cd1a8e25543c781350246305c27280771b4203fc48e81011c4e290c32b80cb07fa158c2b484bb08b20d642a540cb81fe24745218d471a66360c50a8b93024a032406580370882182c3b3804902f218340e683c6826b285406989ab0f0a14c40ed85fd131a1b9c0b9412587ee0f3a080c1ab142606f42fe80d313561e14112853106de0a2c30084ed101e09c42b4881907fa03dc04c85290531037e0628a150356034c06680bd016e09a2066c5310e7903166548b93006630b45078a131b86360c50a8a0d18321e0463380cd01be2e9c17b85d9024a0a1c0198a0f1426283406f82f7183204040624125850e03be70a8a1702c20fd4102854d163a1464056851f18fe36640fa8077073a368446080ff01de048648e8174820311240198a0f1426037c2ec8ba719522e4c616816107ea08142a68b1d0f021464056851f18ce04ac1128c7f1b32370c6c18a1503ea01dc1ce8da101fe24741c080ef025a03d419a80eb0776040c5988e131c4e097c18e82030e52090c0df831281df366441586a91b5a36bc196860d112e20cc10740df825602c4579828f05961bda062cd991b0632a45c98033185a05841fa82050a9a2c745078a0d0f02306428c80ad0a3e34cc347839d0a7a284c633801f1b8624741c0844918fe2e9c17b85d906b601dc3068da1018a1aa408a812d0465033650a80d31b32360c6548b93006630b40b083f5040a153458e8a0f141a1e0460c8519015a147c699868f073a052417b83a91426319c143801f1b8624741c085d9174e31fc1ad860d00ee3684354812b044a0f0405a80b301be360c6cc8ca9142600cc6168a0f141a1e046338b93183231fc1ad860d1b86)))) (q (q (ReplayFast.packedGroup 6 0xcc143804308b20d2415c800909f60004506805300660a1c6a38a0f141a0d2415c8009195230642ec82a90f1e370c5c983f50382153458e8d8503ea0b7448e8c2b006a0d9c1fc8d990bfe0e047098a17089204445d3828f142631fc36d8b27116617ac05980c9003a0082029c275004602cc2f58411116624641f64051819620ac6d08077035e319c16a404d8bb22e9c60c8a0d1856283c63f8b93035e319c16a4047850e283c1a482b9001213ec14781bd091a19b433788d506f6242412285eb0fea10444598b2704b1008e01982871a8e283c5068349057200246548c190bb20aa43c78dc317260fd40e0854d163a36140fa82dd123a30ac01a836707f236642ff83811c26285c2248111174e0a3c63f80231425010e6e18033050e32a45c983f50382153458e80011b0a283c50683490572002460c85d9055207d416e891d185600d41b383f91b3217fc1c08ba718fe010c1228dc300660a1c6548b9307ea07042a68b1d000236145078a0d06920ae40048c190bb20aa40fa82dd123a30ac01a836707f236642ff83811c26285c2248111174e0a3c6a38c7f142634cc3c780228087032c4158da100ee06bc63382d48047032400e801700432b4c10680971b4220ac08183bb078e38f41d581b518ce006a000c53100662834509804313da27ac0108001109220d44bf80230066283c1a4828705720024148825504ea0a3c27d8957008e187c52684190115011e50784fb12ae08f425a82470456172c05987d68047284c20c802300660a1c6a38a0f141a0d2415c8009195230642ec82a914260084000883504ea285c699878f009a389c159880b127a10b422c823d1012212c4d58393008625fc423884913d627b427d853112ae014404380830a6e24ac531828b0fae229c08481c314121c8425289d503da0c42000c0210086008c4f589ed006628345098053000221541488a83142628346548b9307ea07042a68b1d00660a1c6a38a0f06920ae40048c190bb20aa423880430046008402989ed13d60004699878f05220954012842b00ba26ac2988dc312ae09d40238a0f00660fe46cc8c2b006a2e4c1fa81c10a9a32a458e8367071a34cc44f85d9174e31fc50989bf03d207fc70a820d11820fc416e891d02ea20ac6d0838518ce006a023c995037e25e4404861f0b1e2934145804701660d0412f8909114e03c445e872102ba07b404680bf06361ff4478816909d6043402c4047941e0d6420881f2800300cc507853112ae0a44023842b050e00040368b27116617ac059825f1212229c0788a0908ca09b431083ea808f00cc5078349050e0ae42988009052210ac12a89ab051e13ec4ab8275126a025450784fb0a6201bc50784fb0c3e011c0f781f115360fa2037c23d0c4e16fc0f88047081a01ba04ac995037e25e430f8a4d011701d404580b30bd610444598799022612a2045c28b085608ec3eb88a701e22824232826d0c421002037c2bf0b35014e0108043004627ac4f689ab141e28340198349057200246548c190bb20aa414384fb1a8e284c50b82b308b209a411e82751012187c13c8a191a6610b449e878f009a389c2488053113e215442882d70b0e01bc5078957137e2574100895880df26540df8051010e17343c8820107ce01bc3244053942e24f421689ab09f6255c023808a80a3284c2488287141a283c30f83490572002427d895701ce03a417082db125a0a8c14587d709d6229c4438053038501367098dc319522e4c1fa81c10a9a2c7401982871a8e283c50683490572002460c85d9055211c41fc8d99185600d41b3838d1182285c2248ba718fe193463380f505aa0cd40d783f301d5011e27d853107b626fc20685990f0626f429b88a9010e205407380a905b60a8a010c043004627ac4f689ab00660d2415c828f050e283c27d8531142628344ab82450dce20dc4ca83df0a460f6c043802104aa0174215823b004a014444f829101ce03a4192831f06420c8c0b781190cea08fc526824b0146106415f8241054a1dd425f841a804300cc1a482b9001214c401188370dce0f7c04389ab132a26fc291804313d627b46548b9307ea07042a68b1d050e351c5078a0d183217641548471174e30ac01a836707f236646e18c7f1c26008444f82d71a6607fc3e3878f041a0e543118ab311820b741c2891d1b420132010c3db1356283c27d89570522285c29880e701d20c9c16d87a710c600843df842d008d01462158255010e0f6c27d89570522039c07483270f4e218c0ce8046809b20ac0654047848204643694023808600cc1a482b9051e0a1c507800909f614c45098a0d12ae06f424680cd12f6235450b898301a626344f689eb0566008c50981bd0572123446a8a1712f6283c27d853112ae260c069898d13da27ac25983df010e025444f885510a20b5c0238a17141e255c497892700a200841a384b0808f039c07482df08de0e0c3eb84f3009a011c120822b03a6038c41487f909961dd4547845c812b14c4069898d07be021c2598983037a123446a8a1712f6283c27d8957015e02dc0538531141e255c497892700a21f040108a3f01c20252057c0e701d20c9c16f87a710c611bc01087bf070624a4120814b00a1008e22c8269047a09d4404861f04f22864216893d0116227c16b858f0b0e008c04385cd04020a2c3eb8561114e) (q (ReplayFast.packedGroup 6 0x1e146e183f91b32089463f812b00120c74341867f18ce389c38e841905160d5c222870d020a05543508a4d00ea015c454823714061e3c1c688c1005e149437387750d0d00be26287d5102e0464416802f0c9a03d419a80eb0776290c48e82dd03ea361429889ab0131015e4aa8b27102a047c38c8979024e1422029cc17145209bc3c7838d1182106414587d70a4e04142b486a118ce107400f891d02ea20ac6d08053115208dc2718097070a3614559853113560ff400b8099017219ec383405389f625545938815076a25e407d84cb09c6023c6c2809680a306ac1d9878512aa1d343f8845912f21494285404d871a0e543c782b1056a077c501404195660dda01fc31d1c4d001e01982871a8e34cc6548b9307ea30640a8854d163a28840508001141a319c04e8781003625541a48dc307f236640f0828f145202b400f878f123a0e34323829100ae0a4401982871a8e34cc6548b9307ea30640a8854d163a28841fc8d990142284c0008a0d18ce02743c0834903c228a4056878f071a370c00f891d0c8e0a3c00d804d063a389c062882b1b4210640198a0d085600041a4828f063a09541438d47172630640a88ca90f02078451480ad0f1e284c004812b044a1114386878b016600fc45888a906ae041402080f10d420e443358051000e27ac15989a912aa14c402989350cc61fa4542827512f207e41ed899480a3361429c8ad904962be201fc9a9050e351c5c98c1902a232a40008a0d0f0228a4056878f025625545098b270fc220543e7803f13da27ac07d80c300ee0e146c28ab30a62356c108828b053617c404c404d9a660a4450984191426370c0198287195200045068c671a8e2e4c1fa8c1902a2153458e8a210f020d240f08a29003e2474709844900360fe46cc80a1013a02b43c7838d0c8e044407a833501d60eec5218e270922042c065882b1b4226a427d800902562554112844504420bec29f8217010e14dc02688b3116208bc1ab805113d600541bb8ab3018610dc11b825d127a23fc02d83cd00cd015e50b8e15063a05d4713882b1486368432b80f5066a03ac1dd8e391c76245c0cd840908161f8c419837701862aca029c8cf127a2a82003c955126211ec37d86950d2e1a444a088c703f6103400383e4807f2294373803e802b0ac415a801d002a0772028c4fb0a6e2e4c60c8151195200045068781145202b43c78955126211ec37d8697128208dc20380c30ba22b941c2404d810e042c27d87e1102a1b741f087cf11ce23bc072869308ca276c083403f935213ec3518997021e03e44df89c70f221a5c29b87fb1045006e509801b00660a1c0d582b906920a3c4aa83b30086011c50b82910e99006e01982871a8e32a45c983f502922e9c50985d900c6153458e8a21014203f41b3828f037a25546e183f91b3200041128a0d18321e0409580090e1a0dfc139826f0166319c3c5878f008e007c1c68a171c260cfc48e844902220a4400d89ed13d626344c180191c4e02943a48a431b0a0eec1e38e3d0ece20ac6d08ad9012e357407d80c2803700cc1438d4717260004506878102922e9c50985d9183209bc3c78dc3195209cc1fa80630a9a2c745108c67003e24741478225037a1c3405980471c260fe46cc80a101fa0d9c1c6833f142e1124088829106fe1e2c095800912aa24c423d86fb0d2a1a5c34889410036284c0de828f0166011c50b89a909f605241128403149e0e0c04386dd002614dc203807b116224242ea85d1058210343d286890eba03dc531845d020e047424e401b9c4e02941cc8a431b0a0eec1e38e3d0ece20ac6d08ad9012e007403e4019942606f415c80b3008e285c4d4812b06920894085826b0706004c4848689003203dc0798319030a133c13f863913b500060008a0f0766006c14382ac803732a45c983f50382153458e8d33141e00042b68c2b007e305c28c80ad0a7a08142a1803307f2366463f8a131b860a1c1a482b91a8e1e3c1c681e1051e2e9c1a585d90356139401d82dd123a191c02883b30086011c0268e1502ea20ac6d0838518ce006a028c957142e0a443a6404d92ae0a443a64047837a235c4384043848a02cc063811e807f32a45c983f5038208142a68b1d1a66150c01983f91b3200043c28a0f0caa15b44ab8c2b1426370c14383490572351c0f08009144209840b884fb015a1e3c1c6804d04aa011c148874d126a3854341867911820e24021810d08320a2c0db86a1121204c4105815518ce293400f8075123a11940ba85970b3a20ac6c2803f0a56015c6d0404d92ae285c148874c80871084507402387760eac18340018066284c5078a0d0002002614385690bd6106445985630aca036a000c0090001008617881ca8013283c14388ad0fb213ec1cd4001985600d45c983f5038215346548b1d00660a1c1b383f91b3200046c285ff05720d246e18c19141a283c4ab8a1300120a3c2ec84fb055207d416e891d07020084023804d00ee368441580c51c4e097c145823b0bd61fd43a382451166104459384228043370c019828719522e4c1fa81c10a9a2c740008d85141e28341a482b9001230642ec82a903ea0b7448e8c2b006a0d9c1fc8d990bfe0e045d38c7f00a2283c50b82b300660a1c0218459000200844c588a51a662c9c01188b3016617aa010cd33142606f45078a170566) (ReplayFast.packedGroup 6 0xf2434485350306125405d83a1004d006617180930f6601cc0ec810d0a5614ec2e889db0b4a07f40f2843518ce0d2c1ad801b0542183c14f849902e9004e1d98020801b00040038101115a0bc412d8955006609541a48a13044a004c006810b05221064145877d099201c448484fd02820dcc344817f074a073c18282f4801b001c4e6809309e60032008c8ad052212dc0114009802a000c6e18d33142628341478011003234cc6a38ca9172630640a88c7f142600045068c670e3a00cc00a828f00220b542818069000e22b400182f104b617645d383f50142153404e8781139a370c1b280131b0a002401c868f00be0a7c150891d0c8e031418e8e26803338546a38ca9172630640a88c7f00022834633871d05aa140c3c780691442001c456825b0bb22e9c1fa80a10a9a02743c087d912aa273401983f9063a389c0ea809300120bdc01c803b07160a7c460891d018a0a846c2883103d606843f88072802b0a1c50b89a90032250c3e081a3001a284c0008019142e001c08d88ad0045003600387d912aa18244a1878505e222b400a800d048214ac4aa86090f0a26a40008a1305221064145809900e1008e095822508321df41ab820b09fa053406040199a66000c1438ca917260fd460c81510a9a2c746a38a21040a150c5098001141a319c3c08e13142e001c4e680331b8631fc14788ad00222e9c51485d904b60bc4056801306ca1e3c00482f70072361401d82a100be0a7c460891d0195004605880110c29003627880450ab624bc40e4003801a0a44001400d850e284c0008a0d02560034699801906da0d5a00cca170892384c5c98c1902a232a450981bd141a28bc51480010f0202b46a38033000e22b44aa825b0bb201a41fa82050a8608943868ba706fe1e2c633828f1b8631fc06782f1131a004c6c28009007207d402f82a1053e230448e811102060eec1e38e3d0ece389c1488018801b0a1c006401584f604fa006c955001a0a444b4400d9a66284c24681bd006600041128a0d0e1a02cc1478047142e26a42248e1307f2351c6548b931832054463f8c670e3a28bc16a850300d2001c12d85d907ea02842a6809d174e0dfc3c5832b0f0222b43ec89551b86033c1788d8503ea017c4608013185a002401c860f053e0a8424c83ef001a389c309810b013608bc00a829106d6206c06e80190bc6131c30540138566047a006c115142e384c22481e7004500266a38b93185a05846548c190a3202b43c78c7f14262e9c17b85d906b60e12003cd33000e00cc4aa8349000231fc0f08009001a004c0128c1700523854224894301020a4449a8969028227b44f5802b18ce0a5a015cd851b8600cc5c98ca9050e001c6168d4707ea05842a68b1d14420d240f08ba70002284c2ec800d18fe00ac3c7802f05ba24741fc8d99006a0d9c1c68381051e0894272801b1b4220ac062812d1c4e03d4085828b066a18d43a380eb079214fc1dd8a07007900a66338033050e351c6548b9307ea001c61681610a9a2c746998a2107f2366401a83670002284c1a481e1174e31fc2ec8009001a00ac3c7838d1b8623040128c1700260a5c272803b05ba24740ba882b1b4200a41c2403d85de0452017cc7f0c460b241f8402986b606940244025802600cc1438d4719522e4c1fa8007185a05842a68b1d1a6628841fc8d99006a0d9c0008a13069207845d38c7f0bb20024006802b0f1e0e343c28261051e25546e18781063a319c7138297003e24741c080c510563684148896913da27ac00d8d850a6226ac04080bd076e385444f8a430cae03d419a80eb077638e471d82ab0816245c11b87e309c6010200dcad900ee357400b8028802700cc1438d4719522e4c1fa8007185a05842a68b1d1a6628841fc8d99006a0d9c0008a13069207845d38c7f0bb20024006802b0f1e0e341308dc3142e384c03f8943135223046c286d50f8214bc16e891d019620ac6d08ad900ee0074108805505da0e7a006c0010bb200cc1a481e1174e0a3c1438d4719522e4c1fa8007185a05842a68b1d144200d41b38dc307f2366463f8a0d18320bdc3c0826f09b200ec633838d05ba00e448e8381074e368441580cb007e0312004cd3300120a44001ca13037a00cc143895512d225ec1478001044a27b44c6898313d6000c0be804703b202cc49680830bd609fc175827709961cec4e14003942600cc4aa8969131a067c0de897b0f0a00041a48225142e068c4a18609099207240a08357020a1a8428582f3007a078c00182ae8013284c24681bd00021764019834903c22e9c15c828f050e351c6548b9307ea001c61681610a9a2c74510803506ce370c1fc8d99044a31fc5068c1905ee1e041bf870d04de136401d8c6701660e3416e8039008e24741c083a7142e384c6d084491056044408183bb078e38f43b383ab1c4e06d41c180d308de004c1728909004a00340a28742800f00cc699801b000e0ecc3c286550ada0a1c4aa8d470572284c1a48dc307f23664000822518fe32a45c983f503c22e9c2ec81ab00c6010c050854d01fa2c741b38a2100a2285c70a829109ae25a41e8893513da014c699801b142600cc1438955000e0a444b489ed00a2285c1aa8655126a0f4426b8e151a8e32a45c983f5069207845d380010bb2018c2a68b1d1442028407e8367035613ec147819f0766))) (q (q (ReplayFast.packedGroup 5 0x13246cc84fb0d6222a4243872707ca002c5d38085044e16ac2e082670122076412085bb0ac1002e70a8d830bfe23045068c17107a15bc61581a7163a285c63f8a131a8e11340088019002e24740ba882b1b42319c0054009809e283c4af87e10f9e1f6c5068655051a00841478d331a8e305c41e856f1856069c3e48ca9163a2884044814f1b8624c44f684c91c2a285c26b83d10006360c00e8d9918fe13ec3588815090e03ec2ff88c100122e9c1998c671c4e1c740068afd031100260278a0f141a19544af84c91c2a284c0448c17107a15bc61581a70f9232a458e814f1b0617fc4608d33142e31fc6a3844d0022006400b891d02ea20ac6d08c670015000e6cc8a13009e283460b883d0ade30ac0d38c7f141e257c6a380030caa15b405582b907f2027c5d384fb0d62064440a87e1089a1f3c186834f029e0a34264877f0f92135c50b8e1513da34cc6e187111952084c07d8a2106c60064004878f1182007c025862305ba24740ba801306ee2acc2718c6715e9007e10c84d2803b0084509804f141e257c5068655142a0ae4032801d091a0a342648a170cde1f5a00ec28d142a0fe46cc8d85009e283460b883d0ade30ac0d38003141e15b4509809f174e1134186834f029e17fc63f801112be351c32a801d0f9234cc50b8e151952370c51088c118ce007c005891d002605d2010c04f096e283a00ec2910991006e1ae8427031d006663f8a131856283460b8011089a1b1200bcd830d1e1e3c6c18a150e5e03fc0688440802b283c32a895702e1004e6cc83f9159500461858c2b141e283460b856d089a2b12006cc17107a28340fa84471406007400b81870e39002e6a386c50f1e002a004cd4708e20022005c07715b2007400b803080030a34000400580ee2b6410d84e28007120400540019422000400189f1000a1b8c06b8584800700140008061001a283c0088349058a0a3c38f830905220a2c13e88b312aa1f64408872309fa00b45078a13044a05f40858a1700e2283406c80028023000400286bd14290036000800500c20b3414381490ace0c24187879702b2100c0b54005800200143028a0e8013351c1c68d330f1d001e46081328007284c112812b0ae20cac0de810b04d60f640c18137092a1a141df818c80030a1c000803306920782000c0330572000c0048955052225a44f589ed000e22b43be84fd0fb203743fe8a130832000400a81011b0a00cc6548b9307ea004460b8151040a34cc2a68b1d0a86351c2ec8c7f174e0aec51482d30d8a1e3c02f8dc3001a38544608013185a273411283f90032284c20c82550692089408582fb0a7e0cbc182813906e6) (ReplayFast.packedGroup 4 0x284c20c804f141e13ec0058a171352384c509895f000608540558701082210f40868007009e283c4af84fb01561c0400184110522285c4d48a130dc61b943ff8a2f0fa20b6418487d71166019439a817b0db1001e04480070f6a04a44d840078892283c0558a130e0234cc4af84fb0822126c52b843d052236646a38c2b174e0a3418587c90e9a24c40d38dc319521ffc3e88c1913d627b43eb8b1d05b21134361824500ca053c51083091b0622cc15e80ed1c4e001a005c003009e284c50b800f0016284c20c804f141e000c50980ab142e003c4ad8665145e0022005c0ab141e256c332895f09f6126c20c8410800f17fc0034009941e104445684fb12be1fd412886d88007013c5068015050e0a4450984191426013c5068c17107a15bc61581a718fe283c4af8d470caa15b405580211b32007400182cd091a13ec358828d099224c41e884d70f92285c70a8d3313da121c6e18ca9042602240a4801b06122c745d388b30f320d8c03583b5029e28842268011003203ec025866f009a005c3c78d831182247456c8c671b422bd441584e30d4e00da001c01d0042013c5068c17107a15bc61581a7141e02ac001828d0f9232a40448b1d029e0a3c00488b306120b3c4598a13141e1f246548dc3141a19544af893113da24d469984d707a2)) (q (ReplayFast.packedGroup 3 0x257c2a980068007284c0558005000606f43e8806a800b001420c8a12800f283c3cb81f2800b0014148804f141e0a343e44005809e000c5098a2f174e0c2c6548293040a30ac0d38b1d029e283c4af80ab0e020854104838900120a4414e89350cf23064226822b09f6126c3e887ff05b236640038c7f1a8e34cc1458a210f7201944968d8318ce09fc297871d073a01e43c78017001627ac4f68dc306121b0c48e88b30e6e0e0439a86d90e5a06543ca885d0c1600146d0882b02ea385409d88cd0c3a2624141400b941e257c4984009809e283c3028a13000628bc02780ab0006283c4af84fb0e02104424d8008800f) (ReplayFast.packedGroup 1 0x142200041438005059a2bcc146804f000602ac3fa800711660c22003ca0f0cc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808840400900000400000a000000004000000088028000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808840400900000400000a000000004000000088028000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808840400900000400000a000000004000000088028000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 75, 77, 87, 91, 122, 157, 159, 182, 204, 207, 218, 226, 231, 235, 243] 0x808840400900000400000a000000004000000088028000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j15.mp hpred)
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
