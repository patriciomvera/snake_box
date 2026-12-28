import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15e6b5568)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba36c6685d)) (.fork (leaf 0x17a2744a81d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be33c6588f)) (.fork (leaf 0x19226444809) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63d4798e3)) (.fork (leaf 0x17e2c45788f) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x15687c)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da39452865)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3646a855)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ea2d452895) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f8ee)) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1b435865) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846c8a1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c2344668c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1dc33837) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23a473869)) (.fork (leaf 0x1d22a452889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c23646b899)) (.fork (leaf 0x1b62744d893) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd219431825) (leaf 0x4f01e)) (.fork (leaf 0x1f22e45b899) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1656c3298)) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a432829) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17e2844f81f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x19a2744888d) (leaf 0x122814))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1e638c698b3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x63e)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d432835) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3646b897)) (.fork (leaf 0x1422644b889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce19431843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1528f4)) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1c22844e891) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x13625c49883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762dc59833) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc2f83f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1da2f4568ab) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63746d85b)) (.fork (leaf 0x1422744d895) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12222408809)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(finish h)⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x161ebc296)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c32849) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e31c4784f)) (.fork (leaf 0x1962ac45883) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63dc79873)) (.fork (leaf 0x1de2fc578ab) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x18ff1862e)) (leaf 0x1b232463889)) (.fork (leaf 0xf21d439835) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239c71867)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722dc4b837) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x173ee02a0)) (leaf 0x1c631461883)) (.fork (leaf 0xda1942682d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1822844f899) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469853)) (.fork (leaf 0x16228448889) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762d459893) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3346284d)) (.fork (leaf 0x102a03) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e2b45582b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c23646a899)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x2402803004003004)) (.fork (leaf 0x1101b9) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1696cb29a)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e25c4781f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x19e2444788b) (leaf 0x123816))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc56831) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a23346584d)) (.fork (leaf 0xf21dc39867) (leaf 0x11a804))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1b22e44c889) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023e460881)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1548f8)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021c437869) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1c629451883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e634c49853)) (.fork (leaf 0x16a2744a893) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x10d1b3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c6388f)) (.fork (leaf 0x18628c41803) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1de33c5786f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x17a2844e895) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13a2540e815)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14b8e6)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23746689d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e32c4784f)) (.fork (leaf 0x19623445883) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1de2c45782f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15787e)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1aa3144a855)) (.fork (leaf 0x16e2644b893) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x150870)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43584d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4e891) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1a224447889) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da374688cd)) (.fork (leaf 0x1021e43b859) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23646b899)) (.fork (leaf 0x17627c4d893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x7506a)) (.fork (leaf 0x1722d454839) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14d8ea)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xde1b43582b) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1be27c4d897) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a233c668c9)) (.fork (leaf 0x19a2744680d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xea15429815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc568a9) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1942a835) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1722644a889) (leaf 0x129822))) (.fork (.fork (leaf 0xd619431823) (leaf 0x2023fc70881)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1538f6)) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ca38c52865)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c69893)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12681c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de344678cb)) (.fork (leaf 0x14622c41803) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1de39c678af)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13a26c4681d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x14c868)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17e2844f897) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de33c4784f)) (.fork (leaf 0x15a2744688b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17e2bc4782f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2b9)) (leaf 0x1d232462889)) (.fork (leaf 0xea1cc32835) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c71867)) (.fork (leaf 0x1171a5) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x110a1f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x176ee65ca)) (leaf 0x1c632c61883)) (.fork (leaf 0xfe1bc35867) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d239471865)) (.fork (leaf 0x1822844e899) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6354698c3)) (.fork (leaf 0x12e25449883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10f1f5)) (.fork (leaf 0x1e62d459893) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3344684d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1da3945686d)) (.fork (leaf 0x1762bc5588b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b23544c859)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11620c05803)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(start h 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 56 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16bed029c)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x116a2b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c234467891)) (.fork (leaf 0x15e27c4788b) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c457891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da374668cb)) (.fork (leaf 0xfe1dc39837) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1722a453889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x5)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1558fa)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239452865)) (.fork (leaf 0x1c62ac51883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1aa2744c895) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2cc52895) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c4784f)) (.fork (leaf 0x13224444809) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15eeb656a)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ba2744681d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6588f)) (.fork (leaf 0x11e23445883) (leaf 0x120810))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1de2c45788f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1887092ac)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea39462865)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea35462895)) (.fork (leaf 0x115195) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ea2d452835) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x16fed829e)) (leaf 0x2023045c8a1)) (.fork (leaf 0xda1ac3282d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e639c728e3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c234466891)) (.fork (leaf 0x14224447889) (leaf 0x124818))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c456891) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a23346288d)) (.fork (leaf 0x106a0b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239c54869)) (.fork (leaf 0x1d22c454889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1b62744d88b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x6a054)) (.fork (leaf 0x1f22e45b839) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 49 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 61 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x165ec4298)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1e638c59873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1d432835) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee35c63897)) (.fork (leaf 0x1b22644b889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17aeee2a4)) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1822844e821) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b635c69853)) (.fork (leaf 0x16626c49883) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e62dc59893) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x20220438841) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2c4568a5) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6585b)) (.fork (leaf 0x17a2744d895) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x15222414809)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1626bd296)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a433865) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14227c4d897) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de37c6784f)) (.fork (leaf 0x15a2444688b) (leaf 0x121892))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2b5)) (leaf 0x1a232462889)) (.fork (leaf 0xfa1d439835) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de39c71867)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2cc53897) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1518f2)) (leaf 0x1a631c61883)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1822844f891) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1a22c448889) (leaf 0x12589a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e62d4598a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da3746684d)) (.fork (leaf 0x1021f43683d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762b45588b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b235464859)) (.fork (leaf 0x1b627c4d81b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(start h 2 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14e86c)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1be27c4781f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da334658c5)) (.fork (leaf 0xf21dc33837) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1d239c72869)) (.fork (leaf 0x15229c52889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x2023c460881)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x181efc2a8)) (leaf 0x1aa33462845)) (.fork (leaf 0xea1cc29833) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x16629c51883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1111b3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be3446788f)) (.fork (leaf 0x110a1f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023c4768e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1422744a81d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762ac4d83b) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1616bb296)) (leaf 0x1822f45689d)) (.fork (leaf 0xe21a433865) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba3546689d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be33c6384f)) (.fork (leaf 0x19623c45883) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18bf102ae)) (leaf 0x19231c62889)) (.fork (leaf 0xf21d439865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16e27c4c897) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2e45b897) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x172ede2a0)) (leaf 0x19631461883)) (.fork (leaf 0xda1ac2682d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e6394718a3)) (.fork (leaf 0x1c22844f89d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x16224446889) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3446684d)) (.fork (leaf 0x1021e43a869) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1d239454869)) (.fork (leaf 0x1762bc568ab) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1b235c4c859)) (.fork (leaf 0x17627c4d88b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x2102202402803004)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 62 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x168eca29a)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e26c4781f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e2344678cd)) (.fork (leaf 0x13e2444788b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc56891) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e2bc53827) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1722844c889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2023f470881)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e6f52a6)) (leaf 0x1ca334648c5)) (.fork (leaf 0x10616f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x14e29451883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c698c3)) (.fork (leaf 0x16a2644a893) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c6584f)) (.fork (leaf 0x14624c41803) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1de39c5786f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ba2744d81d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762cc5583b) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x164ec2298)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21c434865) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1be2844f88f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x19a2b44688b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2bd)) (leaf 0x1d234464889)) (.fork (leaf 0xea1cc2a835) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e29c4b837) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1776e75cc)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1ac3382f) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da394718c5)) (.fork (leaf 0x1422744c821) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635469853)) (.fork (leaf 0x16625449883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762dc59893) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021fc3b83f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da3345686d)) (.fork (leaf 0x15e2ac4582b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba36c6985b)) (.fork (leaf 0x10d19b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14620c11803)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(start h 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 56 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16ced229c)) (leaf 0x118a2f)) (.fork (leaf 0xe21b43584d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023846f8a1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234467851)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622bc48831) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ee1dc39867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622a452889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2744d81b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x7)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1857032aa)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61cc31833) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3b472865)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235462855)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1722d452835) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e32c6388f)) (.fork (leaf 0x19224444809) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1de2c4578a7) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2544681d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 60 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15eeb6294)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ba2744a81d) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1922a444809) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63d479873)) (.fork (leaf 0x1de2fc588af) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1568fc)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea394628a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3746a855)) (.fork (leaf 0x10e195) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023e4748d9)) (.fork (leaf 0x16a2944a835) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x16f6d729e)) (leaf 0x2023045c8b1)) (.fork (leaf 0xda1ac3284d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e2344668c9)) (.fork (leaf 0x12223c46889) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c456891) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da344668c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d239c64869)) (.fork (leaf 0x1722c454889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23646b859)) (.fork (leaf 0x1762744d88b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xea19431845) (leaf 0x5b036)) (.fork (leaf 0x1722dc4c839) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 49 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1656c3584)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21e434865) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1be2844f81f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19a2b44888d) (leaf 0x122894))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1e638c69873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e334658c3)) (.fork (leaf 0xfa1d432855) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c69897)) (.fork (leaf 0x1722644b889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a6ed2a4)) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea39471865)) (.fork (leaf 0x14227448821) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x16625c49883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1da2b45588d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ba2844e89b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1322240c809)) (.fork (leaf 0x17e2ec5589b) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x161ebc576)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219c32829) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3746689d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c6788f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x121812))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1de2bc5588f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2b3)) (leaf 0x1d232463889)) (.fork (leaf 0xfa1d439865) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16e27c4b893) (leaf 0x128820))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2dc59897) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x151872)) (leaf 0x19631c61883)) (.fork (leaf 0xe21bc35867) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c51863)) (.fork (leaf 0x1c22844f899) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b6354698c3)) (.fork (leaf 0x1a228448889) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x19a3144684d)) (.fork (leaf 0x1021f43a86d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762b4558a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x17627c4d81b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xda19422825) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2f45d89b) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1696cb594)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xda19426845))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x123896))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822c4578a9) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21dc39837) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728a9)) (.fork (leaf 0x1101a7) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023c470881)) (.fork (leaf 0x1722dc5a899) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1816fb2a8)) (leaf 0x1ca354668c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15629c51883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1aa2744a893) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10f1b3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c6384f)) (.fork (leaf 0x10ea1b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ba2844e895) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xea1541a815)) (.fork (leaf 0x1f62ec5589b) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x160eba296)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be33c6388f)) (.fork (leaf 0x13623c45883) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2bc558a7) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1578fe)) (leaf 0x1ae33c63847)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ae2644b893) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722dc59897) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1508f0)) (leaf 0x18e31461883)) (.fork (leaf 0xfa1b43582d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x1822844f89d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0x14224446889) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2d459893) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1021e43b839) (leaf 0xba56d236))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1d239464869)) (.fork (leaf 0x15e2b4558a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23646b859)) (.fork (leaf 0x1b627c4d893) (leaf 0x12b826))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x79072)) (.fork (leaf 0x1722d44c839) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 50 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1686c929a)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1ac3182b) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13e26c4b81f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c2344678cd)) (.fork (leaf 0x19a2b44680d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822c4578ad) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b63346588b)) (.fork (leaf 0x1ea1d432855) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1b22644a889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x2023fc60881)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17def42a6)) (leaf 0x1aa334648c5)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x10e1a1) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e635c69853)) (.fork (leaf 0x13a2644a893) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c6588f)) (.fork (leaf 0x18622c41803) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1de39c6786f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1b634c6585b)) (.fork (leaf 0x17a2744d81d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14c8e8)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a433829) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14227c4b81f) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x19a2744688b) (leaf 0xce595242))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2bb)) (leaf 0x1b234464889)) (.fork (leaf 0x1ea1d439865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be3646b897)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1776e72a2)) (leaf 0x1c634c61883)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1c22844e899) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635469893)) (.fork (leaf 0x13625449883) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1161f5)) (.fork (leaf 0x1762dc598a3) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021fc3b85f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762bc5582b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be3746d85b)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12c828))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12620c09803)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 56 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16c6d129c)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21b435865) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023846f8d9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234467851)) (.fork (leaf 0x19e27c4788b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e22c457891) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3346588d)) (.fork (leaf 0xee1cc33837) (leaf 0xb6565234))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a473869)) (.fork (leaf 0x1d22a453889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1b235c6a899)) (.fork (leaf 0x1b627c4e89b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x85)) (.fork (leaf 0x1822e45b899) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x184f022aa)) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1c62cc51883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235462895)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c658c7)) (.fork (leaf 0x15224444809) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622bc5388f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17a2844e81d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 60 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14b866)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23746a89d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de33c6584f)) (.fork (leaf 0x13623445883) (leaf 0x120890))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622bc4782f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x188f0a2ac)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ca31452865)) (.fork (leaf 0x15a29451825) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea35462855)) (.fork (leaf 0x13e2644b893) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ea2d44a835) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1706d929e)) (leaf 0x202304588a1)) (.fork (leaf 0x1da1b435865) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ce394718c3)) (.fork (leaf 0x14227c4e899) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e234466891)) (.fork (leaf 0x16224447889) (leaf 0x124898))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a23346284d)) (.fork (leaf 0x1021e43b869) (leaf 0xb956b236))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d22e454889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b235c64859)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x73066)) (.fork (leaf 0x1822e45a8a9) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x165ec4586)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21a432829) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be36c6789f)) (.fork (leaf 0x17e27c4d897) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x15a2744680d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e634c59873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1d42a835) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1422644a889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x153876)) (leaf 0x19a31461845)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1c22844e821) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1a626c49883) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62dc59833) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x12622c41803) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2c4568a5) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13a26c4a81d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x19222424809)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1626bd578)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d21c434867) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14227c4b88f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c4784f)) (.fork (leaf 0x19a2444688b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15e29c4782f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2b7)) (leaf 0x1b232462889)) (.fork (leaf 0xea1cc32855) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x10f1a5) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2cc53837) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x176ee62a2)) (leaf 0x1a632c61883)) (.fork (leaf 0xe21bc3582f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1181e3)) (.fork (leaf 0x1c22844f891) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635469893)) (.fork (leaf 0x340580a012223846010) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16a2cc51833) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3344684d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc558a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23646a899)) (.fork (leaf 0x1b62ec4d893) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2ec5983b) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(start h 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 56 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e8ec)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c64851)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc54831) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1dc39867) (leaf 0xb5563234))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1622a453889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x20238460881)) (.fork (leaf 0x1722dc5a839) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x15587a)) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61d439853) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239462865)) (.fork (leaf 0x1c629c51883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba3646a855)) (.fork (leaf 0x16a2744c895) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722d459835) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3446784f)) (.fork (leaf 0x112a23) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622bc558a7) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1c23746d89d)) (.fork (leaf 0x1422744681d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62ec5583b) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(conC h 8 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1616bb574)) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21a433865) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba3546685d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de33c6384f)) (.fork (leaf 0x19626c45883) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63dc798b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x18c7112ae)) (leaf 0x1a232463889)) (.fork (leaf 0xf21d439855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a2a452825) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722dc53897) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1736df2a0)) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b43284d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e639c718c3)) (.fork (leaf 0x14227c4e821) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x1a224446889) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762d4598a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a23344684d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15e2b45588b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x610a212422843084)) (.fork (leaf 0x3703e0600b916c2d04c038) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 62 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 92 [91, 90, 96, 76, 124, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x168eca592)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be35c6785f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x15e2444788b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ea1d42a835) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1b22844c889) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023e470881)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x154878)) (leaf 0x19a32462845)) (.fork (leaf 0x1021c43786d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3a472865)) (.fork (leaf 0x16629451883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e636c69893)) (.fork (leaf 0x1aa2644a893) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3643c85d0b61682cc51032) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be344678c7)) (.fork (leaf 0x18624c41803) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1422744a88d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 121, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x164ec2582)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21a432849) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14227c4781f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x15a2744888d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2bf)) (leaf 0x1d236464889)) (.fork (leaf 0xf21d432855) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b235c63897)) (.fork (leaf 0x13225c4a889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x152874)) (leaf 0x19a324628c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da39471865)) (.fork (leaf 0x1822844e891) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1a625449883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3785f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2c4568ab) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c6585b)) (.fork (leaf 0x11219b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x18620c21803)) (.fork (leaf 0x17e2ec5989b) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(start h 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f86e)) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21b43582d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023846c8d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1a233c48851)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3346584d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11b806))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722a452889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1762744d893) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x87)) (.fork (leaf 0x1722dc54839) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x185703604)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da39462865)) (.fork (leaf 0x15a2a4528a3) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a895)) (.fork (leaf 0x1aa2744a815) (leaf 0x12789e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea2e45a895) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c678cb)) (.fork (leaf 0x15226444809) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622bc5382f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ba2f44e895) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 60 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f5a235c4bf16f62f0a18cc31906360ada234cb6311022af455044678d4e294433e40ff8e4a31d438f40fd81fa03fc160442b98561e22210cbc30422304c106441f86ea106e187830b056d106618a8313056d105e84890a086630cc476b440b86623b52204c3311da5101e1988ed0880b0cc476742e185c2379a201c2e11bc910061708de287ff0b846f043f785c2377a17cc2f91bb10fae17c8dd487af0be46e943d585f237421e8c2f91b9d0bf617e8db4879f0bf46d943cd85fa36c21e5c2fd1b5d0f2617e8dac878b002c6d243c3864e353a1dcc3271a990ede1938d4a87330c9c6a44397860634a2184c3091a310e561848d16863f0c7c685432b863e342217dccfb06560bec6764385865633a21bdcbbb0b0102165de808481072ef40414077977201da1bbcb6b11122a7a1bac36906b10dc63928c5d0e450d3e350872286971ca434586f0868b21b455888a0866703d45e043319d96000476643298f5e1ec43d987b5058a25144a38bd686432f0c14886ab0f450c1e3788c530ddd0c166908d2300eb01d45e242fd9b520b3c6d542f99b96373435742e79b6e30346dc42e39bd21b446f542e19bb60b4c6ee40e59b2a364c6038d6881bb35f406e8d7e8017002c6c78d7d1afe047c0058325064e363c0728d3f1a9e358400583270606363c0728d911aea35dc6b48d5d1a9a0cc469d411f9aa630146aa40e59afe35f46988bf71a65002e19980e5064e35441928d43064234bc1848d1f023e0b8c17382f905fa0b84005909f213a32ba005c00b19790b861708cca85fb0c1466a42f985fa338a173c2f919e50b8e1718d02823f0c1c68840e5864e0c941818309063e35946b38d531aaa353c69f8d411a6234cc6958d191a16039417d82e719d633b46738cdb023e3362072ccfb19ea33dc072832886670c9c19283031af235ec6b4832f1ac2353c6a083319a5234845f88d22865f35a46a98bff1aa90cae1958cd7058e3362195c2e719b50ca63128bc0864f35141688d46864b0c0c1908d2c86070c94193830305f60b9c67e8cff19ee33ac6768ce719b6047466c4327863e3432192c3091a350c86190831f060e343a190c3091a390c7e68280031a0d0c2668982cd1a290c1e17183031a010b8e17c82e319e10be617e82f919c10bf618282fd19a50c161828307213a426c6564307801632ea182c2e119910c0e17182fb19dd0b8e17c82e319bd0be617e82f919a10bf617e8303213642646554303801632e217ec2e1198d0bee17182e719b90b8e17c82e3199d0be617c82fb2132425c65442fb801632da17cc2e119890b9e1718ccd05ce0be484a909319490be60058cb285cf0b8466042e385c60b9c84b9095194d0b9e0058cb485c7330c170cbbd197d002e5dc8cb080130024628800a85bb0024627800a85b70024626800a85af0024625800a85ab002461f800a800f0024617800a800b00145f3800685a700145f2800685a300145f18006800700145f08006800300045ef8002859f00045ee8002859b00045ed8002858f00045ec8002858b2efc5dd8bd285832ef45dc8bd0857f2eec5df8bce856f2ee45de8bcc856b002c5db8008855b002c5d980088553002c5d78008854b002c5d680088547002c5d5800885432e1c005429f970a002a14dcb8300150a665bf800a852f2df4005428195ee002a13eca41001509d651f800a84db28f40054265913e001a121c89d000d08f644d8006846f22640034227912e001a112c895000d08864498006843f22440034213911e001a104c88d000d081642d800284072154001420190a6000a0ffc851000507f6427800283f7213400141f99096000a0fbc847001507d6422800a83e71b1c00341ef8d8a001a0f6c6c3000d07ae360800683d31afc00341d38d7a001a0e7c6bb000d073635c800683931adc00341c78d6a001a0e1c677000506fe3398002837b19c400141bb8cde000a0dbc66d000506ce2d88006831316bc00341878b5a001a0c2c5ab000d060e2d480068303169c003417f8b4a001a0bdc5a3000d05e62d0800682eb167c003416f8ace000a0b4c563000505962b0800282a3157c001414f8aba000a0a6c5590005052e2aa80068293154c00341478aa2001a0a2c54f000d050e2a5800682831524003413f8a8e001a09ec545000d04c62a18006825f144400141238a1a000a08fc5070005047628280028233001c2818004822f001c2808004822b001c27f8004821b001c27e8004820b001c27d800481e7001c27c800481db000c278800081a7000c277800081a3000c2768000819b000c27580008193000c2748000818b0024272800a81631384004409f89b6002204cc4c90011025e2378008812b0e5c0044093872a0022048c29b0011023e14c8008811b0a5c004408b82a20012044c14d000901ee0a5800480e70524002406d828e0012032c145000901860a1800480bf045c000405d8132001202dc0970009016604a800480af02440024055811a0012029c08b00090146044800480830184000403f80b6001201ec059000900ae02b8004805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17a651785ff072217a41258c23049d17be16284771146217c47045e993fe1b342d486ec8bcf1ca433f86f28bc71b3440c855d8e561c8a298c54311122dac298855c8bbb1cac3978bd6881b0b5c2064473a032105480d440d8876103422984728b671c0438786ec8b63417c25590608b5f2bc421645ad924a317449145a98e5e1cac5048a1514262f141ac8515062216044d689c917ae2e4c41685a795de2e9a2bcc889134d153647888fd11bd0c8e46e8c9311b5021e4e48bd6810b41bc16d9070810722a44b6885f10b901e638e86df0e3501de5e18b6f0a9a26b42638578803300bc03a80831782166c0da85a7006a006c0148027001a152c2b18317102a09340c78bc3010a20dc043801900f201dc2d483228b571aac54f45a99782289c29f857c8b4f00bc01a8027004a00a401584da8afb15f45e04565978615845b78564838f071c0e486e88b4b1a942b045a3978214fc2bd45a18ed61da415f459f88f22ca22cecb6d0b0f1aac3d0456192d215822c0c72f0e52145426382c4836b020c5e08a370b3600a4013853f0af606d441d857c8aff24b456888de8afb18e4634863a8af72f0441585b90c710a5e5e1855b0f420a5c5b48bd68af315cc26287a7039a15d60d982c48ae71d943b182be8acb1e844d387650ec6220c15f4563900616e4304408381062f2226cc5c10c1113460dd81b70f5509b620a850e810709b4040802f00ea00cc01580350006006c0148025004e0b1c00684d104da02042b18bc30aca039c352808289a32f2c2aa850d09a2009c017850d00ea00c401a8029058e039c27781b489a313645fa8bc309a21354452855911ba182430385c10d4a1a7c15f852d03fa07e42b7ca1f135d13be51788030c120e342774511834e092a277c4ef036e1b342df85110dd914364ff850c81072f0c01780750036009c163800d01062dbc043801900f201dc19184f1143e25842a682be86470d5c191835a8acf06dc3754565805e01d401580350052009401384db005209b40408075004e157c0da4563805e01d40158035005200940138bf509b600a41368bf5004e020403a855f0369136e2a584d989b6200c26c456192ce0afa2afca2f058e003426f855d8d4e2dac44482bf12ce269a288c6fd0df6144415f450391be140c2a2455b97861eac64187a28ab320540cd824c8aab2b741d2842e8aa7061c0f482c48aa31c6c63c871c8a9f24ac4968bd68a932f0c5b68ae90f421d943b18479057e221454f44db849e0ccc237c815062f1824634860684db15245e184db010200bc03a8035003600a4013800d0106021c00c807900ee2fcc18b854909b62f0c5b7802f00ea02040158035000600a401382c7036a03a40738835098a1e8c3b28763033a0afc1268967102a152c3048607030e07d42a6826d0cd219ac27985dd143e176a18bcbcb033606d412680e7106a0a2c40a854b09a2182430385c1143e2f2c5e18003058e11bc1d8848709062dec18b87a3098e15340c382c5057e1ca4365837088df0b1c5bb888915d2269c54f896508dd153644189a68a9728544ff835a836b092c0da824e8a932fd426d8029004e063c1254255902a09520c4c1890589151e2a286830d160afc16288a910be23722a2c6eb18f21ba22a1cae911122dac27c853192d2269a26dc4db1786208c01780750102006c0068083010e006403c807717e613845e5830d1786208c2708bcb074a13845e58bc30912120c5bd87610f4113862708bc289b700bc01a8075100600ac013802501022fd426c839309ca00a4269853100621b340178803006a1bb4394807509aa000c01382c7001a137c26d453197960ec425d84fa8a5b062423b82c5044e236a28acb5f16ce2f5a288c8a31106246a287c3df186a0f82269cadd09a6311c21744fb9796065427d450d942a2f1418683588a17089c1624509935e326c4d444db95d222245b5847909b62aac4d48607031213f613282c489b7222426d44e5805e00d40188027004a00ac40184d9071a0e4c163850509ca222426a880309b6182430385bf15d213e45e588890d9a1bb439484dd0a12228c15f81bd153e06545bc84fc8a132f2c444892508ee062424f89a9063a2de40ca84808a0f2474649891a8a0b00c43668803006a1bac272cadd09c9135640184d48a0707a423b44d395ba134a280cc7109ff1a1415f88a310ca237227ecbcb09ba13ee24c848689f311e41bb44f192de1d942e0856889df1bac37b86e889a301d41ab830d00ee020c03c84d1010d13b65e1875f09d72db43d044e992da0afa273c75f179513965748029179213742174081810216745e144e18ebe131226fc9690b7e1dac2b444dd874a0eac1bb8bca89b728545e2847506b1136626a833306b616e450a860889ab27fc2e3860889a70e7421944cf858a11dc43e8922899b0f6c1f1807b08220b0222fc45d08be1c6a265c5230e5a1bca264c9c10589131e4d3821f135913165e18b6f0f41130e16787550d0619f225fc2610336094225ec6a70e3509560c78254895f221c4d3449f935e32444d6449b8d96119a24acb8b16822b6c5cf449380122e445728b65174d12465e58b3b16ba11ea23fc91f191e248a23dcbcb166232745964479949e294415f4477925e24a4162447586220c344d3847196d62f2a237c205057e294c5288bcb092e120a236ca171442) (ReplayFast.packedGroup 6 0x141c179842c8a6314c42ca85588b372f0414280fa852f00c40178035000600a401382c7001a200c366859b1466158c2f4882b0b7228245098611178a192c3238311052e156426981d30dda0b14397887d0a2a26c44e28bd700122e4c2d3459b8056009c012801917820a1407d45878d0e0f72269c4d3179115be0bc82c48ab314c4574888916d611e427c8aa90d4e1a842b089b109fb05fc27e4555850614422a3c887153d140e80c901b15862b1416244e58c9a290a26fc88916d6139214bc59509bd07c65e0829301f506c607d8bc081d7200c2ac40779446127a00cc077006200a40158027004a00bc01a8675003203ac0198003058e06c403b80eb006200cc01a802f0052009c0f886b3004e009401580eb01ea14fc014803300620b1c017803500ee07c45e484d30cea152c14b8bcb0cea18c428186750c4614c2281c5470b450a5e3198bf5051228b42be41b1978606c43598bc91796134c2c3854883632f0c33a854b01d218cc41a8bc5010222942aa854b178a020445288df125615fc5e180e90c6620d433a81b1101a2054409824d033a0a5c34f84770306154c3d341b18cea2f0c0748633106a152c191854503622f1404088a511be140c2ad86350d3e15e423b856b057e25b40fc856e8aab2f2c2ac85030aa9161e4188835066515565e186ab16ee1e8a2a9cb6116d2153a281c1830a0515262a48bc281eb2f045fa80f48a8f289c0408bc489b72cb46428b3283e303a433a863317ea2f0429f8a2d051215f20d8c54b0aee2f142a3808081d3152c40186cd03a62f142c3808186b630ec1ab4077804e0094014802f006a00ac07584db0a961a5c0f88bc3106a19d41638077179215542698549179501de0138025005200bc01a802b01d6136c2a5869703e22f0c41a859b005200ac0138025005e00d4163800301d61a5c2a584db03e22f0c41a808101d215645e5807681d3009c0128029005e00d40158033006203ac26d80e90102152c34b81f100060b1c35681b1004e0094014802f006a00ac019803101d6136c2a2854b0c0e0204191869703e22f0c41a8003058e003434c88a509e2237c49485530ab61a9434f82bf0a5a07f40fc856e836319e40d88bc88cf319e45e2459b9782166c29f8a2d0af91ace2aa8bc88a931aac2a446758102166c5e0446f9ec23dda03bc67500ed06c630485c1178620d4303832303621a9434f82bf0a5a07f40fc856e836315141d28bc5092e181c45288df1252154c5e187ab0f4606c45bd848683e32fd40f88bc108de0932358cfd705aa3f62356cbcb004e0094014802f006a00ac019803101d6136c5e08bf5000602045e182910a96181c2a28699114a237c49485530ab61aaa337d06b0cdd1a661ad835718762f1234bc027005e00d407584d506ae0d6c61d8bc48d2b30f424346818f562f0a33dc3a5090519e618683568cef21fc1624675943e0d5c1ad8c3b178901de03b867392c225ac1ab46718c5e18ec5524085810a41d2337c08520e517f62fe8bc48cdb2abc5568bd68cd716ec30546698d961a9c261465797222e9a32acb6516ba2f5a329c6fb0e1a1bca328c831105620ec2888bc28c5718ac31f45f18afa17c431b463b846e090c46d46378df61c3437645478ae2151a31ac12d036e156c0c781e50952076a319c24f1846092a318c8030b72182a317c2090426236a316c5a30c3e20c441d8bc3031e092a315cc590c8118a65b686a3153d17c62f285f10c7d18861ce842c83a71bb40e986ea8c3b2a846518aa48af306142bc45a983da07a437445798b520b122b2cbc30aca1d8c26241b596d615e2075c1b501d6166c5198029004e187441d853f0af9187e51b853f0af916762ce8bc28c3b28cc075859b0b46093c611824a8c2716d42b4460183de07ac37445f5942a27fc1ac45e989aa158c50a83588abf14342b18559062d13962b089a6836b00c401980350052009c0018bc10102039c0da84e51792142e5e5850d0a16066c125450b9796155440186cd0a8a1bb40e98a2f0646142c2af45a98a1608f446d45878b8e229430588df030211da0a8c56b02a20b1443e89ae8abf2f2c44483a50a8514163a7867c89df127424244e5836a2f040738081179200d40198027005e2f2c018850d0052155400182c7071a13941d88505145e200c36684ef0c12181c2a286ed0b7e074c296854310fa220c2a982bf0376157c5e188230f5514160cd824a89cb009c01a80310a1a00a42aa8a2f15d222242838587111228bc0188033005e00d400182c710061b3427784e50a0a181c3768bc303a62ddc29689a88b0f14441258559178606c42d9845e8abf2f2c25d84fa8a872f2c4d789a9063a11ac2408c250911117e5bb8586836b00f40188029005e009c01a8bc10102039c0da8033007e0b1c22f8bc9145e14c400184d30bd217d41258c23049d117e5e48bc10102039c01480270c0228bc0188033005e00d4014802700060b1c40184d50d9a157c2a1839109a6151437681d30b52182430387e90a5a14241ce842d0a9a117a300c24b1846093a2ffcb6b093e131c0c282c48bfb0cec61a833c8beb28bc29884d30646000c40186cd0a8a1bb40e9850b0a1221f444182c50b4206042bb856b0c162f1427f82bf025a06dc1ce840d09520af41c88389085e0f74220840f17aa1fa412c84c5031e0762285c1850a15))) (q (q (ReplayFast.packedGroup 6 0x11dc162885f11c500ce4e689c7058900c62548336805f1f045eb402b90fe1874014cab7157a2f5a013c1830ab605d40bc8606803300645e58bc5093a066c5e483a5061a120a00cc02902a22f2400c839d0b5d0066012803d02a2009c0148bc90056006401f853f00622f0c418802f0e521a7c38e845d0c5900be01380250056006401e803f02a214fc014803309a600c45e18831005e152c01a8003012601e42f28bc50102289c452862303cd01e60188bc3005200bc0138025000600d4019803d0056006401f815109a6024c4018815049a1d9c2a58bc9058e00340b78621064614fc418845d08b601e435282bf114607e45e2891b144e02020f3c47711bd05be2da85930ad213c44b883568127152c049831682a32ba41638031004e00940158019007a00fc356847917861aac5b688310006003c54f8aa704421524442858d057e15cc162867f0935053e514863481f3389471d40e99cea087473b4031805e00d401380250056006401e803f0066152c01480310cf20c5c29f80f909a603a45e2863301020a0c41d852d0e52071c38e8af10c5903e601380250056006401e803f00060b1c07c40fb8d9612f207cca2d0a6103be325864d0ca902c65e186a309d5024e2bc86730b322dbc51689ac811f26c463289aa807f03e45e0403d803200c4019802f005600fc01e8035000600a40128027058e07a45e586b30a1a03ac2a2808f0b4a071c2d481d30d161a3c3668633179212640cd83a5090e120c23580930abe194403a81db03ce2f0c2cc87a281272f2c235819b0b52071c08a8bc10b360a445e186990f4605a43b687710eea13cc27b85830bbe024c03a837a812718241a985da811f1ae40478bcb0d6614342af85790ca228cc5e180eb0a8a1664270814f0ab2024c5e5855f01de142c5e440938be21eac3d0818316f60b1431789af09320e7c18e8488811f1ae45e580eb0a1a2f0407d8bc317961acc2a2816f09c21acc2bc8545046228bc0a88bc5064601d405882bf09fe1a0c3438bc9073e103424b82bd07ba0f6c2078441011e2f540498095066905be5e586b31786181c2b78609106a09541188a2f0a86060c0bc84d1057e05bc24f454397961acc19182c510fa21b44378bc5073e125c3168543061a165c24482bf07ce161a2acc14f17861aac5bb87a102ea05342ac82c482a305340a8408f811a023c0eb44e18af20c8c517885f09c205d416244d189a22f0a2b7c32304aa28bc2b746b9945e166c29f86b505e618b2338cbc90762116c2d14559857e1a9c0de85590ce106ee576862c829f053c0dd82be89f70e9427d46b591122ba4283456f90be15bc270456597920ec422e85a28a5b22942dd88df0c16191c23b44f59362319c4d744e1910607f44d7423196ee28bc1918889046209544d485910b2e0b1415f863b0d522a84575862c84ab15e429686068463217c0fe82c50b22269a0f4c23104aa2f0c01880350052009c16381e91062166427041e9858e09545e182310d3e2dbc0138029006a00c4015802500322f0407d883509c2165c0f484d309ea1592356cbc31062164c3b2859c8b4b1ca4365867f0ddd159623c888915d22aaa27acbc30c0207cc40188150f521d9c12641e997862dbc34f8029058e11e40f48573110e156454f41e997862dbc34f82c7001e1ea40f481f3093613d22accaed0c5913d616b8887057d13865e18b6f0d3e1e843d184e10eca1d9c2b981e903e6093440a854509a6221c16b423184aa08c4163800314662f0c41885990ac908c612a8bc3003200ac0018029004a009c1638bc101f620d41188add09a62f24217843107562bb43558b6d154e2a7c11082c50b221694262423184aa2f0c01e8031005200ac0138025006a0064163800300661ab45e080fb106a00fc0078a2f0aca16442cb82c508ee21f41c685ad114615cc15f86cb0d4a08c41b886e5093508c65e18b6f106a28bc2b2859108ee0b1443e8bc90ab20e342d688a30ae6165c15f86a50f521b2c1c480b10a8a1a0c34281bd0d0e1bb4395839d081a10bc220827b17aa0b6c118840f09421f341ee87d110de13d41918b59142614342fa8b5712d62cb22d2c8870ae5061e2b584f08307061c0c186068acb2f0c35a85a50ac915665e185490b2e156235bc42317a9159e5518c8f154d06fe0df85668d6b2f0c5b784c7135a269c1628883036615cc3d346ad97820a2c07d46999786071c2d487a88d2f1b4c32bc6850cf918d641c86568c5b18b45e446318c2e189430544e592821392316c42d188610c230fcbc908b618822d3c6170c4a18422d1c42d17910b5e5b5847915450a5e82482d7209509560138029006219e400c802b006a009416382550006166c51982970b46134c31845a38d9a074c3188bc90c6a2bc43104297852e134c2984297979228cc29f8531052e1ca40e3839d0c6616bc14182890e390a5e5198531179218b414b8af10c410a5e5198531179214fc2d142558052009c14b85a7102a17a412a45a7804e009401580190b3628cc0188035000600a4163853117921a5c14282830512187c2c785a7073a16ba2d3c4d3146614fc2d385a28d2f00a401382970c6519e640188150bd20952316ca3302ea18b407786328c6b14fc519882b0b72188c2d14631946614c2311c175030219122f4cc270499169e39481c70e39168e1ce82c510fa) (ReplayFast.packedGroup 6 0xf22171c2e31bd917c66c085db9aae35aa182cce70609105e67283048787105c1e185f1210d0f0e1e1908e882f105c2ed85f12109176e1e1908c852f0a5c823862120790a5e14b90508b0f161c82286212075161e14b904e8b07160c82186212071160e14b904c8817102c3118fd488171ac47f144098812188c7e944098d623f82203c4070c463f3a203c6b11fb9100620084070bca3bd2203c6351e0510067828f0e87ff0ffc20085e51de5100631a8f0087ff3c1478643d787ae0ffc2f28ef087ff18d477f43d79e0a3c2a1eac3d507ae179477743d78c6a3bf21eacf051e110cc619883d50ce63aea1eac6511d910f2e20583cb0ce63ae21e5c6511d8d0e6620483990ce63ada1ccc6511d890e5620383950ce63ad21cac6511d850e161c28401014a37041eb438585c637c2195c32b07fe0f541e58dbc86570b8c6f743058732176c182839506560e14332455fa07e2bac82044eb949a1a243aa829c826b0b3403f84ea82370b3c0b38135023513de00088ad110a217224fc7290b050e4e27b8393093d13de4ed835c89e71cb42c3409d859a027403f8062824f085c09384f709e5068e05d81a3050a05c412b44dd858e157a0a7c2cf0cad0026004814e8107000404144d7873a1372103cbc307f20ff41034321850a0c821a2c0050689119e167846689370b3c24d411f846e090c08f863a885b10b45e44449849a3064128436f86de0b7422484d681eb03d401f42d194a219a204dc2d1013512062408bca891312245e5473b8f522f0a39cc7a517851cde3d38bc28e6b1e8c5e14337866e2f12399c00110b91c9e16d8b888e1b0b7426b4493944a124a153c001054d155e00185568e130b3c08d4335866a2f1219cc33917890cee19d8bc4867f0cfc5e2439b85aa0e6a19ec33d17891b2616986c88e0f0b34031467d858e00b20a9c2d302a510d621a8bc8885f10bc5e4443388662f22218c43117910a76167867c8417082c5e1420d841a2f0a003c0070539083e1078bc2886f10dc5e44701965a2f2a37bcb3117951b960048ba68dc72ca45e546bd96662f2a321cb2f179519065958bca81e303c45e0448389062f2a31fc63f178115a616685688c7b190c5e046398c722f02271c64117810f3631e8bc0876f0024271431f8e5e2b44377411f992a2382052c3cd014a36740728d931b2a367c3278bc11afe360c6b6831f1aa602f46aa40a58d7a0edc6bf8d7d023e0edc6be86bd014a0c7c6b78d570732176c1828395065619941c28ce517d2339a08fcd691ada047c18f40a59aa602946aa46e1831e1b7e14282568dbb3e3c0198f908db702e405a82b68d8f387c3988e208d8b0ea415b46c38012138a07bc0f71781144e16388a70a7a144a1a7c729069d156607f85590e5a0b12360c435179119963328cf8876f0edc6c3403d807a419235fc03d20c51af61db8d88860b0c1469245db8bb634d22d8c0bf033216c235dc1dd181e07822d8c2cd061e16c235cce750f6e39da34cc07f14462f02347cad711c91a1e00282c08ce73ac41448eae8ccf3a0c7428e751cee39a46168e608c2b3ce44988f3a8bc31e845e143c586ae2ff41af43b98176095a1cbcb4116762f5a1c7c2bb09520f6a1a4c2bb092e0f6a197c363070e0d7a193c16104be094a148cbc30b321312144c28905222f0c41b8bc0864b0e341c78bc10607166431c42fd8d561c6a17cc16104990b9e1a48bc485c30e9422183da81bb0b1c28940db97861a8c3d887a480170b9c33382e105f20c246e482fd07720e5c0058303064a0c9c6d28d931b4e354c19780db1aaa36542f08d2281b734a46a080dd1aaa354c6ca8d931a6234cc06d8615178103766a78d3b1a9a358c6ba80dd1b150e5e1cb8d5d078a03946b843b9878a03941dc8d751b1a002c6d3466785c637d2173ce091c0e199c1738df68ccf0c246e283eb08060f3e1718df286130f3c33383b71b1a0c241dc8d768ccf368c1db8d871afa35fc6d08d951812364a1dbc3091ae635c4197831f85f63562184c2fb072e357a17dc3b70cce19cc184831f0cca0bea339c3051a4d199e2ed8d368ccb33d42a08cf68ca33af40038ebe8c6b3bdc0028ef88c47188c5e08fc907263f2a311cfc914663f2a310d035046240da2f8d08105ba420a1e1d0890012422a1dcc3971ac60f0c2ed83251a7d0e5e1dc85f1060a0e5a2f8c5db1a751796774888b1dd5177e5e186ab10461ea22edcd310cea34ca2dacd931b2a198c32e82c489db2f0c355882309d916c603580628b5f14942d4c9ff0645169616882c087cb0e9c15983e48b0f147c37945838d421c82158c00105620a9a2b7d019083a406a2afc5b70a32144a2adc5b50b6e0afa2acc71b03921c7a108c2111785150e5e4845b086d12162428bca8a632f0431e84870a5b1924162450b8322064c15b44ff911226c227bcbf303bd13ce10b812703c113c60d18171050a092a275c19300c513a60518bc089c311141d383da89a30e841ee84118822104c16040ab814e02ac15b44bd877e0ef415b443f887e112c5ea449f94662f02243cbc10c7a05e431c4447892e0e94245440f936213f44d3440d84320b0213ed019156a406a0fbc1f704fa2f5a18ec1db17de077a118c447179107a62178bc8830728645128bd682df0eac21741518cca199c5eb409392de13a203cc8a9057d00f62d88bc4806b)) (q (ReplayFast.packedGroup 6 0x1a8438e422184422a7a246c48d091524361338161049d24265e48161120f1114217486788ee219c16249058e521a7c1b848e588ee0b1443688e492072f0c5b68806912b225447248ff8b321eb247cc4bb0915018e03f806291ef1ca4345834b18ae1bca47ac1e503b923c621d8bd490e30a0c43848ed8e520b12437c9a710de26c40bf82c491d72dbc474c599134d22fe810902308e6401c806444f80e222fa195ce750f7e39da17dc44f09461c32072c2fb01ca0caa473cf191e59063670f818d1c41227644e8bc291af165415f48d38d422a9c0f7872291a33fec80648cf879e100a44bc2fd0d56225a466ce4b1ca507b65e1869f0e4607b434048cb97861a7c39d81ed0e4522fe09581d89177126424548b79cea1f0c73b41cd8e6e07342f048b5832e066415b48b3923e323449048a19ece3dba44fced9057a3b6a44ec591135a06cc39b489b936205fc4d3467f8cfe0a7244ccb6f0b320a440e68736912f04fc39147b58f5e1ed244acc5711c5224e29f8bc0900f2f0c3d88806912314ec23f488f853a0afa3dac7b517ad22367c38f9c90ef165c15f4875871a2f02439c28b10e305ac12542cb85960a9a437c87d136208f44924511850a1442435c477058a21f4492486986da0d62433c86d11c1218e17382c090bb1ecc162428d851a2f5242dc2851781216636586cf057d215e7298e688f731ee45e448359792117441a48558a7e1ad20c4cbc10b3226b426381890c7d214e3d985910e6d21465e08a2d1782166429f86389037148446f881b0292317c307484f8ae215a2426c0af06da0d72425c24b182a09420a5c52311be052c37645178a2e0372424cbc30d3e1ec439d484783e6073c39d414591ba0514472484597920584421cbc9088a07a2420cbc10c8e163c31f483f9796066c41ec49d090520be4178bc89077149456b88dc906f115421c4835979205ac2d1482f82d611942d1425d84ba09dc128482997861aac2cc8b770bc11fce40187f2904f2f0405d828501e1206e0a481450c15205e32385770c19204605480ad056d202657584308cdb27dc501866c828f051c37448078d461cea402c7ff0fe71b343fd47bd95d610c224ac4770f7a12523f7c51b01b91fb636c86d7057d1f9e0ae82b68fc72b8c397871e8fbf0a0c12b47db8daa1b4c15f47d98a3a03723eac3a307420ada0a7c6d3029d1f4e162847710fe24923e8ca4714920afa3e7c8650e651f3622187b8895712ac24b86428f970984057818f04ad1f265588ab305891ee62178c1b086d1b161d386c487b304ac22882bb071e31041ec4785855e0a9a0d5c825178506a60d581a9056d1dd615982a68edf01c419b476d892e122a3b3c44302dd0e0e1c18bc48ec301c45e247579496293415f44958a9e1ee423b42059496220c3994203840a080c54f42dd93fa0b7440884948e8b3fdc80747439fee402a203cfeb1f7e101a3a0cf951f511cfe7b58f848e7b3dac7bf46b19e7e3d5234bcf151e51194678a8f2e8c6b194431a46899cf63a3a339ce7b1d2919a61e88e648ccb393c73246579c9e39aa16ac2d51c7518866fd8e14814f029c70746139bf6383a2f8c6130be21dbc7f646138d623fe22f8c5f1080e1db47e045f18bca1d9c7d545e5880a1d847cb4405880a1d5c7c04405880a1d147b6440587aa1d0c7ab43d5872a1d047a04395872a19cc79543958bca0e541ea84051dc117962f28f16872b176c1ca873f1d4d176e2c0873d1d21160627286691cf913961e886651ccd0f461e886571ca10fde395872d0b010f4616a86211c790b8e0008885124a230c42e42d5834a0fdc71341a5814e0f4470840a7852e0b8c6fe402d858e013c016406994120b542724063859a029c03481a500c5141636b8a49059e1a9c34485048b1325a42b882cd0eb216543094187859a16240c34585859e29343b48696879328e42c242fb85f61e12195c2fb1b060cac2f88d9a852f0bec1e485db1b0900f614b803c8ee31dc43ba47c7a02a409a3e0d01720491ede80a90248f573fcc80247a99fe6400a3d3cfb508151e967c58fa28f473e347d047a19f163e823cfcf611ef11e7679a8f4a8f373cdc7a547999e6e3d323cbc4011e410cc674d83308f2b3a7419847939ce63a1a3c7ce711d0d1e367398e888f17391c72d400b801638ca3c4c00b1c611e166c183c885f71e1417d8d5a8f0b355c6b743c3a0f20f0a201d07707850fae83c907c879f41dc83e40a5814a38621c2c0a51c2d002e052800b1c390c261c28dfe814b1e141e7840307d602941848dc68f0b0e14702477b870a38021e1d07b078502168368084807b417401e4775a0b600f235fd0590d7d1dce82b86be852f40cc14b4771a0620a5a2c3d02d0b0d160e81585828d631dbc7f4440b9f8e102a204cfc50811188e7e186b10c463f42358c6b11fbd1dbe3b6876f1f7a188c7e6476f8d623f6a3b6cfa70ecf3e4c3b0cf7d0eaf3da43a2cf530e873cf43a0cf270ce7179478944019dce10021ffcee507fd0f5e77183d68c6b3b7c1ea45e5880a19cc31a8edd0bca3bb231ac6351df519ce7828f0686633ab419843cb9d560f2a1cccea9073119467528394880b1cfc20286511d4619cc75946518ca23b0239fce8d0e7b39e4334ce630ccb393432bce390c43388c1fbce0d07a30b8c6fc43c99b320caa171c5f105c60fdc1e88dbb1b2e) (ReplayFast.packedGroup 6 0x2ba407d47a9978235f44bd80e4898305240a084e28817102c26043d788161ea21ccc39907ad0e161c28e2c8f57029471744c189821eaa311c4c1200110063118f951f5d0ffe1ff889f08023c8a54bc3ff1e3d266e1ff8f1c8c47188c4cd44099f66102252cc0bf14b116f605e85bd1781175605e85d51781174e05e85d31781255e0698956952b2f2c0ce890c9527098445a825095230984057816b0fbd244e18589128edf2f14254876e8107293c44080828b9f1b3c2e74991820a26424b8c9711791226644c8bc293fb0e84489420592ce08123e6c7cd179127562568b5689bb14e426e46218a3a27f21bec42713a90bee1be82fa86f701d41bd40f78ef6188203ecbc100fa03da34dc69b178525664ac8bc2951f1abc3558211050a2f0a546cb6b0d792a2e5178a2d143e2f0405d835c95132dbc3214a7f87660ed415b4a7d88aa118452e4a6f8a42238a536c5c714d3208c3af87f294cb2dac23d4a6397922986221842e85930ecc1644a5f9f62102252ec26304b22f5252dc52511b9296606082b694af02bc06c4a5584420b12529c72d0e411a6e14284208cff1a6c33f4a4d87ba0f8c09682310dd5292e0d388f8875b0eb41d782b694870e341b04a41817e1c1a2c1c0b3016e0ada1a6c5830f5101561a68bc480a3014402a81dc80bb3e6402dc99b1f5a188a02cc05900ba077202bc05700b6077251fc60d18a6183a476c72d11d928f63ae875b057d0d367c7834d1f2128ee6ca8d93021225f45e04a399e7230e479d47418e82101a03cc8ab00f128de5e08a270c711f0e5e185910f861ce639b8c730e7128663a58597109d057e2e085710e9628620adc15b02be0ada51ac525102a1baa519cbc31cbe1ae47348e7e92ef14944bb440d842e1032518c30d093a122a514c7290d3e1c8a0e6cbc3128a07340c4445f88be2f0a262cbc30b2e1d942624a2592be258c15f4a1992c628462cb8568941f05cc0068039015523c622088f08ccf3a143338e5f1cd128361298bfb049518ae3158bc09417203c4fd4a07816e19f2055c2b7015619f2502c53d14071b3c28c80dc94030cac45b82c493fb1b3c28949fb93fe149430544dd8d9e137235bd019203615bc35b4575839a1cdc2ba89aa937311e44dc49d5884a0b0456189d493f313047ff433b98620cea11ec23d0b59278e33a89a693c3287c4d349db904a17824eccaa918ea2a8a4ebc12503b1275600182c493a719d427649d1910e1cca107ca1f0d69082e5e1820f17ea082a4e7c12507b51f3e45487ce93932ba41bb44ff943e13fa4e3ca01066d26f615f8479110e22a439949bb85121cea26ac52509a926e65b58b34936f0cec19f806b055e0ada029c33300a603c24dac6151e851d861b6831106b10e0e1c1826101b21d82486cb6d0dc520de057890c8a5b10ec41b41038c8e14b2039c1d900e60772080c10102062f524d7c82b100919ee5e584970cf52696221838e8b3f2f2c5b6859e9343126447c499f883621a23ecc5cd0daa14ec3ec49578eae1f3a4aaca0914262f5a3d3c2bd12a61cca2c1c9550f4d101e4ab8955080d157e2af85828be3105c4ab8955060a227c2f8900e8c472554311477b882e1dea31ac89f0c690f5e44f83d68b03105c18285811d290ffe44f83fe8f2f227c3cb4385882e0e12184c4170611029620b80a4872b105c44f8305072919a620b83050cd1139620b830509c91016182889f082e10121eac305082e227c1ea8f54814f0c1420b80a68bb7105c18285da933b0c1420b85811d1d0b5620b830505a9069620b830503490a5e20b8305052d039620b830501c90f4620b830507a239aa3c5c00b0f151dc62af8770807b157c01e45878abe161a3d5c9570f551ea64ab87a888132554204440b92aa3edc205499b92ae3fba260c9571fe10ede2df85c3057d0af615e8bc4852b130422c8391052a0eda09cc1390e112666160841105720f724cbcbc90886093421780bf01821b124cac17102e60ada4c9c0e91d0526465e0810d0a6614c24c4c4f30a3e1cb44c4498f858a1f2443f8aa4931b2bac2d1498b8de6262663886ec930f14fc574891a930b2f1403884a90669260e5e5875f16de1b8a4c0cb6f0b2226aa224c261089125fe5e18b6d0d561cea4becd950c9e364a4bdcd530b7a35524bcc16b0506094a4bbc80f0dd525d614280a104a125ce1828417034a1b1c07c4971889a05844b6c42f188e10c24aeca1f13e9256e5e4844d02b210ca227c4a9089d256639a8c7f0bc1254e45188a7057d1e260578261089106365178a1f0101002e20b878912b2382c0c68953001525661c2800a831b06346fb495797923f941d58fe6882f36dc0968db8860b0c142938416913f227c5e249559f7628547dc4953861202924a8c161129f116c21c45cf8b9e14e43ec494d815e21a2023c047003219f21bcc37907022f5243dc85f10f61cca110c221154d252e1b683609293172c2e782be90a7214c5e14209844e08244d8423d847a084c4d84947806e19f24a2c63f027a18e249ecc5f0c1524ee325864d17ad24e65e082c50a6a14c249acbc10c8e163431f40458032011433e493388ba10e2498c80f0a4a0c5a491c8891555247e0b58917851618ca48acad70d261512405c64b10161842489c2b30591089646f822511b90b2616482a6922300ec33e490f978216642be471d8e52)))) (q (q (ReplayFast.packedGroup 6 0x4943844bbd850a02ec1254bb5976a23b2306cbbd0c192fd6352829c97e7297412b4bf1869e0b14299855897df28ac50d85dc95872b0c5504873817621ca55dc7290d161bca288c0bb0a2124e6396851f0dd9183655d89388287050c3064bed833a1d7c12f824c979f06cc23b4bcd818222d220bc03d0d7e105a55dc10d022e2aea49cc93512712ef6082811515752d3e38481e303bd04860908af487ab2f0441583d48c7b045c08a81030c7a316c49a422f9cea08bc73b4ac1820626442998c650c792aee3e48aa90ace21fc35182c4926f0484384483d8d46159a246cbcb061a20f2021c4b30919006600c8042919f04f4390489f95762b045eb47ab88ee2d3a3b9c92118b6249204dca1f01351d0e56182c48bcb24dc1624417810a19bc46740078c9e001a203d007201a1d0a182c7730cdd02f65e680bd177a1eac203889f060a105c2f28fa892e72ef405e89728be32f345de80bd0f5617c2358cbcd0d61160605e8bbd0b011e7e5e6879e88df2f342374669817a2ef433444e5817a2ef42724405979a2ef405e87ab0809029e05e80a68bb702f45de85da933b02f45de899c85ab02f45de82d481cb02f407240f9977a03e21e8cbbd017a0f423c5cbbd0f15002e5de800b1c8e3972042cbcf010919be5e7866e97d72f347ac4be9977a390a5f3cbbd1c7d2f965e68f5c97c70edc50c467d91122aa2021c0430cf912265e584891852120a5f0c35918060d7a5efc38d01760d5a5eec6a115662a9242ec7b110b900b601d80b9005909fe01d8b56820f09fc083807c87ab2f042dc8a2d108224e21cacbbd179a02f41ca86b114720f525edc0e91cbd2f667408e4b0cc919ce339839897a704945a14bd18c8632845834a3994723c925e7d06716f241a25e6cf4f178a0c447a846679cde199a5e3c7ed10561fea5dfc60d18aa184243ac5d30b7221d4040422f845e08ac1604bbd9c6a067471b4bbb979211343dc499397863984736899297732f2c24b830d09052c4e1d58b128cf72f2c186867a976f28bc1e243df87c6303c1ef4bb58df21c0c1104bb393f240425d8c8ad115e0afa5d4c117021a1f24561844317512ebe142858304a10b8615d82e08fcf058c3f346898d1218d25d6cb290de528162e288af14092eae3628995085d084e109824313b12ea624b82bb074a0f8a132c2850176212a10fc21f04ca27625d3c88113b209940474ba5871a028c1ad4ba3846210c25d0cbc9074a1f325cfc2bf144a1cca08dc12502352e764ff8a1506bd25ee05d8870834b02f45e08d7d12fa0692108c40d04210a5e14b80bd9aa635544bd80bd17812ce672a8e6916712e6e29f8a2d124d2e664cd8f30972b125c1d2867b185212225c7c36d01460d725c4c12903b50a5e14b80e512fa35fa28dc51b115627fc4714b8797920e9442245cf9156173a5c2c59913652e0e0b08b81889a10c23efc16b0fbd2dfe14487e10c651f5e40a87d70f252d662b985a116b22f0a552caa519222a9a5bec16302ba0c62414cbc3106220a25bdc25f03360be25b8c53d16d1133616082b909992da62e287ee96cf0e6473f8e9296cb063c12943998f560e6231ac7ab0c690f2e3d583ca8f2b1eac3ca43318f560cc21cac7ab07290f563d583d496c7125c1cf83e296c32dbc3a686e296bb16ec4ff89f496b30a0c1254b578172013433e4b55817616f442844eb8d4a13aa5a9c25f0fbd2d46118852504492d3e23f85370fa52d36232862c969704ac12f88b500d607625a4cbcb172e25843714b478b7220043fd44138252104c1f048cd9d06199c35c88cc9377093c2f489ba968712a40ec43ab87562f22529c53714a52cfe5e4844d02c210ba0f6cbc303da319c465493f9e7224fc79d4b3981d239fa428c85110622f0259ac8af0a7a246a599ca9f193e2a82598d00707d92cbe41886ab0f591d0e80e901f04fa3fd43a1437da032406c562837c965b1bcc62b86f096571a9c27c471f8a6e1cb438f4b298e561cbc2364b25800a0b12591cb970ea626ba3d4c7a90c252c8610b81de962b077c0ed881500ea1822589c6d103d118e62ca86388eaf032406886cb0d0a1a943ab420b843608545ea41339786085c099820a8eab1d543ac82be961f1a2c3d887290d912c2e1448823097d2c26354829c960f2f2c4b586e28cb3196432f85028f573a8440a8e9e814b1eac0528b051c2502960528e2c960b387c7108c1f1c150df680c837d20352c0e2e187ee8eaf1d5c4474aff861a21a202bc83100ad2bee12f80bb02c21b8257ccaeb0b452bde05780808123076404881da95eb06441da813895e72bac22d8aa695e316640e641ab8512095c319818f03552bbe1b0837306ce2f52576c8ab0a2d13ee27d8bca8b9317242e682be95cb28bc50f835e813728bc516835700af02ec5e0405185821034037805700b2014404d4ae382d6095a56ec0af04ce17a62f4824e95a70e340404acd84be22d41264acb97862db43a6880710ba1cea17ec53f05f91f7e0c787de959316e43fd49c192ce12ba043c9c1010d2b1e394868d0de12af613080af04992ade1b4835e956b219441d42fd90620bf2557c3b3076a2962556cbc1145a243a54ec1df17e6078219fc0bb123d0cf65e2833d17e60cfa3c9c24d1802094a3c6c7930f1a39d473b8e6d1cc230b472f41818c1606043044a9b84c22a660cd825681f7) (q (ReplayFast.packedGroup 6 0x25d62228bc88e4f32445e441b9839606e43c94657872e1c9a1ccc261031e25d207cc2970ef6384c60c861301f2195c72584e507322f6c3394951889a2542668c44512a1333e517838d108133364ca86e09997148c4c549438f6a250c1944cc982d610c2663c07916b90f0e41587f284e7110413983c2896b12d44784cc588f22c22115c1290456075a361c38b09721b0a661c4c710b907c633a81f086df129c1b74945820628fa10dcbc3032a12cc10d820c860325140c4428d881a0c0410541f383e61a04423427984f20a32660c62f0a1132fe11884368237064408d450b856e142c08d4ac990062b22544cbcb0ebe2a2221cc16b087132f665b86ec80f701ec0eb42298452075a65dca2f071a073265cc47320391c9e3938bd6996f08c421b4cab888a074a116c16d195508a61168229058132d63ff81d2996740a42c34cb180f220ea657c595134d2e060ac8b80995b11e44e84a9b81422a6a09bc167033e04dc5fb4ad995b210da654c217195132ae0b382b6995304a418e4a9b82d60a2c54d4ca7874a10da651c643194619021e5ce7f0795317e4cd8c5e994b1484324860a993f193c06c4c93852e324a64cc5990e6d2b8e45a8ae2992f3d1c3cf46c98d121ae43644c958d9219a435c8688992703dc60c4c91874a298a647cbc30d56225c449c5e111261cea34bcf250c2a1a5a645cbc316da1aac2ce897f112e224e0bd889290970a2402b884a990f12640cd84828a8f11e42a34c538a7a13e24d6c59913592b0656082c496eb106c6294aa7851218ca51bc75f0e011b965108b7510661b92449caa70442211c16246b1874e10ba252c893146d0f0e25286b0810b02141e14c7f935a32344d54c4988ee312263ecbc310461d1c49b4c798262238a63bc195146121565168854930f222451689868b4b19cc2d2839898eb14f45814c71820a2b02204cf990811155652c855496cb0a0c5b24c6f8146290a61ac82b18692b760b08adc98db2a5c7984c679f361022624c537124124de5e1869f0f623122447c47710d614dc45947ed8fda223a340cc670d011f3e0ae893689df1f443e782be88d72dac23584ee98d31b6c5214c6591521682622c69f0e7504860ae8120980305845bd8c011889309635582208cfb02fc06084bd167d100e5b5867c879f0f3c2014bd18d562f4260ac6a115410dce2c18c2481ab0dcc06a8c1498931a046338848946728cc603448d891a31242774c639892120a630c0e50c25317e7988c5b9e8e2e0a62bcf7b0e7931561868c5386d22f8260fc2890af92fa603f870689df0c3427741dd893a01c40ee4be78d1219425f2cbc10a7e20c45564bd99ffa40348118587007a02141e18c0d0abe11cc80e4b4b9e222d2a5e8cb7711122cca32bce4b1ca6195c60f4bab9f123e725a5c6510c2a304a337d01d0cdd1b2672584e50d122f6c13f46918d221b222c6c58d1781005600a800d1695283e0cd8abc8eaf03b43b187568f2b00440078a0e87ff1e541ff433186620ffa3cbc7950f2d0fae1988796810b02141f543cf810a0f3a3cfcbe50f3d2e3e5f28f7497072f947b94385870a2fa2052c0a517d10f2e74c83ca96e338ac5f34b6997562f22526cc0b14992d660ce8b5890eb171c43a4b5197a22f2a455c8ab16e12ce65c18bc89647110c5a845d18ba22c8a548cb4d17911e9e06980ed0f4d255e066895692670e740ac8445126529260c78a908faf06743eb491391562da233fc6cb0cfd0e861d089128fb3150414480df07991d6e45387d8829f1d6c52486a9029d1d7659c8bd88a5f0c345c7451797861d742cb882308bd0276297851680cf019c04e4b53861a0db41ac489f913e406a4edc04b021e0cca4cecbc30b32276a161c49909050a9e16182a6826b01ac09a463582aa2d4a13fc99d0c69055e0ab827e9823304480c4bfd90461d1c3fd4b7396e62ff2615ce7f0ce5041e0838bc0967330ac59c4c519ef63e0a560cbc1021a2b022c0c30d06e90e662c08398989f1aa41484c4d8f922aa2625c02915512d9612f8b64926b2f042cc8b77126a18fc4a287c9154a2aa435188810205311e2e085c5057d311612f819b04a531061b6841b06b130fe0c78264987b07bc5504c3981f2195a61bc30d156d30d629c871a9867407420bc5870abe105a618c5870cdd30be2ca862a985b2f0c5bb859910621aac4ac4c2b8b4a39fa614c1030ab6183a35fcd95021e364a337c03d0abe021435f83eb0cde0f0a605c3e318160f72612c28b04ad169635c8e60884b406480d8503084e10942d2415b82b609325f5cab110fe2aa249fc6232021096e12d82568bcb3ce479d893f0bc924ee55c893a8287050c30449b5936a2faa610cf2d1825307e5ec80e91cfd306e74b83ca983338a45f34c1584160772609cf4317d53046602901a981f03e472a463d81f219922c6c58d0c79303635f866e98133d0c5f58f6e940308bc0028a0097b3395472f8a331cd22f62603ce930731295607c8e551cd1176e2ed863491a7234c52a4c05884a109c16049178176245a601c52111bd2ffe411890495db1ca434686ee8dc3028413086e0939f14bc576474b8932273a358c3730e191a5e34b86b08e931d243a582be972b2f2c1868b94811b092c046824c958722045614bfd905a1b925fdc6850ab52fe609686f2952b066c0c78a95178503ee29f80fa97ef) (ReplayFast.packedGroup 6 0x25540778bc30f8a177a2a3c7090d5e2dac2a34d3797822f145dc896b08360b3c5b58b9a8a8f16242a382be991314943754a6194c22f2209cc125027124563ff891498f70afc4a98738890f1b442d143cd9912237a0a4c487079a05241624bf590b22fd2374cc7b0dd134d60b189108e771cec0bd85e09a672f240b58a909a6304b409585448edb0c343b64d2f916a2af2653cbc90886329a693c5251229338e20d836919c526fe44089bf1361344e299872d01fd1b0e14384610d8534363b08bc4973728b4444889b134e11dc2ca8953173530565628c1499d72ddc4448aa0895f16645bb84ae8f13066c3c44c8f92c23202135c26b0e19289615f8883173d24ce36e800310c51fd651388a516b9093e1448823049d1fc61188aeb08691fa60d1899e8c83214c23b445f944a27420f6cbc308be16445bb86ab03da225c16287c911022aaa31acc8f1a4e18d42e387f90ba61fc42dc8bc115d202046068537031a16fc2e18933191e1fa43fa8b6b17b633ac4b3856101921a9c09689230c82323c1d889088c8319046868d129a4f2f2c1d8830d107d344e222839d04d933ae5b5888915d226e437184ad0762292c5e181ed0d56103c4914c8f8c6a2ba42dc8bc10fe21fa43fa893315f62f0c5bb8c8e98eb1d5c15f4a9987120d8c1ae46358b7218d2499c3ab121118d62e9863502c22f041458a98921b31d421a8aeb153d18d65e5863514a2293c1db46358ba618d43fc8bcb1786243422281610b8624cc40485610d520dda457c88b0a0d0cd615c82e70669037629e88af0b8a1b3c28c80dc99c702ec521447d833a11f2640cb6b151a32043714cd585ea33524d9c591010e26ca66ac2f301e1016e02d8c571f35334e0ce8a0c99930eac422447d88fa1b8a662c53d0d69318e5e58c6309090cee675833a995b196444f4c9b8fb61baa54cc25f153113ee5bc8b7709f62f0a63acbc908ba0ec421a473597920ed42d1444f861a31ba161c26f089d01be254806e83670b0c5e5417f836605fc39a47ef914e1fba624c0e9116e2f0a613cbc10b76288c3154c1d945e0bcc283485b8a8214fc42d80f0982f19d46714ae3902a200412646179136185a1c2c3851c3e02941848df7183a388206ac36701a908ce61382328b4b02bc57144e18b4a03e2064c0c909c130361c68a2f1112141a4d0c195134112862508bc087a30ec468942d585aa0f425ecc0c919892e061168cd496e70b546064a47820a31223ddc0d3195913a650f84e885470a8c3dd494192822f220d0c1a119a5274652389d083e7073c0f943c399922f221ddc5b9078504de1dd81368e731b6463a46f797022f22246c48d17951ac63588bc88d2b2b9c5b9434197b20d02240cbcb0d2a1202320cbcb0dee326c32046818e722f0a26dc4db1795119e36b846683272f0c340873a82370ea408d40678326019a1c9ca150725218e4318f8e951b2a345e5458b8f920b1444089d888a304ac228456b8ad6162a228c451071d18665e485a3182e10da30bc9a7174e165430c86171a4d34b6221843686df098c1b74d2b97920e9c3e64d298466094a693c85911da03fa692cbc908862da2684cd0917892d3e5228a8c947f191c51f4233846608fc5a748e996ee23a2691c2d30db9348634683069a3f23b41b84d1d932a168a651cca31795346e5b589b09a332f04323817509c5345e1d38a629a2b2054401825080d326fc50e8068880f12a4159840689430e3425044e9945e28b4274835c9a2712ec63b48639f2201544314d119782040c162858f09c5343e47686ee9a1b032427086a714e6248a685cbc505761dba070c0e101b1342615783369a0f02fc0608a590d8a1dd2682c68312ed33461ce8cd080df01bc0ed4ae384c22b8a681c2b307b934065e2849d061a0cda67fc1950416077a67ec8030d9a262267dc6cd158d08461088bc295132f2c5cb8961151232844c14cf98ea62d14380442d9792059c1df842c99ef2f242218cf5874a1ee2679ca1f16d622244b0889a946f2f2c5b68a3689371a1424d4127831e097c0934cf1846210ba677c6110c1601d450a833699db1b4421741ef83de07ac1834ceb9386272c5eb4abb901e2aea4e8c86513a133a62e78ce785a20afa5cdcae9173533965e5874d16da11ea05ec0bd1ecd32e65748b3288cf1da42334c0d87a2301a27aca1f09e9157e60683410e8a32e42af4ce3943e06d2670c07500e213520d8c9e30361337e7cd805a986301d419b49bd830223b2257ca23095d0bfe17f820a89ef11e415f809309ed256e4b089bc8caf1ed432b494395d6116c3538a9e928311744ad44e18d4e1fb2203c12b09c10d068038ffd201a101c8118c308653250c4a0832880b301bc02c834086772f1419d8338919b394c4c98e6f11992f465748bd086af16f41ab475d945e288c1ae44a197820adc36d804f00a508a6250822887a30a5c3bd8e13183239541e8875d01f133765e48159088a1ac266dc6cd11ed1bd62928ad70de931be1b68c6e89072f2c24c839f090507d60fa8bd699b3115c2184a6f925e29ba2d2c4e50b4909fe730827e913f227c80c4cd787560e943804cd596ae0ada580cbc9073a20d2285c6c50a151eee3dd84948d2f3c4434b4afd96022bf4554458b8b1615a2669c00d083201ac38349ad944626b2486cbcb0ebe2432648cbcb16d62d225edc30d160d))) (q (q (ReplayFast.packedGroup 6 0x27226b6c013034135ae1f787749acf22244b388a315d2356e6ad886e9acb073c2014d638d4e27226b0cadb17ad2b7e2a78bd715be249214ec88908f2248c20a829c9abf21d45e24d5d9112228c5e2818d10dd356e5548d59839e0dda6abc6a110df23fc437474b95d21c7c364c34f058906c61998a2f03610ebe1d7874a84ff1b2413f4d5586d60d72343ca3b0d7e1a1c2da455f9fea3fec45f8587007a157c0424d53846214941914d51821630124e3c8e111be0af44e341838a9e060c4924d4f9796106441f47bb81da15843dd4d4d8dda04b411883da9a97166451189a69a9311140ac86c091ff23fc48d4d47914a223a4acc9591785351629281809a8725ac5e548cb8baa171c12546778026003420d837482f72ba45e184ed12fe2db4355889702f6232c33b8aaa9a3b0afc3418bf49a1734745e44cf98d5632e25c2c49d168f0ec424545cb978a0dfc68545938dae2d1a148cbc310621a9414844a59782172c2c984a493c72f0451183028fa72ddc5c24707816a278c38347a796d633e2386cad710cd0a76287812d053a0afc2b087a70dd312b41f14031978a01ac01844ad895a125c26d44a78dd21bba23fc47708fe2ba429b87d284e3129c138836b0e1935065178a2706bd34fe2bb84d49a7b1b144214c2f985e2f022d4c479179514a629485a895931da44158ac89a770b4431082be9a472dbc2b986e2927b24f43074c738e3e31cc52947bf96f22dac240412f871a02ec1868360824704bc09180fe89871a94261421d8f7e08745e14c998a66155a151c53f05452cd65b78c9882df0564222816e8b4b0a2c2d24b2b9c161b1c69c4a31919a306a4decad7064525964de86ec82b7097c0ad4543897628c222cc2310a850cb64b28bc5093a121217aca1506b109ee2a082f50a0d096e59584f683c309ec12d402188a611645ea401b8036008402841df9786007410b821100c2077c19681e093c3221c5cf492d9a46218a28cc51913151e6e4448ae916691e6644489e08c8b1e643cd8a391e61184e51388851762246a17ecae905f9125614b8612854728b4322402f925a24ac151802f09290cae19588b70d1d29be5e4844d08651a3e23b8c0311c90f361e6868e8a4329bc4978521079934e67098c189a6f0eac1d889d886f72bac2434185830a0dea683c96b12c22f7a657ca45192132a62548ca899030e7c5254c4b82c202ec5f68afb178519ae081866a850f09dc1438bd496732bac59c4879943e220c4d3486190f221845cf4959906216644ac4c379cda3a0a500c6bf14012c3e34f8b0e98433c9430a8c2086072f044188302986b2f2425e882e96432abc46945db9c9603a42ed4b0d8f922aaa50eca1d17912a8e0818248943b119437b43f187562bac1f88aa887eb0eac35783f51545253e55986a10c390d164a78bc48427220410f8213068926766408bca84932004124494f92c2259441f48ff82822492469cbc908b6168a43fc5991446131a3d6c2c510ba16443d64817945e288c61b480b92c632ba3e2c82511fd0aae15582a688bf0afc03c845e8e372f2c3b48c908c7f2f043268a1d0c7d19ce1d58c908cd320ac63845f38cd203a433945ef80ea3402015c0bf005603043628bc88bbf04a459045a78a4a158a2b6c12d1685151e60a86a119720f8a1e9ca4f110a1e9a124c577177d08e656b869312ed080e096830683b3110c4a741b797861d7c4ce402b805609245308909015e149440180bb17822f141238bb9018233c421785d304721d6c0db820303b22efc324864707761b342d081d30bdd076625480750be607645e983d3083633ba101cbc5036e12a412480af0a4a200c05d8bc119e2091c11c856300ea34c40ec41b781762f040158bc5048e2ee43a983ba81df1b4c682409788f23202015c24914c224240578525100602ec5e08bc5048e03043168aeb19e22f242e987f70fd61bac0e9812d1a6e00ac68280ef173a06dc41a87f7049233c4484802b1a0a02ec5e080970eb6091c3168aeb01822f145dc8c85100614940e986eb025a34dc5c98b8d1792174c5ce8a09145e151c05d8bc1015e2964683800111160afc28385710b4e2efc405884f02062c3458b8c4a836f14fc60e871b11161abc3848d0681df1d6c2928803102e158c65285710bde0afa015c90901762f0412480970eb6091c3168aeb018202bc5e28bb90fee200c2928cf103a61bac0968d370fd62e4c5c68bc90ba608e45a180750c122efc5ce8a090c96191c0818a2f08ee03bc41a802b10fe06dc48e85a709bd03be05d8bc115d60924123853f183a1c6c44586af17ee341a04bc247049218b448480c1017602bc5e28bb9190a1fdc5cb88030a4a33c40e986eb025a34dc3768b93171a2f045e4842f0882025c2e9823908c20cbc397872b01de1fdc48480af10060924678882f1272187c123862d15d6298406080bb178a2ee429281d30dd604b469b87eb17822f242e98d050bbe2c3458b87c50e121abc61a82030442234c15f81030ada2efa3e2c0af0a4a200c05d8bc115d6174c683888b05d215844ec8b9d0a7218ec40b85588bbf1fdc1248cf114c224240578d051006149441789390c3e091c3168aeb018202ec5e28bb903a61bac69b8bc11792177c0968bb90e121abc61a85468bbf341c44582e916d6023c5ce85790ac503be5a184a900ea077c3048bbf0416) (ReplayFast.packedGroup 6 0x13320aecbc90026003c0ae8bd883fb125c24441fb8cba15dc30341a9888a06a20f3c5fd142a296a0e3c76f178906a60b1896c833f1b345ff41798ffe336a09bca2d11d5041e2c8868080ff012444288a300fe2ba43b9407f820e012403f80cd01da158409b8bc3110a05d651688e8826f2f1418683a5092e066c2458b7902d6228c44280011902046c14187cb14b207ec4b387bb0a4a2e841e988c11186158c0ba8c30820f01fc1d284450f71012603f816b00fe012422e83a50b45012609b8049020e22145278b6d15d218a46ae410b9a8a079a083c0cd01da1582024c96700fe04dc5e28b6b149e01240b68565031a359a024c001074a2f145e18b6b092e0c344518a4f110a06a447c8049145e2ba46ad4049800206a4574819f178a0c340fe83a5092e122c25c88f900860f4c03f813716d62f0414988a3149e22142018377039e3474437835d1aaa357c1c9836302f22f04149841d17aa041c6028049021606c20bcc3e3046234540bc417586da149468a8a151146033406981c7142a0db468a85250c0205d20e3c2d7038e05d20cfcba100fd04de2978b6d178201fc00086db02ce0e945278885024a04dc0cf87090d5e2ba454f452f978201fc00086db02362f0a18dc9ff12b907f606980ed12a608120fdc16b0aa907b61448825049501fe03f8bc1145a2ba403f8bc10a7e2214283407f80fe0ec40f68bc30976069c3b68bc483db066c0f686ab149e2ba44428b6d155608dc0fe82bd00fe0ec40008865178a125c20a8b6318160f74118812d024a160c0fd83b10a8507ee0fd89951ada063433a81b483f7160c18d828903f61aac5b686cd0ebe1cec3a5431b8c66095c3668a3483f71e4c40a85250a8907b645187ba80ff033407681ed1a920e9403f41ed8ac2221452788a30e6501fe0fe81fb110a293c57485ab1786069c000885f175e205403f8001110a293c57481fd03f60c6a03fc67d178a355c6a98b6b139228bc35080bb0a2214bc0f68995124201fc42d431b96d6272453086a1132a21bc18d809a90bf05ec0fe81fb110a293c574867d10be2f141868d531516272450a836d0d420b144018d4483db23040f64d5795d22dac4e48a1f1aad16ae5b685aa9abf14bc5e24d5395d2346c0da89c908061a8427e4d49978228b45748bc10a7e22142834cf98e162622045cb6d19f101ee045807a975f2ebc0b88792840b21941024d4788b610da5c4cc9714721e7a054c0a9133d1f5615b87d5024a0e3a10bc21717112e0e62d8b83147328e47964d3d8ba22f02696caeb086d349e0b0825f04ad2fc60028bf0991320ac3668bf098330a24415824a808f05cc0234c15873a116c6964bcd825a1a4c24b82e08daf2b5c64444eb8dae13aa5b8c253179a18ca582c39d07bd1d0e5508c150e8503de07b8c1916e22c1424a4d2381760a2c1254d1d943e21ba546c96b1519343634486c70c7931ae409880d17ad218661c8b6710c203a4635476f86da1dba053cbc11afa25f40534b658ac226720aac15516c932be144874a85ff00ac12b428d85fe0a324c9c7e9132532ae25d819517090fe652283f907562f245e585a302e605c418c883f1789324e4078d268903258c3cc43f9948a324c1d583f909022f12649ca4503362f2a647ca1f1a8d31ae72f863c980f14944ff88de924f2ba44448926950f2f0c73080e91cd20f2a540ca81150e0c8a072c0e516552e3e6fb86c719250cc63c5833097073d245c14ac99e922e3a3cfcf490f3d2a5e7a38b8e8c8b2a5c322499b952e3cca4b9c99b0c8921867408c06870b0e1472c400b870a002a052c0a51cad1fa60528e588ccb0294005429792e6199207bc29701ed1dee14b877a8e9f08c4575843681af02843f440d581ae03522f9c861057d0b5616a85f28d4f0eac35345938e9e164a369c6d3159130766918bca812f025c5e547498e9234725eccd3d17910cb61968bca8c2703b43094335866a2f12512cbb11449138616a84e0819303b40644a6d972e29b23fec6cd10321ff43fd4b4f94a2358a365cd491791130e36584c290f32d3c5e5401f92be21e200dc01f003506466578bca8273064409c4b4d969a2f22523c9611a1926866478bca90170e7c4d0467d81e6291a09ac67d179102d605a81348f7703343dd427b95d609ea05cca231015006605c801888fb0eac23e49d195d630720f9c1f317851ce64538738915322a44af89d092bb22944ae4b2f948a3392584c96914310cc63c6833094630c2c4ca433194620cc2072c0e50ef5172e5e2841b0b95294e5e18e5f0d7230da4d5c59916ee2cba4c1c74701a21b4c3418bd892af15844c148c59112346a423c4b9041509fe272827e826b0c3c09a46a7873a359426b429d882a0f7a0f6c8c3118a05d20bcc52502eb237c497847704aa26ac0bc81750c0d05ee366817a83432ba4529417b978a171c5e485d3061a0d6450a83751abe063444485bf0b8611e46358b6b0d4e1d7c4ab82cf02f61aa45e4847907a227220bdc17b034219d4276417b8ebe11e4584812d0d5212741868bc919560ec40bd8bc90762159411685851ad6340a0bdc82315d205ec39d8847112e07b414e82c5046e354a655c4790d5227224abc561057e254c4ab87bb074a359c574886f05c6249435188c519560a72353c5c30b7e2dac23c8d5f1792174c0c68bc307a2359c15f86a708f2)) (q (ReplayFast.packedGroup 6 0x1e5c3ce846f08fa22245e186ab15d2135c36882fd1afe2f040d08b6d0d8e37dc72f8f671e4a35a43bd8e4b014a19944af88cd0f2e1e742378ff51c1611cc7bd878f0e7a0f5c63389f9017a3e945028345143e120468e84790b3e19fc024447da00e33ac1a08fa5140a0c6c2e084f8884f2f0c5e2863305122ba435585510a6e14f45e18b6d05121cec262847917b6248c0f987ab08ee2d841624401880e05845e18acd02b60b1c5b78909073a11f45a78560868318547888ff51ece3c947258a5f1766157c80c84250a06109c56286bf189224cc20287a308021d041eb87c70681157e52f84950c2a3c447fa8f671e4a19bc36e8f7b043a1e3c39e86d507ae188c05ecff519be3fec546855f0e821b74496821d0d7e02f2500ce4b0d12280413f4b61872608dc44a4aef9ef61e3c7c187a51545257e3bd8b2a8f83297c2058623127e1dc481087c1079d241e502874891af2f2c4b08b609123166451686a909be229c44847ff91161f92320c7c70a3a1dc480c901b079e109c32083048fcb2dbc48340858ee2021221ecbc9087a3362337cbb32042161c3d1805d069a3fec311900d0cdd12be4af84ae8f1b0e1c57743479e223dec79286c701790d0e1a1834717a91b567b38cdf0e7a343434b464192662e0a051c0a310be1902042c7c1010905d644481748c832f2c5e48bc5033619ea2feca2d11ae137a051c0a314922f2228ec7c7152d059e7b7878c814730b40b38bc101462f0c5bb874717922f141b68ba517ea222457f8869031a0c3c1858475160e08b42cb83ab14a205bc23c895319e2263428e86d5196a222449285fd08ed18a62cb84de8bfb22245e2836d17862ddc2c884751352273403885fc82cf059c54888891782028c5e18bc9178a2fd43168869031a0c4423a859708ba2bac4448bc316ee1d1c3ff898312a6119443786410d1618a40e487e502de2cb25facbc1178a028c57f8bca975f0c141e7403d807a1f1c4fc8473200d2e0e02e85871ff622fa0b3cbc902ce05b45e080a3133e2f1252dcffb14b52dd679286150f392d9644188ea8d1f3c44347478d8f1e3e0c1a6878d0f6e297c3b88bb3010a40843e04ac9911a2a8e1a68a5f0f6e2ecc54bc77120420f3c3e0c587060910067cc84008c47188c3e04a8d8c46404a4fcc9f90f81296e4fc90128f4b3e247cf478f9f0e1e923c6cf871f3d1e2e3c5878e8ccb19943c6400b80161e323b8d0530ee10c16829830494732e5c5e549d193a202024f0c9e1057d255e4ab8bca8153004c05449d396ca2f2a4bbca8d179506a60d48bc889170e9424546139a8e2f222c9c82b0b250cb64b0832c81db034c30940d181a203b45fa41d9873a0762064c0d1019125b61858784889725b45e443a3982a2f22138c44b04e104e61d181388f7b1b443de4063861e018a21cc39d08ba10e2241c19b090521967888864900f22945f0464197862ddc4038640921b0eac2d1468f9e3230847b7452393fe1a3a0a3c523028d10ce1188432920f165c4d3465b969e31ea2a1c54f1165128e656865b0a8507f65e5830d03f90e06015837484d71104251838104d52366118844512ed10e62218438913f3c44792861518bd219678c8c20909f28541b488a3156904562dc811515451e9e54b8a3915911d466ca86631b25087673b821d1ce91b2e5e4845d073a1b2a0a0c14118f119467888b4b0ca22b2238cc9d30f710126024887709bd12065bb859709010e7e1cf890681df2f2c52285610f4d033e4ff82f48197150407785710e322f2c2df8b090b1225a45e4816b11b2200442f88650ea22dac4448ae910de2f0c5e0829316d622245e28541113e196405181b1019e032c5ab80d68ea316fc3a88969109e19d42c48b09178628bc413489f92022dac444840f0e2e2a82432cbc902f211143dc88090d4d1c66077851701de2f145e48b950b122f0407785bf0e321d445e28b9510ca2c6c402486581de16fc0b58bc5172a1ccc4328b6b10be0e944448179113e08c438b890c913f3154292830d1002227c5f048d994b62f22403cbc316ee201a077cbc501de06743a9867b1791235646c88d49547045c5514ac795a21bb2077c0ef17962ba45638a51149e31ea563c71706ed07260e48c3c81df2f240778bc502f6066c33d40ef97922f140778bc9178a296c5ca807f1a7503be38c8bc316ee201c42983a5121211dc0b583a5061a2224077862d01361192077c95319e203ba432c73310c9296e0b58a9088cb2bac232892494970504601452f9cc214bc5e149d387e210c24aec02b0b012506141802b04ad24866078a8691ab2f1446a8369057630c4304450b816a142a483c30d092e292a474c01716e9230e6098ac89183282449588de913f28541b6810a810f021c4c0485f8b8e217a432c30d0a4a2194077823119e9219645288a31002254c1db85710b122f045f08a1506da182242fcb9706351f2e1b48c68827f3c643e54131827e04c4376452f981e14ba42dc89b1899196609e86588f97266c5c14773979229fc4a0476f83a6042a399cbc9074a241a384cad7180d196609886108aef2f1415d8497066d0eb61d683e2840b228c102431b92c20c6a2b1c30d06d2290a2aac74f03a5150e32c85030cc2227a297ce6901d22d9a266c4db14e2276225ccad7158e23b466582c489170eac648403f81ea274c01f435d8826) (ReplayFast.packedGroup 6 0xf3a037cbc500de0fec5e48bcb074a0aec22183af1a9e05cc39343fb87f62f22018cbc5061e00c2213cf6715de3dbc30a8c1287f701bc1fd845310be109c5e2445390be22245b58bc5031a0dd433b858112d60c2c462889b08a50fee03783fb017a08745e244538d9a26543b386e3043e1fac3a5442788860e741c78125083e05cc22544258d42248a209c6ab15d214fc418855087f70fec03743fd830e0afa1fdc1eb17850ac65b78ae911121aac23c8aaa83d72f14574818d017a2d3c44486ab198a15843f284f8817b2f141b4844305760e74582838f024a10bc21b817307d2106c15880310fa901be5e4806f17960e945e2830d107d01be5e280bd00de2f24203815b08fa1ce45748407169e07cc42a8561178202d40f583ef91122dac1d586a70806063420741eb8fce1114217415b8952063c00a815a80df3fd45e480bd00de0a7c42f8fa51ece18547928f111ad21dec72580a50cca257c46687970f3a11bc0748e0b1bee125472986c718720f2c44f8bc503e6149457488030d9a2dac44481eb0dba1e8c1a69029200e0fec4118e610c7a30ac4328f6f1756297c5d983ef1ef63e0a1fdc0bd00de2f145e4829f03e637dc0748f671c963dec7fa885f1f4a18547928f111ad21dec052866512be23343cb879d08de382c24a8e530d8e30e41e5889f0d9a2ba41a786dd0f460d3442a8d7f17822dac8149007111a297c5d983ef1f063dbc4328c2b09c218f435f85b51cc21094612851d163605ec3f941eb8d421ca455081eb0de50fbe80387c70dba1ce45a7856110be3e947fa805d0c823fec03f817b117e403432d84170ad6140c80e429f978a08760c78525169e21545e082850c6634540b2c17102e621545e080b5083626542fa809b0002331415f84df029a0594304406f9ece382c6b48df7092a392c4af8e530d8e30e405e80e90c2a3c94788877b014a199446687970f3a11bc5e483cb00de0a7a0f9c537031a1ad2037c8031ece227c2928bc500de08741f7406f978a0f4442f818f0d9a200c1ce8525095240a40f988551782060c05a829502721b7c13184d30c5a020469886ed1662114c1fe83890e62340c1058153056e01bc00c899883e73e94239839d0d8e03a45e284a91fea3d9c7258aef1ede2194615863d1cc224140f987a315463dec44643ef831a134c2d986b4853f02f45e48bc5031e149442a8bc1050a18cc68a8182843b149442a8bc1030705c40b9839d0952106c05a899505661dd41f783fb07ba32dc69840d197861aac5748412817b2f0c5e48bc5017a208c0688161088a109c3fb8ae908fa322c1d5842e81a302f40688b93171a0872068c0bd0e722f0c53485bf09fe02f45e18a690b7e2dbc5e48739178a12a41ce818315d213b40bd86ab111211e433a8aab12ae03442d88415025a340c4ca418397920e7405e8bc314d216fc5b788230d9a067c29288030e72060c57484ed02f61aac444897f08f2178c2c8859f06e22aac4ab80d1058a268c397829f0dce1a544aa863a89ff2d3c0bd847912ad11f61ce8908884f18d45348bc28827145c27c421d97862dbc366819f0a4a208c39c8ae909da1aac444897f0342145c23c85e3155616441b8802f053e0b1439789550c7608dc37388e311461fb20f9c6dd126624e4118841283071c7c3f88938817b2f245e2847d1ece392c6b4895f1ca63a2c3638e0b1bee125443088651ede397c31e80bd0ef602944668c1b113e2f0c30a8f251e2219943cb879d08de2dbc5f2902903e61b4410e86d117862f945b78f671c9635a44af8e530d8e382c6fb849510c221947b78e5f0c7a14943bd80a5119a306c44f86151e4a3c4433287970f3a11bc57486ab105222240d08d7f14021a5c39f87a508023e944f789ff17162e4464e8a0509fe3474240857f069e11e440e89230536060a10ed00715d21aac414888903420ddc6758d7f1636280434b821d1f4a27bc5c58b9113ce2814492842709f107ce5e186330512157c5e18be50c660a247b386151e4a3c446b4877b1c960294332895f119a1e5c3ce846f1d16306c44f8e5f1c1637dc24a86c70c7a394c43088651ede40a45b78ff508e62ba43558829098a1cec2a88d7f0a6e14f450084790d2e248c39f81f30f4a1b7464787a308123e941a689f900ba3fec54688bf082e40743a28c570e81157e57486ab098a314c2a8447d82c2101c56682c71786097c1278ae908fa0e74484447d8a921aac2cb84f8884f00bc2cb8680843b3d9c39f87a514be3fd45d98f7b043a1e3c80c834d158a1902200c4731ece392c52f821d8c2a3fd47bd878f0e7a0d3466f89f91ff62a3445f8417203a1d143a086dd125a087435f8346817b2f245e284a9017a005420040bd9ece392c6b4895f1ca63a2c3638e0b1bee125443088651ede397c31e90290ef602944668c1b113e2f0c5e486151e4a3c4433287970f3a11bc7fa8bc5084e22947d2847d15d21b4463982fd178235fc7bd8a010f1e3e0c34b834d0f4a1cf452f8cdf017a3fec4fc8a8d08e6401c3e3447d97862db435588a711461494319862d05122bac39d84d7098a33c423c885917b6248c3a585f50c75109e74590291792109c7b38d690ef6392c052895f119a306c44f8e530d8e382c6fb849510c221947b78bc31cbe18f436882fd1afe2f0435581a114021a5c39f87a515d218547928f110cca))))) (q (q (q (ReplayFast.packedGroup 6 0x200c2928ad70c6e1ad20b4c169179109c62dc882b04e105a605e885f017a01bc0b482a395d229145ee840315620f545e88bc3169e1ce410285610b42196c1db856b058a2bec67e42718b1e191c151421d92fa0e520facffd151a09f43118a9683c31ce410285a110061b342928ad70dae1a141db8c7b0ac215ac25c886d064600ac2fa4169817a01bc5e2802b02d2066c18683d107622e145e184b709622f94076816104e207820b4c16902c211142254169978a05a405e8bc1105614fc516857d0cea16c4037802b043a0dd41858995066107860f08a99004310fc010843482d302f4015806f178a0cf40ce818f1786208c0b4863512e207d20b4c33d031e02f4037816917890cf605e802b00de2f1419e8afb1a4e18d46258971051207d2150cf6f15dd07d6102873917862dbc366819f0eae29a456b85250ac203cc15f8b93171a11dc2cb85690d0231fc15083410a6e1cb43f185570cc207d21a0c2c50af2131c517854a867b02f4015806f178a05a405a821d06ea0c2c4ca8330843b1b344018cfd0e72081456b85250dae168467d898b0d0a1cac3978561057e0edc2b582c508ee21f443688db031a284c50485f507ee14545a8814d13622e4c5df89c503ed05a601580ed97861d5c5b7875f10461b344018739040a03cc2b082bf0972165c0c684c6817b2f2405e8bc51796066c33d40bd82d2087405e806f01da0cf41a08bc281db2f044b8853f169e2ba406e80ed0bf90d06142818f064e2f2219ec97117a10cc65e4839d14c50cae35f8751125905a60b4821d178222944c34169817a2f14037821d17920da405d832b02d2063c1428bbd016a13c468a86d102e626544c4841b055e0cf41a04169843a02f45e2806f1792258450f8a0517862f443ab8b6f068e05cc0b8841b06620b340358169110606643834347817a01bc5e48bc317a2110c225434192c2287c5748cf316d623143e4842500650cc60b9899514fe00044b687ff057d0cae0378a44843b2f2405e821d178a0da41958bc110a90cae0c78bbd016a28c45f0421d97862f945e180bd178a0da403780bb17c22f4433b830b132a110c2254169940a31d208bca050a4a2b5c45289ff0a8a1a3428085c1021502f605e8bc881e7045c0798bc316de15842c8889d191a15d205ec0bd02c211145e284a9002a01bc21786b108961b14060815b17a22f0a05ec06f178a2b5c29280bd140a27fc45285af180e2ad42bf8a8114ee299c5428545102a2034409821d15da1b4442c816903361e4c1298289094a05945e141698da2229446089ff06562f0c0c78ae90caa1a8423d8aab02d215344778793183e094a10ec52500de2b5c05e89ff1502151440a88a5156a281429181eb1786063c10e828501760942195c5730aa611ea10ecbc10a7e16ec51383fa83d71d5c1fe416587a2114c10e40bd817a228c0b286d110b207ac0c78bbd065507ae5e186ad0d562f0405d8633051213120b2c0bd00de2f140f58165065507ae4538bc517861d5c4a98413178202ec0408a2f0c5102f603780bd0da20d040c78bbd065502f60378bc5017a059419540bd80de149456b8aed15d23e947b38e4b1ad2257c7298e8b1c1637dc24a86c710c221947b7827d0c2a1dec05288cd1836227c788833116ea11bc7928bc31cbe104c63980bd0c7a35fc3868689022e1a5c2da873f080a1e9466f902903d50d065e184130d562f0405d82050c66216414484c4865721545e04165831e149456b80bb177a0a141288d15146a1a140b241eb94be18547888f251ef60d1c36e878f0816188c7fe8a8d117e17c461940bd8a4a2b5c57688b70656219c23b853713121cb42fc855680df02f4037819d178a19ec5e440bd80de02f45e2876b0ed231ec4428ae90e721b344a9802b0fc20d3c5b58561031a21ba05ec0bd1791060e38e8530817b060c1d78183178a07ac05e821c85f31a9c2a341eb830607ac5e1418383062f2214fc88509d9060e229806f033a2f14171818305f20e7c14f42f980de0674171818300fe01bc5e1819d05c6060c58f90291ad215cc5028fa506810b8e12f82f8830701bc0ce8bc503060a7c27088551781060e0c18fa500de2f0c1714183a0521494037819d178a100414f885503062f02270c52503050b8e5028763012615cc3b28c830a4a22944ff857f033a2f142548a1f17ca220c2d6892909da0e742708b8b17222c6457482b107a60b8c20a83dd1a621f5c4068d150da226cc65744e19106229450f85ad125628142928bc509520e74574847905620f4c17186e50d7a105414c84e107b913b623c847c89c331ac6984183850a2ef468a8182880301bc6b48bc31cbe2f941a08b1909c2382c6fb84950d8e392c31e8e8b178a104c0f98d7f14021a5c20044e18d56272223ecae90b5510067b3877b1c9602944af88cd1d16306c44f8e531c1637dc24a86c710c221947b7873f0f4a0cc45ba846f178a10040f943419786392c4af8e531ece1dec0528e8b0662233460d8b7508de1b1c7058df7092a397c2098d7f17821aac574863d10c221947b7889f178a07cc50086970e7e1e942009007068233aa1d7c0bb178214fc5e28369018202fc22186c5071e2ba40928a59083625b46a088ae80df01bc1d7445381762f0442a403d9fea00f21fdcbc11a3228fa1d7c0bb1782215201ecffb151a22fc2c38305007a) (q (ReplayFast.packedGroup 6 0x2f245e284a9108a149400389ff009601f42de80bb018202fc1aa8351114a2f0426e8961021229646928b69132a0494119823104a6237440a82bd0c1201d419b400780de2f245e28d690ef6392c052895f119a19940748e0b108a37dc24a8e530d8e30e41e583ff031e401c254850d1d1621843228573178235f44be827f1e36266c5c4856f018202fc2cf8b4b0ca2105c150881503c62f14254818f00de2f242868e4b1ad2257c72988450d8e382c6fb84951d1621842b98bc112fa35f413f8f1b01d21dec05288cd18720f2c4cd866507fe19145c490070ade030405f859f1696194420b82a1102a177c19785bd20523e9415987750ad21b0c021800704ee08fc47886b0800f094c368806f17822054175818f00862f2403786c3178a12a4197852506be2e741b5800700de0bbc65b4007831e168421b83db08aa04b45ea820b000d078e4ca857d056d04264ff852500de000415982cb16d6288c05c808f1136216423c82bf043e185c4a188ed13f6183c65b86ef102a01d42b6407d831e12a40378109031e01bc254800105660c2c15582cb16d60d1403e88150cf234542ef80510da20a140018bc10b9e288c05c808f113611e415f821f13b2250c1628cb703dd01f61a28b6b13fe14940c7806f021e27ec3048075042e078c1c6828500fa288c30d89a683c72f042e78a23017211e430b41098212205433c8d150c522652084c04b0bb62f042dd85cf13fe14940c784a9194a0c5c4fd80750c9e085c2fc830f18760d4c4ca85a319e207a42968633011a118425284410432082c14681e307362fdc1a18109083517e603a818f09520d1451185f916d61b444ca82cd0b6219d44e085ff0bce0afa2fcc5a319e207a42968461094a11042fc820a8c5301ac47a85b08bf30e1c2f8c36306c1176e0c780b5132a2ef203ec07d13b60b02087cb6b0a4a17142e089e910b211e415f89a71a3627642f3894309fa32dc49c404b93fe14940c784a910ea00ac366880319c227ec6a28217068a176c5b5802b00020acc18582ab0596012c5cb85cf0da6043a025cbc1071a0a1402545db8b662f041c680b5050a26540258cf1000a074c49c82c48b672e5c2e78a2316ba31941dd410f81720afa025c07d0582012c087803e8b4310ec4788cff041604b4003c6bb060e01d439880070c1d15a67bd90071fea157c80c901b158a3d9c4998f6f111a3e0c198441780de2f245e288451bee1b1c705850d0ae62f044be8e8b1c9635a46be827f12be394c24a88611e36401c074877b014a233461c83cb133619941ff8645171215bc06080bf0b3e2d2c8148fa51fea25ac186841b059e2dac2af901920362b145cd42a1817e03048148fa5031e401c2548ff5065e0a8419785bd205215cc5e08fa5108a14940c7900709523fd415987751ef633bc3c786470c920d3428187b70abe1b0c02185a108aa0ba453e835f082e0dac368828704a5105e63b85031ef60cbc7d28525031e401c2548ff506be2e741b5860900ea085c2b487291266223452f8bb32042105c80e900d1ff601747c18f6f1ecd168621b8cb70c5a110421d8d31046a33fa150c995056e2da42d1852d024a08cc220846104a6096452e86b700863d9c150459f8886349421b830b0eea161e1748ab68adf40a47d2818f1fea02041c3838b0b0e2d2c2b786791a2a05c40b9827708360d641b586b70abe010c14388f108aa10da2b7c587169602041c390290ae62f047d28ff50ade02041c583870a4a063c254830b0eea033c1ac82e9062e0dac21b8cb700ea167a2b7c5a1061a0c3c2af89952032406c2b781e90c66108c22082868b4302041c583870a4a063c25480cf06b20c5c1b5807505e610dc65b859f8876082c252458794c20dd433b8a308afb049469441e5831e12a40f245758b1e18aa2b9c0bb15a5079633c8d15132a01ac2d881e5094914367d2806f17922f1442285251ad21dec72580a512be233433280e91c1637dc24a8e530d8e30e41e583ff200e12a47fa887500561b3440180811ef60e341c38bc11afa25f441580f91a26333c32285030a1a0dd433b830b075d14367888f1913362e2481482fd0f4e157c3c78c77061a14341a683590c121edc1b580750ad21ca436e888d14be2ecc8108417203a40347fd805d1f063dbc7b342fd9ad21b1c037838d178225f46fb8e0b1afa03e47888f191696176c17e8e608abf1e9c2af4569832a1bcc376812d196e076c22a88468ac70e3436d80808abf2bbc450435b870e0d6a2a9c62f0c762a82084c047058101f65e0810900f915362e084788a8f21643de8531910e16aa28ecc1719a914060b0825f132d13fe2ee8ac717ad13861ce845b0c3112960ed86bb102a34c2148c7630521114e05d8562843b35a45e08d7d043910fe6b48495014e30fc6fb443598222b22053cd69014d0f6625483d8884b316c5644405805e3112200cc7305890ff6515869487f7202c5e4844516fa112a1fbc5370d5606841eb86d1154d0f5e57486ab0aa10ebe4ca8a60872b2ba45228bdc868f2ba438e434182e21cd219ec173018218ca09cc17102710c8e05f83228663297c7fa87a300ba0f5c01e432394b2265409c41698b82167a05ec313062a2652037cbc900de2f0442a406f817a2f140b4806f1796066c24e830d107e121463183bd077e2de42c18bd111122f0c65c8afb031a) (ReplayFast.packedGroup 6 0x51c004886518560a5c6ca8d9314760cac32e837d1591051e0028b6b11120cfc42f88030a4a12a41d2819518ee0c3403f8be10f7228541b1836b046210ec3058609108e2c5409686eb094e051c64d837b12d2056a0b3cbc1000a0cfc44481670b8616fc2764167800a2f0419f8a69026300145e0833f026222245e28cdd088a05645cb862d0f7220241d484d70db61c5c4e8415b839209540a68c7e82632f04002833f1006149469987f702d602ec098815b178a22245b5862d031a17d45758465062221bc46481d282b72f04002833f10061fdc3fc813102b608c44448525030234cc05d816b178a0634678880911fe1a9c435415b8a4a1dba098cbc1000a0cfc05d816b0fee200c292862d15d6056c2a585f511722f145178c0d0622074c0da88c511fa04c45b584fd0e2e2a820adc00517820cfc0b5862d08c6115c45388890a4a1fe4401860b0c5a2f0405d87f7171a2e4c5cb8005178a12a4040818d071209ec068818f1282098c52e820b05b62c5409686eb0de62b440fb815103e2142209ccbc3057e28f43528192810b0a445e140099fea1e3c1a6900700123dbc4468f830109049e13182fa824b288c4b08cc682472f240b58a90823f0acc52c410f857a079a084cb97071a020207fc6490e5a326207cc0a50cc903c657586c0810b297c02e8bb31ff61f1c45f8084810f23b400a405586562232004d0071fea3e3c7c88055139a0df47b38166800b00145e280091796066c246400980de2f245e28005010e001c22d839d196e0e8429284a9068210dc0298a59088210ec0cc830f00d6020419784a50716082c0044087800a2f240378bc5010e14944ff80f901e204e42dd839d08b60e8c42283a114b2121c65b805303ca16c4652831703a6259433a86990af2330207ccbcb09060c5418989950c3d03c60378bc9178a001404385cf13fe14941ce845b07460e844698cb7132a0b345e1896116de0a4403c82bf11ba07e46a5409d86d200c2043c005179201bc5e28bc1000e021c30f83a1016a2652043c06f17922f14002809d17862f045e28bc9000a0e74037845b09521494043817102e625845b783a10176106c65b8995148601ac2d883690cea229450f89c711e6269a04ecbcb09060c5418989950c3d021e5e4800500de0e744694053932a18b2025c5c50b82006c01fc531057d006e2e2854c802b35345964005978a2f2400d8005002a2f0c35583ab1391006e5e5819b0cf500560028bc30d562db400a801b0d5a20c42578345052221fc4d682bf02fe13744768122803700540028bc30d562db40378bc9178a2f0405d8a6d13fe14941a2801b002a0d140028bc317922f145b68109178a01bc5e48bc1017605c40b9841b14860d8c1b583690da200541a28005178627fc3558b6d00020acc3ba82cb01f201bc5e28bc902e205cc20d82b305961dd45e080bb14860da43688005002a2f0c292838d0d562db40ce823b01e22ba45e4806f000a2f0c00a8bc101762f140b881730836290c1b482b3059600fc528881d10660d140ce819b00fa08ec3ba800106c60dac36888450a4a27fc1c686ab16da2a8402582310aa607bc0298813010e061c3f288ed058a27945258720810f0afc03c809d180e0b14140808681e313142ce873b0cea03c42a082ed01fe244c65b88ed023e0b5a07cc0f9108a14945e080bb051234540488345108a14944ff8bc1071a02ec550804b0462154c02940f9814e2ba407c4109932a16c433a8798803729840dd8cf10c66154c14484c500362f0c35584c516da0004159830b0596216405380f88037006c5e186ab098a2db40ce88b50e760b1c47684790e4616ac443885881f31aac44b8a291542103c162874313ca2c8c1ef40a7978605fc4c040918e9e1c0c376407d93e617140b440538a4a27fc376810f1a8a23b2025cbc107be10dc211841d08c20bb45ea833300a6354201fc81d1066066c0ce834516da16ac4ec8a9508f62b843a78b8b13ce27bc14c8d1b180e009e13a8bd680371e4c40a802711da1c8c367885908f214c200ac005178601bc5e2800708262f02004cbc3178220c43568b6d010228bc48782910b3214e44e082be800f02ec1c68080800b01bc5e48bc50952063c00383ab074e0ea46218a59002a006c4ff8525000a173c2dd804b0bb62dac4b08a23174e00245b5818f0da22654166806b0b6219d431589c102060afc2f3881511ea3452004c1bb0cf23064218800913f619ac0c1864d0c961a843188af300ee0a6c3008ab91ac100164ff83a7075229640c7806f09522f041c680b5050a176c36289951196345425086cd19c2011c02781bb13f6351410b803f0cc6122c16087e1000a1b22025c9610b65006e0c7812b04be056c6708b42802b2f2400383a707522964621806f178a020400a830f132a0bcc218401581d235a43bd8e4b014a257c4668e0b178a063c0378bc9000e0e9c1d48a5915a6029c7298081070e0e2c3638c39079619941ff8bc112fa35f400a8df701f219142728fa5074a401c7fa8375019e0d64788836b1e32266c5c4801b01d22d2c3448e8b0d9a0bf200dc01b1a2a09dc81486b70abd006e2928bc9074a401c5e284a91fea0c5c03a90290abe406435b83c1012100561d383a914b2063c254801502c2097c093815b0d8a06ec60c801b10ea1b3402382c1199e2fc2003c18f00de))) (q (q (ReplayFast.packedGroup 6 0x27d450b84ff167626e458189cf0e2a07e210fc51104ca2f7c05d86d11926203c29281ef0cf6111c1d28497073e2de468382d100f208642e289e900360afc4f0888710f60af444d80868433203c29281ef00f2324c3688d450c1201d45f4899500020acc16582bf002a29344e78a030df61c143a141f988d20b120fbcbc9074a085c0188bc51792043c0fb81f90d860e941868447096616241688125065e086410f81710b7a29640008621057d087e1ac836b050e297412842198a5a07a4220828714ba094a10bc455087610da0fcc8750ea626ba0fbcbc90cf62f120f8c48f09661212087cbc9178a0c340fb8bc1006207c45e1874d071a2f7c05d811b173a2dbc0af8d07170e324c407852501f60b7443983a5092e041c575845b08c21aac1688079009627d44fd8d450c1201d408786d1085223dc0fc8ac308d20f845948bf883f30b1447688ce821f2f1424b83a5061a111c04686b303d223c404c810e820f14944078bc302be121c65b834b1a0a24e403c822510ba041c16241f7806230b20f8cbc90cf62f120f7c57109b1016e39f805a83db31443d241e79ef61e3a0f1c887166507865e1875f1051056e559883c816328b45e18599111226a4412875f036e02c40ad8bcf1121074e394868d0d9a1bd20e4c25f00561b7a0dfcbc114462102018cb870061064e5758bdc82db001c48f806e80632f145e4867b178a00c4002830d03c103ee5e0885f17bd00c65e28031179103ae6b4843f034a024e19f8e0a8063024c002803100de03ac1e888710b7a061a075c19317ca2f0a018c0eb006221c40b680bf186900c6075816b0062064c0498bc301f603ac05f80c1186903ee04081ed145e15945e1859916de270407d85b70ab62d6462740fb800a2f0c522890f123224d2075c0310326024c0028ad70a4a07241e880eb07a2001404985bd030d03ae0408a2f037e16dc0758b6b0512189c68a89c117f61512075c0fb01d507265f28bc2837f00140c3c621169e03ae10285fc8063001401883d1148a024c2dd89ff03262b5c29285cf14462dac10981bf01d61b445768103030d03ae075800511522dac522821312c2288c2dd89ff0a4a02fc06088a506a212f441d89f515f20af458f8bdd1a02126c03a8c288063024c018800483270c34049800515ae149405d833f00de033c00385bb03920f4428882850da234545228b6b03250726003803081272f145e4830d178202ec0028ad70a4a0cfc03780cf17be024c1e88511050a176c3688d15000229145b5854504261a146238964812700145e0833f178601bc097830d17be2b5c29280930ce21b4457688a5140a213c0f585228127024c00241bf8cd61a342a2409396d6291410989ff114a14846798395058900c65e187570b9e024c4ff8030830f309c617858f030e117a0c9c21312c9061e3428d0e830b2054401879280631ab465882bf03f213ba002c005001200c45d08bca82d3040c55f816883072f0c0748e611c9635a46be829717ce26d20bbc7a102df3fd428185e5084905b6141833c82d324ec081414d83f22a7a091ca2d12ce2d9204ecbc505760272018c031024600240a6800482cf0e744d2414d828e1f340a68bc916d6222451684431a660f0c57583f10d4e141c29a840f12d60e045e2414d97921f341d484431a560cfc1e1816b14b22bac31982890506059c5e140318012001409180310dee2bac3658bbb17920ea40b781591a562874516888916d61a9c201850704f614d40a68b97081e25ac5e2802b06e905365e4850114b2244445a4031829a048c004800502d21d6c40185b9006105a60a68bc9075200240918443000a34ac19f83c302d62964575863305120a0c0b38bc280632f245b58889145a110c6958525178a12a415d8369006208b45a688090e321a9c26b85070a6a103c4b5856111aa06fa0b3ca2d09ae166455686a90a76137a0a6c0050f9a0022091cbc9000a00240b3812310be2e845e08bc505760da4018814d074e0ea436d822d07562dac4448443152206341ba880912d62c1c35387690ed6254c437414d8012001422187b8827b1dac4b486e2824700140b380090f9a2f241ce8bc1075234ac36d8c4307562e845c68b97100614945e283750246107c040896b02da28bc4448b6b09b606d431688091a362bf44e883ef053623fc09e89d5117a181c5ad814d079206120b3c00517820cfc5e4415b966a2f0a0a3c5bb0635043e0878338801300145808009000a34cc42a4131874a1222004cbc900122f2c5e2819b0cf5046e1c485f080132f245e08005067e2f1400484070262174c2e385c30b7e051c149811b016a142c5c0804d111205640bb8ae909f21abc38b89d10315051e5e08005067e04c42e180d082632f14004800512ea2f0419f813110be0564203811b0db605bc404808106ee1c5c6064131800a04c45e0833f14d22f0a004cf6702622f04002833f1afe401c7888ff51ad21dec72580f9014a37dc07b90291ca623343cb8f7b10be3e940b38bc31cc22a1c0748e6912e611bc0a3817b00122f04002833f028e21d45e24009913e1e3c004886518560a5c51d832b0d7e10d20a3cf671e2235a43bd8e4b01f202946fb80f7119a1e5c7298167150e25cc2378e611cd22f0c0748bc1000a0cfc42f8fa51ef640a45e281311afe401c7fa81471a6600120a3c89f0f1e) (ReplayFast.packedGroup 6 0x43e5e488d308b61b4465e4049806a0eac4844035806a3e94745802117963c446b4877b00923c9430a8bc92052043c6fb8b8f101e1b1c3f4866507d61e740a080eb18362e6464b814b009221520a5cbc11afe2ef4142897b01761b441288e0b11ee12547bd8ae911122f140f986dd1ece227c44683311f063dbc4328b730a5e28ec35f86ab08fa104426b84a90396340c2ed4141809218547928e8b1e2235a43bd810f171e1fa433283eb0f3a1b1c6fb9029179200d47fa8fa500422f2c5e18e5f14a61d345f28c1b10e62e647b38e0b192e227c24a81e7181e0d3451988651ede07b452f803d00b620a434b8d7f192a0cac1988f7b1f0503ae6b4877b0fd2199c0758c0e821f0124087826517822152087cbc917862d541714049828201240108bcb0b12043c168811f0d4227220a0cbc1000e2f1208fcbcb16d6254c5cd84dd0ac1043e5e48bc50a4a203c1d0845b073a187c2438341196e05cc3758a5908360bd43c1893080932f240ae8845074e296417140319ece3c6409f8030806b043c01a8bc110aa324c5e48161088a1ac40ae8a590c5a0bcc024410f99262f24222816117862f441ce842e81f7203c349842a819f2f2c5a28b2e81232abc438404981022f1201ac265177a1b4411c40319e5a109a010c049006200d4010817918fa024458d83fb0d422722048c09117722f12048c3a5179102363a387b10d461f12024c031006a20040108bc9074a02346428b1d009201fc0488bc5061a1db406784bb0cb621542b8856b178203ec50a880708fe00ac1c940fb8a4a1822067c031004200d45e48091011a2f0c584804900fe2c6c39c87488123023401a817a809300d4010808d00622f241d28091178a0c3424b88f900910246010808d16222c7401a8c85172e00c44008bc3178a0c3443a88230056033c040852501f632ec3188324809305ec5e28b1116362c74048804900560422048cba7178200ac084408d979219ec5e24049978204544158ac0806b0084048803500922c6c5e2839f15d235642014049979200d4010809116222c6c58e808d006200840488b1d006a2f2402483a516222c6c08786d102d605c40b98319178a125c1cf82d1028214944078ba70206047c2dd855b06ae221c51789d9081e269c3138d12823f24f4677811f019d05065e08007017627fc4f98218821f00d4018802101222c74588851117820b445cd408d811a05c40b98319178a0e7c42a88891782276405d81f30136103a046c51117822152024cbc9074a05844214035804202445888b1b163e00c45e18bc9006a01245e1884b109101262928bc500922f0404683a50d16149440781b919261a7c2a28b0f139208c4136408d8da22aea024cbc31062226201acbc9178600840488b1116362c7c58e8031021e00d445388a310e6087c3a4859700921b440b881730632026c3f284c711f61002024c035006200845e483a512122f0c0488b1111462c6c45387490b2e2c7c3408525101e33c43be8544806b00d40188165021e2f24010809116222c6c58f821f011a05c40b983190091023610f8bc3011a28545e2830d151611fa046c477192602ec29283a511be1fc4459888f121611f40468bc4806b00c45e18165101e2f241d2802101222c4458d8b1f046627fc0af81e90da208e410f84c3006a052c2658bc5046204b424b83db057a0504489895a806b057c58d803483d30244010823317222e2c0188bc313fe14944078bc9074a2c7c0f482311646301c194822711960a244bf403593fe149401a8906844f06041134233821e001c5e2422790360b120b2c10f18022f22087cbe5178502465e4867b17890086087809100620084400875302ca149439c817907762f245e083a500fe05ec168802b18f62f142b8830d0eda18245bc8a15072622242b08807113611fa112c7db0fde0afa0b2cbc902c20e944ba842e81e31d4c40085b90b122f1a02bc2050e7213ac2b08be318f5008604880211792043c0b28bc48093026c23f4021821e00c45e1874d0042240c14480571096092c12886d1044d00860878bc300422db43558091179200c45aa8b4f12b203c44538049031a2f12078c0310122043c0108bc30e9a2db410f847715d21aac675888916aa223c33e8bc5058a0c345b040219792043c0188bc30e9a024403f80210f622dbc5aa89370d020a24425859704a221641134021979202440188bc3021e1d345b78b55178a087c01088a7031a03c45e185890522254a078c2d100910086018810f01222f24010822517862d545e2830d0a4a203c5f28477011a1b44078839308fd089e40a88f6843f2f0c2c887b30d0103c624b8b6f076222542bf88df057a08c456d8b63002a105439588ed10fa089c2d68a2b1436195a046c477061a111c25b821f0a4a0ec4046823313fe0e4c54c888f11e203c2119c89511be0af41188b6307ce1b02112c3b102c21114217402187622f0c3a68c93178a2ba40b0884b061a111c10f8b79096e2d545f28853191e02341268a9904d2008210fc48f09622d1a0fccb770d56208c3d641f795d222245ee86a107561efc65c410f979219ec5e2409197922f14018830d021e07dc5e0838d173a087c5e48bc5061a07dc5e0838d173a043c018880110ea19ec22383a50ea612ec3668bdf1a0e1fec40c882d170e05e429282d11a7e0b740f7809100f2)) (q (ReplayFast.packedGroup 6 0x255a020c041071a016c5e24041806601045e2802b02c20204179862c808300cc5e085b900920024010882b20523d9c5e2811512fa35f47308bc31f4a3c446b4877b1bee05e45c7802b0d8e1b340d287e91326020469989210cca1e5c7bd838b070e382c4b98c7105aa11bc36e8f190f42266c0b7900708b60e741d0861f086e014c1208441087623641878bc30f06082c2d3842100820bd202dc0bb0101015628280ee809b0e740d48445025612a430c82b708361dd41f483e480633dec3c78d6900622a8c02a82d48093012401980211796016c5e2809100ae02ec037804d0516349c07640919786016c024804d978a00cc0108bcb15f60a1436688030a4a24544c5806f0e620a8c05a816b027611740c5804d14fe20d202dcbc5000e01260108bcb0066016c0108bcb0066200c0e98bc10b7220ac6388bc5005602040248ccf02c20b1430f8a4516d6084a024c525006600845e58ad710061514342804880b72f04366880303a614fc13883d5145a012423b887d123a161434286fd0de901265e085b90a7e0814516857b0b2a089201ecca10c8500d618582c880672f2401a8005006627fc452852115ae00845e5805b006a00f401a800500922b5c01988a5180e23cc29289ff0afe230450f80211796258408b8815101a204c28a889b0a462bb43688b21049900f6037833f007a2f945e1405b948a2dac67987c90ace1a84291403d812220d2019c049006a3d9c0758bc301d23a2c7258d691bee03dc7298e611cd22d9c01988651ede3e945e4806f12f62f044be8d7d052e1a2434b805b1e221dec05288cd183604fc0f68f19133603e41f589731712079c010803d006600d4580806e807b401c814803c806700845e58035000a08140758bc301d23a2c7258d69009237dc07b8e531cc239a45b3877b014a233460d8f111e32266c07c83eb12e62e245e28f67027e079c5e48fa5000e2f044be81831ede07b452f840b1ef634cc70586c7043a042c7b3873d1ede2f1402d81ed14be2b5c292902903ea0e8430f80f50e821b440f28f8f1f222bb44c480328217061c5a7855a81eb0e8419140eb806a2f9405d8bc502da2f22043cb6d0c1a021c1188808810f27fc45285210b1a056c47240499792058417180c1017e2f6201ac021179600d44ff89610092021c075880f0a4a07bc5b580dd0216351442a80f517821b445de410b911227fc407852503de16f42dd8bc1050a083c12585410da206c40fd80f5901e23dc50f88a508ee323c2d68c5d1106133c15f868309e503ae043804904ca21545e04087809200845e5803512c227fc04380eb101e14945e48a0b1a8a07bc3048bc500ea2dac168807901ea2e440878bcb1792203c4ff8d450a4a07bc16880790215043e0418bc113ce02ec5de838d09e205cc20d8be9132a1b1400082b3057e0b2c50189a70a8219d4413408393fe203c29281ef05ba173c23c808281eb2f2c168807916d60b74292880f12c227fc04b89a113ea059408781250d9e280c1d58a2f14421de45e088f7139e15042a28653063e02ec16280f50e9e11a40a8410b873a14940858612821f116c1ce852513fe10dc085c10f164623b2075cbc9108a0e9c0ae8a5905c5020e5b58a0b01d6020c443816913b1021e01a89f3004200d42e285c11796258404b404980422f2c01a8bc302be1d345b78049043e2f240a18a0502961b4442c8087073a0a7a043c03500422f2c5e1874d0092047c5b7821f010e149440780bb143e22944ff824b051224dc08587f1111d052e502880f143e22940af88f708ee223c2d68c5d1106133c15f8907037a13ca043c021179600d4024814b178a14944078c9317862f2c5b7874d043e287c452896113fe27cc46b84ab075605ec36888f708ee16b4471887d057a021a0bdca1f114a27fc4658289126e11dc44787f111bd052e5e18b6f0e9a087c0a1cbc310962ba449b8c8e809300845e5803513fe052c024880f0a4a18240a0c2d117861aac292880f17922dbc3a6821f02be25840a1814117862dbc3a6821f0756310c66b85470efe1e044bf8bb50de505060a08aeb007e1b3c4e788f7058a22045508243046e146a01fc479007d05965e589610c86025c4fa8b3b0f021b3c5d6414397920e7422d81408093008401a811f02962f245e58bc316de27fc0b28bc30d5605845e5874d017601244258cc915c625fc5658ce50efe050a0b2ccd11791052e0108bcb17861d3401a896100f905064ff8106823f2f945e140eb93fe203c29281ef19d100f652f840b0f8209f401e404982c233240dd8220806b3a2c0108bcb1e2235a43bd8fa5006a0eac5e49029009237dc6498b8f101e149436387e90cca0fac0a080eb183625cc08f8f250c2a2e6464b814b01762ef443982850da2382c12888f7092a2f147b3889f16d6215457481f31afe1b747bd888d06623e0c7b788650a5e2dcc3558a3b0d7e16d42ed84a903960acc52684d11585052e5e08854823f047c0038bc4823f0124407803500422f2c5e0858908f2294436788f7023d05067458f111ad21dec0248b8f0fd219941f58c931fea1b1c6fb8bc920523e940108bc31cbe294c60d897302823c9430a8be5173221cc64b8e0b092a303c5198f1910ca1e9c7b381e71ede0d340f68a5f007a215402d8d7f0d2e325419583311ef63e0a0a0c141000e2f120a0cbe51785) (ReplayFast.packedGroup 6 0x506502813f979201fc673413d979201fc3aa413b84fa3fd2005c385001504560f681148267147c07f4131881e2aaa095ca1f0f3504965e086470ae904862dd8944823f127c62c834e822f0a244c841159ece3022089c65909c5034e4768d210589015e15282b500ad033606680d3053d02a600680a88223408c659410fa04232ca085d0290ee1041e3cf878e81f311bc3c740f7981e199a07ac3ab085d007e5d8801e81df235400440ed8e8e07e2075c18f039103a618e8b1481b704c45e540cb88b6064a064c13d1795024e5b584fa81230d045e4408d861a25da043c01111d101f60b889950b0635b200fc5f3057e0b142c8801e80f30ec44a8406997962cdc5af86bc80b710cc101405788da27dc4fa405386ca0d6a027c99503b1013605f8676806b0abc01a404992d625841ba4021809e0084503402994fe29ba010c2d905ed005628f866a801300540c78008802b00540cd8008802b2f145e48bcb0052005439c80d11786008402b839d16de00240ce8ae90d56145c23c80e91246111420a850f025a03243f6856107a612b460540298012066c014403d988e0c6a014c0151ad20124010880f0a4a00f40048bc92052324c0c78df70d8e00a45e582d115d22f1405d81f316d63d9c745819d178628cc10f88651ede014c49b88f701b61a2c587881d10661c3c2cb8545157e254c02640539ece3a2c3bd8df701ee1fa436380290cce306c44f81ed0c2a3c94788866507d61e7423786dd191e3e941988f7b1f05013656d8542809301240c7800880932f0c5e48ae90d56135c484404196de22245748a450d5607cc586403d8012063c5f28bc2805303dc6078093092900565e48029178a0084004819d034e06bc0d68bc3007a14944078041074a125c00a83a508b60124685401596ee30b4355821f1782001c4ff815f020e2bac02682310d6633b40b9899508320acc16583ad002a1cb43a1404d8a8a154c345868311da0b1403c86ed028a21640ff814c80930c4c4fe40419926008201ecb87005100c65e58a4514c900a60148bc50012063c0038bc1004230b2014c009031e2f2c4b089ff004200240ce8bc300522f0c0b088450c5a2bac35584d680531494407807d02821822010c009000a008401480311786066c544403180520084004819510be2f2a014c00903360084002818f005201bc5e58247048a00c40cb8bc9178a0664151883507662e04225817d01d900c65f28bc28053063c123819b00522b4c5e2402997962f040f04021800a00240ce819b031e308c0148bc9006200840374033979600f43714031806200240ce80050336063c5e1802917920664611833f17962dbc4b08bc9143e08145e8845b009227fc452852117962cf459b8ca10dc62e4401980410da222ac482852503d61c32024c64308f62e2c5c883ab008232fc4ca85af057a00d45e240419792116c45280bb13fe2e8c29283cd005e23cc4dd889b0d3e148a019c8a5103a153c3844031801206740cd8bcb031e2f0c5b7802912c22f042dd8831144616640e640298012063c5e180290062001c5e240318012063c5f28bc2805301bc5f2833f1791008619f89ff114a148450f8bc317962dbc4b08bc902d62f042dd814717162e440108bc10b7622945e4816b08ba20d45578ba3035622640df8522804329144448701010e056c3e98b37103e2b7c03484c880132f2401980090042217c5e54009978a00845e5803300121ce4068802915f60102004c02117962dac0248029088a00cc39c80090ea60e7401886ab00a600a4026804080a7145c23c82b1082a143c09684670fda15841e986e8806300a4020804d178500a65e28021179600cc02480090052014c0208fa501d202440188021179600cc0248009005203a404880410196016a018c021179600cc00488011ece35a45c7877b01d2264c3638df71c161254490889f0c2a3c9478887e90cca1e5c3ce846f200e39845e188551afe2e4c5c681790d9a023481480bb0ff207cc7888b991ece00247fa803300423dec01881770946092202dcae9181a016a074c73905a215840bc8753005607cc0fc80eb161211e40748c7a81d716fc1db847901d3254c43d4091805218547928f111ad21dec5c787e90cca264c3cb879d00822f0c14a8e6100920e7442a8d7f006600845e580091002014c5c98b8d02f21b3404686c71bee40a47d28f6708de02441ce88348123382c24a8f7b1242227c44683311f063dbc43282d5095236546c98a3b0d7e1a1c089811106ba12d4099404d82420132046c5251f1e3e4436e89c313961cb429b892f0aae197c27f40538066008402080490012014c222873917962f14046839d0122058436083ed0a1e04b423389d30ac2293c5f1847881232f0c0b081c8811b2f2c39c8b4f13a60eac48440538066008402480090e720ff4029404d816a0132029cbcb0ea6200429286cd05a2274c2b08a4f08f2328c1db857116822cec3fe8609141213fa018c6c7006101060148bc110a900a60198029071a00ac0408bc4805300840198049001201045e08bcb178a023422284e100a62e4c5c68028811b2f042dc8753104a05e44d7802b010228bc1928b090b322dbc180853912ce2c5c3a440298d562db45e088250b721d4c2cc8c711356023431f81f90f5e1ed4440802915c21872029c5b910022ff42c986d91626)))) (q (q (ReplayFast.packedGroup 6 0x1042dd8bc101062f1206dc58117890106407804f179200245e28bcd01de2f14020800908a6013a020c04f178a12745e480090082036c5e08a23101e013c082810d131231c4089851f0da21b3c41088390e161c443e8866b0ce219b455240db9782288c0928c2d009e2f245e2819b061a11ac0a28cab03ee162a020c2e1074a110c0a381d502e60da40208576818f2f1402780c712ba0022063cbc5009e031c2298008818f2f04027830d018e013c1d28bc8818f174441f40bd978216e43344015821a0052051c0cb0b15020e02784530011017e5e48009074a051c05e8062809f2f2c02f8961009e2f042c48a2301462f2c02f8b91009e2f042dd80090746020a051c99d14a2331a04bc289050a25fa027c04f1796017c5e2800907462f2422183690176290c185830f0bb62da44ca8bc3058e03d40dd815f0221017e0048bc908862f2c5e28007009a2f042c480fe809f017c5e08bcb0ea62dac0278b971692293c078404f9796017c5e0858900122f245e2802b06ea19dc185899505a2013a02fcbc517961d4c5b5802b1a0e0424321878709aa001a02ec8a5143e11dc49340418692017c20c400b801601740208bcb089e2f12031cc87179501760208bcb17922f0461683a503fa2f12020c00b00ba01040318bc502ca001a02ec06301462f04616874d135620c40578a470d56017403180a3185a2f240578a470da205cc0b8816f18822f1202ec1bb02ee1544299815b178a28bc040404180162f2422d80910c5a05cc0d38bc480172f24005806315d21aac26b890880172f14020800b1792066c33d40419792018c0058027178a002c057830d10d1009e24081928017028c031800b0d9a208c35583710e5e0f5c29e8ae90bc6225c5e58b6d1306067c0768561004e2f2c4c1856110461d34020805d17260e5a02ec0970b7e2012020cbcb0e9a328c51b87f9143211e2013ca1b137d002e03180a31c1637dc18486c71a72002c35c8e8b01b6306c1ff8b7508262f046bf80e5004e010401380f7178901065e28f2518da04bc30a8f1111ce230c7bd81071f4a018c3558bcb16da1d345e480af03e6045452f840b018e05b40208ff50216185403180af1ece30247c1805d0dba1ec413089ba825f018c3558bcb17921d9c4e48443089503de0d48bc8804f009c0318bcb05a22ba43558b6d0e9a02bc2408889143e06545d888ff10ba09844dd4027978a028c03186ab15d21b440be8bc902e205cc5e5813b05a20db420d8bcb16da1d34240815d111213a44b0816917622e2c55584f5124a124401340e59d162d9c0d280e481b70c2469c80f68153037c06c406380c62e1c5e480a9178a2e545e140a981b6018c0548bc5015e0db40978d3d16a502a603180db178a05e418682d1015e2bfc4a588a5145e06b2031cbc301520a140d1838d1796036c5e480af178a04240408c6f00c626844b085d10616265428e890c8153028c5e480af1796036c5e085d10d9a0b445e280a910d21d841858b6b132a06ec08f8b9a83472f145e18bc9015e222442a8bc100c606e41338161088a068c35882b7031a06bc31641b997922f0c06d8855015e05e45e582d1178222245b58ae9031a33142b0889b191e06a437041af84f6251a0d6c88916d62ba4662856110dd06ae0f88bca82f7085c5e440db82f62f2c06d8a0e828f051c5e440db97862f240bd8bcb02e605c418c849901b5031e05785e910d22bdc054896b061628bc35a81b510aa150433a8bc10b3613c4063417b978602bc0bd82610bd105ee5e180af0da2291c5b582d10732028c0bd8bc0835305c40b980af133d069e20d8c6e834b0e6472f41a182560b4403f85fc832b2dbc50f896110fa06543f28bb0804f0a04013419590fa08f2014c0291791064e168807f01ba0afa0c5cc17040e329a07bc38514a603dc1cc87a8830f2f0c5e089e3010a25220c1c399178105f640e855c82f72ba408f8b9a82ef1aac3a688311356288c2a8853302b504c63558b6f143e037457488890902068423c813082df1d3441889ab1446344c0ad416d985a2f045e187b30b22087c1908cd282cb1aac2408165139103960728e0b1bee1b1c6308a5482d312040b2c0dd08f1028e0518a491791028e0518c2d178100c60188bca82bb2f2c4b0848101ba025a051cbc9014605ac48b4031968a00c20adcb6f0f22330a063c0c70155043e3508ab30e521a42075c18f17920584075810e82a3097c0b082ff064d0446261803e81ff0b44027817302e22654362841b12da161c21b404f80122f242218525009e001c5e0804d16d6298407a811103760ea43628a59058e020402482bf145e221c4ec8a9f039e103c07f88b1118e1eea027c0091792013401a804e829b2f240048087009a0eba0a5cb4f1762261a077c009092e160418685250b7a03bc2a24113978219242b885950225051e1d28a608053116c014410f84be05843c940fb875610da074c40d01d102de4078ae900122f0c0c78285016e203c5748a45168a262407d894f151e263a05bc38f07c604b40e284f3151e08345bc8742816718cc0dc8253016602dc0e886c507b503e607c8f83111a0d3402e84090217296c085810f08e6401a09dc833092504465e48d170011043e3118146821724fc3e3810b079e0c140878111027623420a3c10b021e2eba0a2c3ab148a20fa0a1c16b06e5) (q (ReplayFast.packedGroup 6 0x141868145033611ac0a8807916720a245ee858b017a31c42de8b7a807b2f04323858f024a309c2de8580803f205c0044015807a066c5e48009000a006c05d8bc5061a1604229836906de11ac444811b00de2b941b0816b05160e441dc82590aca10f45ea801513ba269c33a8bd10435005601e8bc9003600245e2845300de05ac0cd828b0772096405d830d02360da41b0839106de348c0028581087a2f542b288cb15ca22240a2846b002a007c01e8bc9003600245e2845300de05ac0cd8d230176160421e88030516232c186836915ca2224235849d15d620244c6842d077a016429382df0bde182202cc16b01762f141b4836106de2e045ab806b0e0e26dc041832c803f23fc40180051236216c554896112c61f2455981ab03022f0c08e814f003d011636886cd141d00f601e844f178900f65e4805f141e02ec25f8059178601140cd83a5036601fc0338b1f0ec62f14025807d01ce00f4426406780b22f2402f804503360e940d98ae91786002c54d8a0f0da202ec585890516de01140cd826118e62f141b681dd09d2201c3e1886a80bf002c0cd826100be01140cd8bc9074a06cc02c8bc30ebe2dbc54d87c3178a0db4227819f09d2201c23f405f83ba2f1202ccbc9008a019c666804a808b0c345e24015978a2f2400d819b000a0024186846b06d212740a2801502e205cc0b5806f08a62f0402288a50b7a02fc52c8235047e0d7c25e80350f0a0abc1558059145e222c09289d917522acc3e481030006264431582c1106219d402f8210808b00245e4801b002a05ac0378453178205840b986d102e200141868145093a0da40cd846b0b020d843ae89df13e227ac092804500da19d42cc8d6d17860adc1e8878505562e9c44582e911da276456c8ab3081e0c1c001851f025a03a2036c1251782131c31586490206034c0658231086d01160928bc1093a00145e48009076212f45d3806b1ada19d403b862b0c96192408180d317ba2b3c56a8ae706750056004836900362f240cd846b061a001403683bd077e29642c0836113d6024c037843d002a046c691828b02860e443cc8a5d0cea086c2cb814f12a500560048bc900da0ef41df8a590b02277c18689eb0126006c03789e5000a05140cd846b178222240048bc90b020ec40cd800502ea1e6444d80b9178619d45d887df050635b440a84bd002a01143e483f50ace084434e8b24812700245e4806d077a0efc52c858113d627944f883b1000a0c340a2819b08d6114c5e08125183231c45d387c9058a34dc5ee80cb04022ce45d180d30113216438986388107027c04a809904f22fca00ac105002901b6530800880cb066c05784bf04ba1e341434061979625bc3b586e280bf01940308a9c80ab019403081d6809301b4024404f916a275c15b404b978a0acc0e340498112075a020c19717a500fe23b83cc80630a244118250800b006c002402799ee002200dcbc50062009c2de8bc90012006c026837506162654221844a806300fc5e58bc90012006c44480410886013404380310bb626545e18767101216aa018c0270b7e00fc5e585c308f2002415d801b0b7a2dac444818d06ea0c4423a84ad1a362ba44ec805509fa14dc0184041807e2f2c5b580270b7a2f240048889178216e45168049036a23ac31386251786063c4388ae9068e00c201fc0270b7a006c2c08008804f006c5e48009178a00fc221839d08722ba4676814d1782047c013403f978a006c5e4800915d2024c15d84a9007e2f1400482bb1792110c1b483a5009e34040ea838e807f2f2c02a8027029a012c29b803e804f01045748889178228b429f8125004d01560048bc908862ba444482f8809f006c0208bd11786063c0fb8ae90012222462a8581061a11ac5e0813501360514599853f17d624740a48d11101e33e2025c01b00120da45e48be10622021c1d486db07dd00c60208889006100fe020801b00122f2404383a90db6063435a4031923a226c23b402788ee247200dcbc5003622245e48009004e006c5e48009074a2cfa013cbcb02c2097c0138bcb008204ac00d800900aa1d4c3398450804f009c020812b033a1d543c988ad130e2f02013c03107b2114404183ab178211f40758bc28037009c57485c10b8a22245e480090036010401385c10282017a00dcbcb05a2006c5d88b9f057a00fc5e589610b8e16ec5e085c10b7a01045e48009031e0a1460b825103960704063869b019e059a01fcbc30d56033c02582b1082a110c26b83de804f01045e4800902562ba40138bcb05a2110c15d80db00120aec5e48443004e2f2c168804115d204ac02780b30d5600fa059c027009e002415d8bc9088602cc1ce8b0507da10da059c0b3004e217c5e540b3804e013c0c784a900120aec5e4844317960b444b080411112020c5e08285182e02cc3688173018e0b342b887590d8a15ac05b40db97861aac067803f82be0ac426b829d007d031e4b08b6b15d204ac50f8889176213e4350886e810701042c4814a809f2f2c4b08b6b00822ba40958a1f111200c43aa8777115a043c43740278082013c5e483a5068a024c00482bb088612740cd80410256287c4448799113619d402f813f027a06842b88bc1004e0a14393818b0da202da027cbc302be050402f40419792002402780c7008204d45bd4041809e002402085bd01b6) (ReplayFast.packedGroup 6 0xe0018470817b000c05e40f9800603e2015c003005501ae001806b1795034e00180d2812f000c04b8bca81a3000c0684069800601a2019c0030065029e00180a71795033e00180ce8193000c06440cd80060332065c0030195021600180848213000c1588bca818f000c06340c58006031205fc003017d041e00184cc8173000c05c40b7800602da045c00301162f2a059c003016504160018c1c8163000c05840ad800602b2081c003032101be001806e8147000c05140ff8006136a07dc00319e62f2a04fc003013d026e001809a8133000c04c40c38006350a060c0030a922f2a04ec0030b5101660018058812b000c273409380060252047c0030125017e001805e8113000c04740838006022203fc003010501f6001807e80f3000c03e4077800601e203ac00300ed014e0018a388037000c5e4885501f60014238808f00120e8c10980c3178602744ca8d25037603045ee86790206006c2dd89fa8037000c0028471011e002442a83a304262f245e280fb003602744ca81bb17ba040c6928ad70a4a030c5e180c10cf229841e3862d08aa118409384a9031e020402982f1041634d40ed854500ea29e4342861113b2221c2ad40fb80060014047800910aa0e8c5e48443074e2ba45ee8437178a11c410984a900120da4185896d1a120ba403a8ab7173a0482061c599145a03ec5e2888908ea030c004836917c22142061c00901860dd207dc00300b205d201dc19d031e178201bc03700760022076cc6101d903de0c78979179103be0778bc281eb110c21b40ed90ae03b2079c261008103c65e2830b009503be411813881db30ac363863c81d71bc428c8a8313c103a63508889156632e41fc892280af0aa4156805681af098406b404f8016013a021c00b008503961308a568083002c020406f80de1c6a06fc1991481036e1858bc481ab265455e400b8016006a069cb6f179503460b28bca819f048c5e540cd81e62f2a065c0cd179502160428bca818f03445e540c58fca2f2a05fc85f179502f618d8bca817304dc5e540b7840a2f2a059cb4f179502c612d8bca815b341c5e540a3836e2f2a04fc4f71795026e3ab8bca813313145e540958eca2f2a049c76b1795023e5228bca81132cf45e54083971a2f2a03fcb93179501f66428bca80f32e445e5407797162f2a037ca51179501b65e08af11785019e444808e80c7171c0018063033a2af40338bc317961754130825105121b4422489ed00d7241409840678b762f042e3839880cb261417389b080c7018c0328bc316de000c5e540658b8e16ec0c1406393e627b400186e300c627cc4f685d90dc62f2c2eb847880c716ec5e58bc107322f0c0b4402780ca018c013816100062f2c56e8bc316de02bc5f688370512019c19f86ab088a06ec07a83f71125019e03180031796009c56e8bc302c202bc5f68829178101960b084450895011601b826106da295c06f87d9008a2f02031c00310be2f2a030c163015a251a022c0ad006e09bc0388c9e80572f2c5cb80451795009e0048005000600ac2268bcb12c203745228b6b09b62e5c030871b144a29c4444802702b21c62015c02700062f2c4b08155067e2f0c0ba8bc0804f0024226802702c210c2013c0270b8e006c037845b000a0584001802b179606445bf8a4516d6312c0df8c710145009e00d806f08b60024002825f02c2000c5e58a450196009c3c9802d032e338c5e2402780062f2c5b58005148a058412f8bc1004e16ec5118001024a2dc408b858a80bf2cdc5e5404384c22f1402185ca80b325845e5404592c221e2021c071008100f636886cd0499009e5b58a45178216ec51181250b1614cc63881870512063c0a8401f851220ac5064015803601ba001cbc900060c345e24003802a2f0442a800303360e94139803d17861b0c0218059074a000c005819b007a2f0c02186c3117612ec03180af148e2de400a8bc1004e007c13984990b72017c00a8bc10b7200f45e180030016066c1d288bb0976010c3618063015e291c5bc8027003e09cc1308387199e011410a81dd1789017e1b083c506ce03540df80c5008901660bd8064808b2f5447884551a5a03ec5d38c88807b00f40b08732807b005400180271782166401e83a500c602bc523819b11762de4022801f00b216ec5118c27060217dc2aa8a2880b3000c0578b53178900f62f585fb0c56309c5db402780060e9400a878914922f0c013830d1789009e0318b6f105e2f04058401f851220ac25f4003802a2f04004801b000a066c013806f178a0c34235801f028a00f402f80030f92019c02c86d10ce2162c4ec8bdd110e022202cc067000600545e0800917922f1402f8059004e006c037801f007a066c235830d000a01ac1d8848d08b232ac0698bc310520464593818880d7019c00a8009004e2f145e0801f007a0014001830d028a066c235858b0d421ca429f872480cf000c00a8bc100122f245e2801f007a00141868145033611ac4188bc3195607dc2c54003802a2f040048bc9178a017c02c801b004e01bc00f819b08d60da424e830d000a000c32480bd0a6604cc2608c71185e0c0c33a8289178616c419e8cab097a019c42c837b0e16078a033c989102a094c0b88995136e0abc15380510046077a02fc5bd0b76160202cc01500122f240138bc51782006c037801f007a))) (q (q (ReplayFast.packedGroup 6 0x20c40698a2d0b3200840038c7f098e00340078301019e156a007c69f178500360028001178202bc5e1883101a600ec0bf8449157a1b4468f400780022f045e188310042034c04a80a3145a033c03687f90b9a17240e18104800300145e480010142003400385a5002a2f12003c005001a00040508bc3000e0a244118a93002a2f12003c00517861aac4448ae9000e0b4c050802101a602641eb80170a6e248c207818d178900360028bc9000e0b4c050826117860034163800f002205cc009844b160208c4221824f000a00845e180d311121aac1eb80a70132150429b8477021202ac1628237081e14ac48088e0802700145e48173058e02841308bc3049e004a000c00109522f12000c005000e09840058bc500e201cc00e8bc9017e08ac00c800114c602845e1824f0136067416989ff0a4a006c50280cc800300145e4800704c2002c0388073045600745e1809b01a606743408199132a00042cb80dd057d00660028199033a028400c401d800a002c003826100e201ec02480550252054c111822b003a008c11480730332067405f8bc9014200640028bc904d601c405f80a104c226941f083dd1a0608c421d82bd132a009c08083790a52036200cc6c502e6025c319401787ae14f404e40139786032c05988770181001e00280a1178a3d9c5e48017005203f400989ff07063e94003802b1bee00640028bc50142004c4ff85ed179200543028bc3016e00940498043001a00b2012c005178a028400989ff016e180c2f680150c0a00845e18a11005a0b1c04d82be803300cc0b98019004a08bc431802f051600c44444033800a02845e2826100e201044cf403180422f0c0698030805b00140508261178622d401e851301360afa015c005178a028400a800b006e22d4161401b914a00fa009c0050026036c0254013800a00a407e8bc500e20db4072852b1792006c05f8013002e2f0c015800d008600140508bc304c205cc127806300422f0c06988a501a2287c05e807500ee134c44e88df080a11da015c00506da01c405082b708362a4c06f80e706c1006e0028bc9178a00845e180d3129a036c1878035008600cc0028bc317922f144a680db061e010c01a8995005203f4038836d01ca14ac57b8a2f002e0284010826101a6093c44e801b116a00dc01c89bc803700145e180d3179202845e2894d061e036c4ca826115ee28bc01a824f0042010c44e8bd1016e00a407e807106da0394295801701aa095c22587dd0ff21fdc00d823111b6082401c802d0055010e002819d012a035201cc005178600a4069802104122b5c050826101fa2f14038836d01ca14ac47680391786026c05b8021058e0afc0628888807322d401e81850dd900d60028bc9178a25341878bc301b62654003802901fa01c41b680e51f4a005c7b380a10042098406984a9009e006401b8025045e218c6fb802f05162224018c0b9036100be7bd86151e4a397c0058e4b0f163c4418480a5186e1e5c3ce8ff500422f0c7058b2b10ae0f2c44f817501f235fc076868e80372f0c03f807d0e7200bc00d402d800a0ed416780a104c22f0c01887cf0d5e026463d402b800a028400a807100422f0c069818d113a12e4015804500c100ae002807108360adc42680e701bd00a60028bc5014200845e180d306da063415c80651111005e0028bc506fe01c45e480a104c200a405f80170f2a00e4054833c802f010c0024013800a004c00b819701a900a60028bc9178a0dfc03880a104c2021c040804d132a00a469788b50e72031c12b844b01c60b940724029800a2f141bf807117920284130879500720382013c00501420a3c3194021978a001406180591299006e5e18823012a034c39b859701dd00560028011002e267a004c00500a60e62002cbc50042009c0028bc900362f0419f8015015a01e405d800906d2042c01a8a4317860c3c4ca8633051201aa010c0051792006c5e0833f002a0e3403c845b00121b44243844b01220ecc1f98bc50f96008420d40279792001400d8bc1067e00540038bc4800b002400d8bc1178a0da4014800500a62f82002c0050112000c5e480c907fa00b402c80270b8e00ac03780dd176201a4041809f00ae200c3668a7b0bba03aa016cbc500362f04014800906d22f82014cbc5061601e45e4801b1782016c00a802900a600b41da8562805b01e45e4845b01ea0022014c88900062ba4002808901862f1407f805b002a00a467e86cd1006022c555808300be0ff401685dd0df21bec50d89bf11361562016cbc500b6005401480050d9a200c292898a80530c2c1878079179200243f3802d0051016e5e2830f00f2002400d8bc100b6055c3b9405b97922f14187830b045a01e422e8ae9111200140448003018603fc00d8bc119fa200c366808b15561aac37f8bc31316149c5ab8b8114fe016c57a408b8006001457480e91112020c02f8a6b14e6103c5f786f080f3001404480031112022c5e289d91786042c0818079011e29d4046408f8012023c00d8bc1178a0da45f0408f978a2224002808b1786042c081808f15d20224001805901ba041c058410b80120da45e4801b17820cfc05d80150bb60c2c5214103911200140018009178a0da400d8bc10112040c08580ff01862f82016c01b17822f24016800882170014044800314ea2762016c1630059) (ReplayFast.packedGroup 2 0x24002800305720db403884a9038e0cd40618066801b03c4002400997920014003800117821b840b980d71789001e0008005017e09840c7800701ee00245e0853f15d20034000800700122f0429f80fb00b900361a3811f0da2007a003c001000a016405f83990fea2f02000c001178202140008bc11786)) (q (ReplayFast.packedGroup 1 0x3332004c0af0009000e5e2800d000a001c00080091022000c0058261031e00145e284a9195201c45e48bd300a2011c20d894c8013001403880f28007) (ReplayFast.packedGroup 0 0x18001178214fc51686b48003001c000800500122f245e28015016a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800090a0000000a0002000000004000020084004000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800090a0000000a0002000000004000020084004000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800090a0000000a0002000000004000020084004000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 74, 86, 91, 101, 122, 157, 173, 175, 205, 207, 212, 215, 231, 234] 0x4800090a0000000a0002000000004000020084004000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
