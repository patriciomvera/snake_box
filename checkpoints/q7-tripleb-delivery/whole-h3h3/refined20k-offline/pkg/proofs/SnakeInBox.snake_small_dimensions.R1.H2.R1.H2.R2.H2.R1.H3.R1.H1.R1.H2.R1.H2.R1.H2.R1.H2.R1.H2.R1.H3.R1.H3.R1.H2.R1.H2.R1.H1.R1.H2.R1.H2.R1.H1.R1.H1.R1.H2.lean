import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b6334658c3)) (.fork (leaf 0x1b21642b855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1322240c809)) (.fork (leaf 0x110197) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc8589310)) (leaf 0x17e2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21a433829) (leaf 0x13583a))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3545a895)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1922a444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3746a855)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1622bc1882f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd65a5348)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb8569236)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16224446889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xee5d53a8)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 17 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10615d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820c417811) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1dc39857) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x122894)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2444788b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe7dc8250)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ce19c31827) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822844f891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x142854))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdcdb2362)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e639471863)) (.fork (leaf 0x1e61d439863) (leaf 0x126645488))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc157b2f4)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0x1aa25449815) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12d82a)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0x1b21642b819) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2844e895) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ea1d439835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x121812)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac3182b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44688b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1288a0)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe61ac31823) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc738af)) (.fork (leaf 0x104a07) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12581a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021c434851) (leaf 0x13a844))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbd5732e4)) (leaf 0x10d1ab))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x85)) (.fork (leaf 0x16625c49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf25dd256)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e234466851)) (.fork (leaf 0xfe17c2781f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1621041882d) (leaf 0xee19c1b827)) (.fork (leaf 0x1be2844f88f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23a4738a9)) (.fork (leaf 0xee19c2b837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x102145) (leaf 0x123896)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc35867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb4561234)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x11018f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xeb5cf252)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023f44087d)) (.fork (leaf 0x14227448821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14624c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdfdb836e)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61ec39853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc4d82302)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x640a813024043084)) (.fork (leaf 0x115195) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12e8ac)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a23346588d)) (.fork (leaf 0xf21642b849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722644a889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee39c71867)) (.fork (leaf 0xf21d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xca58d240)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac3184b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1962ac45883) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe3dc037e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1c61ac33863) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd85a9248)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10d1df)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xba56d236)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023fc70881)) (.fork (leaf 0x1a22c448889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf05d9256)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233464851)) (.fork (leaf 0xbe15c2781f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1cc2b837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xd1d9c336)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43582d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb255d2b8)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe95cb252)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844e899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ea3cc59873)) (.fork (leaf 0x20220430841) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xdedb624c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61dc39863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc357f23c)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x79072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf85e925a)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 13 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3746688d)) (.fork (leaf 0xc21742a81d) (leaf 0x130830))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744a81d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21dc39867) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9611421803) (leaf 0xce595242)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61ac2582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c6b8c7)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe6dc6250)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c63897)) (.fork (leaf 0x10a163) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee19c2b847)) (.fork (leaf 0x1c22844f89d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x114a27)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdbdb035e)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbf57723a)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x4f01e)) (.fork (leaf 0x1aa2644a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf45e1258)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021842e851) (leaf 0x106605262))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43a859) (leaf 0x140850))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd55a3246)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1ac3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb6565234)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14224447889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xed5d3254)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21c434867) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3345688d)) (.fork (leaf 0x1c629451883) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe0dba372)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc6d8623e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x12620c09803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfbdf025c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a2334658c5)) (.fork (leaf 0xc21642b819) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x19222424809)) (.fork (leaf 0x1422644b889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d239c53867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x120890)) (leaf 0x1622bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235464859)) (.fork (leaf 0xf61bc3686b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15623c45883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe35bf24e)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd619c31843) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x760d419813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1be27c4781f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x124898)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb956b236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023fc7e881)) (.fork (leaf 0x16228448889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12b826)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xc217c2b81f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23a4738e5)) (.fork (leaf 0xee1cc33857) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd159b244)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb155b2b4)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615429813) (leaf 0x129822)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c63897)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b235c2c857)) (.fork (leaf 0x14227c48821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3d479873)) (.fork (leaf 0x2022043e841) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12681c)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61dc39853) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11e88c)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x73066)) (.fork (leaf 0x1aa2744c895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf75e725a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da374688cd)) (.fork (leaf 0xf21642a849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2844e81d) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1d42a835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcd593242)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x115623444))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da394668c5)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x19a2744888d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe65c5250)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3646b897)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021f43685d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdb5af24a)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1e639c728e3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x124e42274))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11d80a)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x87)) (.fork (leaf 0x13a2644a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12c8a8)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021842f821) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2844f81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c54869)) (.fork (leaf 0x106a0b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x109145) (leaf 0xd4da2246)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21bc3582f) (leaf 0x138840))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb5563234)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x10ea1b)) (.fork (leaf 0x11518f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12a8a4)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15629451883) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x18628c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe05b9370)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61cc31853) (leaf 0x13c848))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11f88e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef25c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21642b819) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22844c889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcb58f240)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x10e1d9)) (.fork (leaf 0xf61b43582b) (leaf 0x114621440))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19a2444688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe45c1380)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe619c31823) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd95ab248)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x116a2b)) (.fork (leaf 0x1021c436851) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbc5712e0)) (leaf 0x3543a85d0ac1562884502a))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x20238460881)) (.fork (leaf 0x12e25449883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf15db256)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 3 4 (by decide))⟩,(low h 85 [86, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c234466851)) (.fork (leaf 0xfe17c2b81f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x15a29416825)) (.fork (leaf 0x1be2844f897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1dc33857) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xd2d9e33a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xb355f2bc)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xea5cd252)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c4b857)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e891) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdf5b736c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61ec39863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc3d802fe)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x610a212422843084)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf95eb25a)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ba1742a81d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcf597242)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c728e3)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2744680d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe75c7250)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce1bc33863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x720d412815) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844f899) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdc5b1360)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44486))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc05792f0)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x1aa2744a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf55e3258)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b23544a855)) (.fork (leaf 0x1021842c821) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021e42c839) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd5da4246)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11b806)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1a224447889) (leaf 0x1478de))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeddd43a6)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21e434867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c62ac51883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15226444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12789e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc758730c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x18620c21803)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfc5f125c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 17 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 21 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b63346588b)) (.fork (leaf 0xc21642b849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x15222414809)) (.fork (leaf 0x13225c4a889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c63867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x120810)) (leaf 0x1622bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1b435863) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1be35c4f897)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11e23445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3544a855)) (.fork (leaf 0xe61ac33863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x760d419823) (leaf 0x720dc1a833)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x124818)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb8d6a236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a224446889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xeedd63aa)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xc217c2b84f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23746d89d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb0d5a2b2)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe7dc838e)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b23542c855)) (.fork (leaf 0x1c22844f891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2022043f87d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdd5b324a)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x11e80c)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x6a054)) (.fork (leaf 0x16a2744c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12d8aa)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a23346288d)) (.fork (leaf 0xc21642a849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x17a2844e88d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee39c63867)) (.fork (leaf 0xf21d42a835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x121892)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61bc3584b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a2744888d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe5dc4250)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1c61cc35863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021f43a86d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12589a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021c428831) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbdd742e6)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12c828)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233448851)) (.fork (leaf 0x10aa13) (leaf 0x105603262))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x620bc1682b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c64869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x105145) (leaf 0xd45a1246)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb4d62234)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x11318f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12a824)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x110619430))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023fc4087f)) (.fork (leaf 0x14e29451883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe05b924c)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61ec39833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2644b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfadee25c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da334658c5)) (.fork (leaf 0x1b21642b849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b22644a889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcad8e240)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf61b43584b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe45c124e)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe619c31843) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xee1cc1b833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd8daa248)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1141df)) (.fork (leaf 0x1021c436869) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbbd702de)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023fc60881)) (.fork (leaf 0x340580a012223846010) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf0dda256)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c234466891)) (.fork (leaf 0x1be17c2b84f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820c416829) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4b88f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xd259d338)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1b43582d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb2d5e2ba)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe9dcc252)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x134838))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf61cc35863)) (.fork (leaf 0x1422744c821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10114b) (leaf 0xdf5b724c)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1e61dc39853) (leaf 0x128649276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc357f2fc)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2744a815) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf8dea25a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1742a81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820c417829) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2744681d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21dc39857) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa611421803) (leaf 0xced96242)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba36c668cb)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2744680d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe6dc638a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b235c63857)) (.fork (leaf 0xd219c23827) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4e821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1161ef)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b124a)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce39471863)) (.fork (leaf 0xf61d439853) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbfd782ee)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x5602c)) (.fork (leaf 0x16a2744a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf4de2258)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021842c851) (leaf 0x106e06262))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239454869)) (.fork (leaf 0x1021e43a839) (leaf 0x1408d0))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd55a3344)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xde1ac3382f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb6d66234)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16224447889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xeddd4254)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433849) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1662ac51883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x12781e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1de3a473867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc758723e)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x14620c11803)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfbdf03de)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da344668cb)) (.fork (leaf 0x1b21842c857) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644a889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de39c71867)) (.fork (leaf 0xf21d439855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc9d8c240)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646a859)) (.fork (leaf 0xf61b435863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19623c45883) (leaf 0x146685286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd619c31823) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd7da8248)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xde19c2782f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb9d6c236)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023fc78881)) (.fork (leaf 0x1a228448889) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12b8a6)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1422741081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c728c9)) (.fork (leaf 0xee1cc33837) (leaf 0x13666527e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd1d9c244)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13783e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb1d5c2b6)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e27c4780f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1298a2)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c63857)) (.fork (leaf 0x1ce19c23827) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x20238440861)) (.fork (leaf 0x1822844e899) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2022043c841) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x12689c)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13b846))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc2d7e23c)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf7de825a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3346288d)) (.fork (leaf 0x1b21642a849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x13a2544681d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d42a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcdd94242)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61ac3184b) (leaf 0x13683c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3946a8c5)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe65c5388)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be3646b857)) (.fork (leaf 0x103163) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xde19c27847)) (.fork (leaf 0x1822844f89d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb024a)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61dc3a873) (leaf 0x125643274))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x11d88a)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x4e01c)) (.fork (leaf 0x16a2644a893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf3de0258)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235462895)) (.fork (leaf 0x1021842e859) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1be2844f81f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e43b839) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd4da2342)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb5d64234)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x110a1f)) (.fork (leaf 0x12223c46889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xecdd2254)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433849) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16629451883) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13224444809) (leaf 0x1438d6))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xe0dba24c)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61cc31833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfb5ef3dc)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 10 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 1 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3346588d)) (.fork (leaf 0x1b21e42c857) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1b22e44c889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xea1cc2a835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xcbd9031e)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61bc35863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744688b) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427849) (leaf 0x128820)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe61ac31843) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1722d41c835)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3345686d)) (.fork (leaf 0x102a03) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd9dac248)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c436831) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbcd722e2)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x5)) (.fork (leaf 0x16625449883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf1ddc256)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 3 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e234466891)) (.fork (leaf 0x1be17c2b81f) (leaf 0x131832))) (.fork (.fork (leaf 0x820c416811) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2844f88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x123816)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x10616d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11a804)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14685c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xeadce252)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844e891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e638c59873)) (.fork (leaf 0x18622c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdfdb824c)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61cc29833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc4581300)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2402803004003004)) (.fork (leaf 0x10e195) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12e82c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1620c417829) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21dc2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x122814)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2b44680d) (leaf 0x14585a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe75c738c)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ce1dc33863) (leaf 0x10d613266))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4c821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb224a)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc31853) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc0d7a2f2)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf5de4258)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba35462855)) (.fork (leaf 0x10218428821) (leaf 0x107607262))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1622b41882d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd5da4346)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb7d68236)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x14224446889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee5d5254)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1d21a433849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c62cc51883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19226444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc7d8830e)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x12222408809)) (.fork (leaf 0x10d197) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfc5f13e0)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 17 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x59c40d433993ae1e5c310433393461edc4e1432f93ca2464550891c865b143c11f84fe86571d2c340432993ce0c8e4ee84c105ad0c86394872d13e90c7e4ed87090e261bda18ec23f0a09070e72e81c31cbd0c6e25c89e486331d5c3aa819e841b08344ee43178e362a2c38e431393b61bd454586f28623275c3cb82fa861f1f744c488ee861b1ec43bf430393c20c0452b838286030e1c4f042ff93e6070c29f42fd89fa27a217dc9d7115a187a17cc9dd02fa12ec10042f382fa11a2178c98f12e50b6e0b8828e85b30ffc1fd81a085af081c4ee42d593d2260c4cf897913d10b4e47188e5033d0b464d389e8859f188c4eb42cd917622fc4fa42cb8c4e275a164c6a311ca1a02163c123024a0682162c3a9074e066a161c3a50746066a160ce7f1d1d088e1118cce857f088c66642bd8446332a15dc22319910ae61118cc68397072c5ef42b783962f7215ac1cb17b50ace0e58bd88563072c5eb418183022f42157c181179d0ab60c08bcc855706045e542a583022f220f3c1e717610a7e0f38bae8507079c5d6428183ce2eaa13ec1e7175109c60058ba083f307e45a6425f83f22d2a12cc1f91691095e0fc8b46827304e459341f183e22c5a128c1f1162907ce0f98b0883b707cc58341d195f207440ed8aea849f0744573424d939e0cb20b2c9cf02c9091e4ec80ab08520452122c9e109720d241bf42438fb2249c3ff4239835a177c2e9423782322762118cce719d208a61a589e08447330c0008cc48403080c4ee41f580aa27820f7c089010107b658f8b210131079e5d281af174d06065e28bc702ff05fc352818113c905fe0bf89dc83a72ecc5168bb483972f4c0dc8bd4838f2e445c78b65144e2d9a005cb53001607ac0fc8b8b038e2cf45a68b5f001607e409c8b8b038e2e345b98b7516ca2d9c5ad8b4b04022ce20e3cb7d16f62cbc50e8b308017088c11481f9169e07ac5a081f5165a07c458e81ef0396074c0f381ed038e002c7468e8b1559002e0058aba838f071c56441ed83da2b4a0f3c1e715c1074e0e98af08397072c58041ef83de2c3a114cb5316c5088e0fc81eb02722ddc5bc8b6516ce2d4c5af8b4d167e08065938b1f142a2c820e8c1d115aa06ac56b41d183a22b620fccb43036a2d120f5c13903ea2caa09cc1f9040207ac0ed81d115f62bf457a8ae915d62b9456c813915ad08060f98b0a83f307c458c41f583ea07cc0f78b0c83eb07c458d41f39606000c58241f1962206b458941ef839607ac57f41cb83a6072c57741d383ce074c56f41e783da079c56841ed83da07bc7458e89155507be0058ab883db071c56341eb8396076c57641cb83a6072c56e41d383ce074c56741e783ce07ac7448e87155107ae0058ab683cf071c56241db8396074456d41cb83a6072c56641d383a6076c7438e85154d076e0058ab483a7071c56141d183962b2c0e881d31d063a0455141d380162ac20e8c1c7157d072e0e581d11d0a3a0c55241d180162aca0e5cac1038f274c55e400b939e2aba004c00914e6002a0e2c00914e2002a0e1c00914de002a0dec00914da002a0ddc00914ce002a003c00914a6002a002c005140a001a0dcc0051406001a0dac0051402001a001c00513fe001a000c00113fa000a0d7c00113f6000a0d6c00113f2000a0d5c00113ee000a0d3c9d513a227c20d0c9d3139e27ba0cfc9d113aa27b20cdc9cf13a627aa0ccc00b139600220cbc00b139200220cac00b138e00220c9c00b138a00220c8c9c10015063e4de800a831b26ec005418b935e002a0c4c9ad0015061e469800a830b23440054183919e002a0b7c7fd000d059e3fd800682ab1fdc00341538fe6001a0a8c7ef000d053e3f68006829b1f1c001414b8f86002a0a4c6ab000d051e33b8002828b19d400141418c0e001a09dc589000504e62c18002826f001c2c08004826b001c2bf80048263001c2be80048253001c2bc8004824f000c2ba80008243000c2b980008227000c2b880008223000c2b78000821f000c2b680008217000c2b58000820f156400441058a7a0022081c4d100110406267800881ff133400440fd8996002207dc43d001103e621c800881d70d7400240e986b60012072c3590009038e1ab800481bf0d5400240dd86a6001206dc351000903661a7800481af0d3400240d586360002069c3190001034618b8000819f0c4c00440cd86220022065c30f0011032618680088183066c00240bf8332001205ec197000902ee0ca80048173064c00240b78322001205ac18f000902ce0c680048163062c00240af8312001204ec1510001025e0a78000812b052c00040838292000203fc0c1000901f605f800480f702f400240798176001203bc0b9000901d605b800480e702d4002407181660012037c0b1000901b6057800480d701fc000406980f60002033c07700010196039800480c701c4002406180de001202fc06d00090176035800480b701a4002405380ce001201dc065000900ce0318004806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x90a164c1af059115a639a822d17222e3c32f865b099a04f44eb407d8e9a08e2037c06f00fa0fba1aec3f514360fba0f0c9d70c4229fc16541df93b6077c51581e0823b0d7408e45678efe277a061c1b50185140628089e889f313e44f4446988d227922b2c6fd13b5158e00087ca8ac306f44b0455f924227922aec91b13c9155e48f89e4838b07142ab40f381e6275a2adc61f13ad156631089d68aab1e044ef45538efa277a192c0010649154600185ca8a9b06bc0ab454b835a0202076c0ed13ad03de07b89d681df03bc4eb40f181e2275a07ac0f513ad00d60d58034841308244ee454988d62792239c47313c911c623889e489ab06f426a4205840a27720f2c1e513b515160ef89da8a8707844ed41e383c6276a251c4a313cd127624e89e6894312844f3449f893e279a29fc1af0d010c56003831487030e044f044a5894a279a29ec6f913b514ee37989da8a731bec4ed45378dea276a29ac1c513710e261c489e08a5b0dfc4f0452b92f227a228dc009138514664b889e88a2f1e0c4ef451392f627a2288c97713d114364b989e8822f045c4ec4115822a276227dc4fb13d1142632689d88a0f06b42e945038efe277a27fc77b13bd0a0e004856084b3251c21a88ee808301042cf89da83e70a0c12c8b9917362e445c781c709fe09645cc81c7171e2e445cd865b16fa2e045b58b5303e513fe4eb812b16f62e045b58b5303e5096612c84ff0a0609645a981f316da2d5412b846703da09440ed8491049e2b8c5048ae48a0709645b38b6b16a607ca27fcb6516d62d4c0f943b59b160ed46c644fd93be1df454787808233277c3cb811889df0fc416c83fd07f2088411289f283bb07744ed44eb86c60d940cd41d393ca14c44f2817d03a513964ee81b702ee080219cc9d70b320ce2271c8911536225a26fcc190e5e306a08dc11b13b10e0e4f0837f07060cf403181a08923124457b447788ee394a26cc4771ca1096612c8b8683db07b4591446788ce2cca26bc0ab060a0a12269cd8b10f23632217c271085e191c08b44d1915a0ec44498803033d133e1b38892899b1cec11a81a7099700140d044c5995209c465344c398f6315c62f44bf93ae03bc51080ec896f1ec43bd44b180020e7423044af8f1e1df2256c4c313c1129e1a48472893705f42384497812a020c100420b84162772236c987130627d21c2c29305190c2e2c8881c84e3277c138830b0f6a2772138c7b913b107ae1c289e083cf11b44f241d3898e10ea0e5c1ab0b15058e0b1869513b506061fe83f913e504e669c839b1a75002e0e98497039606040f88bc303ce002c5a9813916b609c40e38b6e801709c40e381eb16e62e240058ba2892f06cc5f641d39806300424b8bef03a62fc224bc1f1177e0abc15b829f83662faa0f8c29f092e09645c481f103d62dd224bcb9f04b22e145bd8b7d173a2e445148b8e84b307c45b88b5303e707445ab41f183a204e45ae41d184b2125c24d81f103e612440e8449b83da2c9224bc467166912464f084970922276457a85a715e5125e4ee8af500b22bca248caf300ae2bd2244ccb5000e32da243ccf5000a33da23ecd0306ce341223dcdbb069e36f223cce251292388a23bce4f086a393212fce6f038a39c20fcce77001239e20f5c13916c207e423381eb167904e612f847703da04e223bc467167106ce5f081b317c2277c3628be28367276c5f181b313cd11be4ee8215008e0b5a233cb2f015a2cc2232cb8f172219c433581a6840f219c44b420393ba080c058820688c722b42cc8801103911861a183630649117e21089e888bb164c37e445b8bba174a22cc8f3152e23d222bc3e308ab028c0d0445380da01c4132444180fe01e4132443f89fe27a2181c049060510f61f580db07e110ee1a4846888731bdc4ed44378d8a277a21ac98d0a2227a2215c655034d109611d823d033510864c488d512f5107e3cd82e713b5103e31289d6881b285c134440b852a058413544098a260a641334407852a08ec0ad826a880b1144227819a880712a425589f287d327841a7838887cf20a441981a686cf279c1b389e087cb0a5414643e3850a0a2c05983db852e06821ecc66d0cde27d21eac929124a248c49381a70cce19a44fa43cb9c0224ac70143c984ca284413443c586ce128202bc05713c10c76294831c8787177430f435593ba27841ab84c106460dfc10180d90162068208cc9df0d821d543be403986aa1e5c4ef40379002067a012c03713ae00e44ed8119004a00aa1d9ce550a66395a1d8c801112500ae4ef8797076100964f383b300be00ac012835713b904661d9805b004e00944ec8119143204721ddc9e5097212821dcc7970ef90ece01b83b2876b21f443d81a687670d3c4eb88ad112d0ec64ef86bb0f621dfa1d7ca2f04110eb61c189e086e7230c1b943ab983e30d21d1cc6b053631b21c7c9d70c5a189208ec11d13b10e2e4f38443070f12e41b7437d898e0e121b9c7bb13850dbe24d89e686c338dc0de8e3886bf362c2008d8c823f047c4ec41558a2e235434781a702aa1f6447b435d93b2286408c435b9aba35ca0ddcdc7037637221a9ce5906a50d663c089de86af2784260838286ab277c35d830c8387070c7314353838639821a8c925124627d21a7c42b13c10d364d1899f13e90d2e3d889de867724744f2415582aa)) (q (ReplayFast.packedGroup 6 0x30641138c1a8ceb137c603825083db35ac0e8cd7f1b25071e0e881c703d919ce12f804103b519c668c8d2c81e7306439f8c1a80df03cc077806f00b60682337ce011276380a336cc190432306a208cd8b082236320f3c9e503ce295c23842b79bc637d214fc29f056d19a611483f48ccf027c061466398321cd460d466199a21f84669441d9b5e10746d8465d94f2208a0a1c5df033d04f65c88b8f027a050c0d046598a7e067a32bcd831b2d194625c84a48c9f1f4c2b1464d9896317a325c591033d19262ed85068b1b16340e546458b2a195420746438b32251c40e46238f2e188a31cc53102fa135a318c9d70ca6178c167462f8be217fa315c815102223da314c8a311620d42313c289145e0a2a312c19f0bc2072a2ecc5d90415188e35d87868c4306244fa461f8eae182430383188c2f1b2c27f461589fe2a342aa458f8b1e072a309c41f0aa9183e14a8171051d178636486c7033d12762f089dd0d961272306c1a90335182e4fa8351127e23ca304c6c30d82067a303c591039506760cd8425033918160bc854c833b05740ce854c8c070a5c05182888c03275c3c886530bc622b416745ff91ee23d43ec8691034d17f645088ab06a117ee46b88d9033d17e63e88562844314a429985188437086c11082d88bef066c21281568be3249c49481a68ae317cc2b845ef8346276c21b83b88bdb1124221898b0a19179e27085e68bd709c42aa428f851a287c14743af93ba0ebc16b45e98a1e179e21a850c8bc3127451d84a48bb30bd418389f28ba71ebc3c58566865b0cb44f444f993d214a427c85d184aa094c0cd45cf8f5e1e242aa45cd8422085416c42ef85de1552226c1770a99112e226844b0335172e10882150341172646e88df033d162e6cb835e8a2f277c35d878f0a2d03c64eb80f7142603c22c0cde11bed0aee6eb8db3057515fe6c78da08afb359c6c0457b9ace35ea2bccd3f1aa515de68a8d2889133454697447d891211f22a7cc71190d13366388c8c898b311c62d4487988e3182158c2b1186906ce0d98c1085732fd460842ab8366302a128cbf5181508c611884c51a8108c611884871a5508c6118825105560ae466c42318462345a128c4af04a2160464f44af895e15fc64444af88f215f4639447988f215ec62e447988f215e46244479856215dc61b42b1854a0ac461042a583660a9460641ef835a004c16181ee836709f40d98bf688ef277c0d181c1095e276a219c735045a133219ac9df0d921ec43bd432b8d8e23640d786a30d160caa198c43306690b062a7833083a307442c541ed83a22e040f68479172d09f60e8827d05822e0a1b0c36108ed160e2c184768b0f0d842c345c78b06161a2e2cdff1c21170e6fe8e108b8337fc70745bf9bfa383a2decddd1bd916ee6ee8dea8b7336ac15f45b79b0e36722dacd891b3516ce6c38d9a8b6335746ba45af9a6a352a2d6cd371a9916ae15a8d208447324c11145a9992a088a2d1cc6718f9167e6348c7e8b3730fc629400b801630b22cbc00b1855162e5c0827c83a3162c0e88b588b172d545b641f99cce07e215bce6503f10abe7338e6a853f399473541f183e23052127c1f11825002e0f8800b182d07ce1278bf883e3162c14f82b7055e07cc0f88bc08b17093c5ff4589849e2fea0fcce6903f1070e72d81c288ef392c23b45879c9211da26cce4709b1161672284d886c338841b045839c3e0d82248ce1d092111ee70d849088cf385c23342bf9b720afa15ecdb7057906ee6da81bb08f637020ddc1bb1b99131669384878462344a15acce305690ace66f82b2855b336c156447d99ae0aaa118c2b908fa121c66a823119d5121e2438cf888fb11f46834223994a088a140cca30501095e65082568913327412842b98b020ae42448c9b098a32aa244c48919711606642857f98de15f662c857b988a15e66198577983a0ac660482a583662fca13ecb9503d906ce23c81b305620a945db8b9304f906ce0d98be488f32dfc160cb5516d1076e57281da84bf2b8c0ed41f9858207e412f8e7483f307e473e42c1858211e412f8e7288f307e473d436186c238d423c8e2a86c30d8471f4491892238cc23c8e2889230d8471e446788ce38c423c8e2688cf0d8471d42bf857e11ec6e242bf8376374215ec2bd08f6370a15ec1bb1b9d0aee15d847b1b7d0aee0dd8dca856b0ad415d823119e50aee2438d00856b11f468742b385660ad41188cf0856b121c67f42b388fa3432156c2ad056608c467742b3890e33f2156c47d1a150aae15582ad046233b2156c48719f50aae23e8d088447088c15584c519650aae2448cc085030afc14084c519610a062448cbe84af0af412b84c5195d095e2448cbc84a30aec12884c5195909462448cba849f093c15a81f317760ab2127c1b317d107b60f682b305560a045dc41ed83662f9a0edc25708ce07b412881db049e12422bac59b0082275a224c44911b627922b9ce2d095a38ba0abc1af036e05dc0ab4571835a17642e9456f835a17842e94081835a021c040456d93be1ec43bd44a793ca149425344618002118222ec9db0e56117222dc1ad018a02940404421835a116a206c29502c2103420543e5884227a21ecc17107c90f56491892507b20f521e1c1ad01120e8404043738786275a004c00906e515ae0d685d2866700241994243800a) (q (ReplayFast.packedGroup 6 0x174477874312d21852160c30f06ce005c00789df112622bc33987e1049a23bc160896906d6185427e836904e20f844ee473f8a9a1cfc13a8264816302c44a389df0106058c3ac861512de25a418788ef112622bc3f0867281631534058873f0e8209944498891115e22941a7867307d61f8412682c106d60da41bc826f022d1d6e4a388ee8eb309c414243e18096125a1eec2d906ce0f741f0872b13ae224c44889e1115e23044ec80490702017c1cb84bf05be06023a9c8dd0bf116e63f385b88ea30a3450c82888e930124217472980aa27622a1c9dd0412282c10540b7816e11be0ad854d0166099205bc9df0e9e05b42a680b70e861852171c26d0e9211bc4ef874f07f61e4438984fd05b227742e5817705c511be39489d713be00fc209871913be1d3c17189d7007e020c2a1874113b2277c3a7848b08de1852394c7290e3615323a4c3670e8a1cac4eb446f84e211ba3a2c15d05ca098a395c8ad11251c1e02a83548bf320042fc45b98fd211a22b9c437094109b64ef826d094206dc0d4809513ba276c365848b04c61e6c3a0850301fa2762245c9df0e9e1e3c27e4413845e08cc0c042e393be1d0c2aa879105c61c62136c097094102c604b808313be04043c787950df6078c05882d882030bac13140fd84e2104a067c16b13be15042a384dd09da139c279848d0916121413689db0e56153407e80c9019e185207ec9df0302040407e84711292058c46a830f0b72048408885728b731d0c30a8969063223bc40187e10b7222bc44940cf8e86033c383474384e2082c3d8841313b103263a7838505260324133472b84da276c4ef80830e8609b44ed89df0f1e1d3c041872a8e87099413180b3083e03343a0818101fe138c1a782d913b20eb402489e08e83277c0ab89dd0d760c322b9c8010ae6060407f82290e391a360cf85c90d191cfe4ef874f0f1e13f417d89dc8e6322bc45283ce8e3705b416c426d895205740c082dd052609b2209c0ab05090bee041815685c700fc4eb416b8a82151c26e84ed09ce13cc17d848d090a1cc44ef81af0e36104c358816b05c605742a6416b8126275c0b582d88e63277c4ed809901260c4220ac0490a590b8e25489df0106060411782e303ca00fc4eb8791052609a2209c35909fa09c44ee841302ee082a209c2130b96105420984028e5b0c14100472b89fa1c8e0ab89dc8e3b0fa427142fb89ba13b427384f30e56277c17d86b113b606a438e42fb93be06bc38d80990126275c17d84fd0b3216742a989dd13b60694391472b8126275c0b582d88623275c2cc83108e43269c390472982b20b62392c8d5134e25f238ec9db083e1c72391c21503bd1c8637e89e48e3f00ec105471d82ba1bea38dc757012613444eb47198f1e1e542a247158156045a16bc35909fa09c416b416b93be05ac3a7815b02ae0a540b689dd04d2153436587070e2905ae4ef871313b61e5c2a984fd086e05ac4ee4715883e140a0b5c15b02d61532389c9df035205642a680b302d6277427e87910f3e09a2386c9a712f908d660c8c1b045a08d40d04653885202ac1f5442b8ca610aa385c2630172099a1e1c0a90785016602c89e08e13071c13e869716f51c1e138828c8ce70f3452e83ce8b730e7c28783ce8b0722bc1a7889a8ae717242fc41f38ae6301c4ee89db17e219b40f98c0f1845097e12f8582883b10742dc42bb8ce6107415d446784be119a0ddc41d037516262b9858888fb198423e42ad8cc20ab2159c661056516ae33085aa849f15cc12741db8ae607ca0d9c1db0ae606ca0f8c57303e111e62b981db08f108c60ed85730cc208c46a942ab83b615cc15544af8ae6076c25742b18ae6076c15842a58ae6076c152427d8ae6076c13e41c78ae6076c0e3459b8016166a2e3c25f0b8d0d8612f83608b0f097c2c3449184be124223dc25f08f516f633985bc8b7719cc2dd42bd883a0af215fc41d1b5a0afa381c6731bb11c063398dda81ef275c092803f01ed1bf60bd854c8df7077402e81e2896f12dc4ef46f182fa0a322c9c3a318f111764ed845d0b261cac37846f98eda1dac0d346f7869e23044f0834907d51bd625d817904011bce4ed85650de32a1421c46ef93ce13040df836e8ddb2e4432d8b8e83db358c1af81ec8dd314c40be82868dcf058c349826a8dcb23542f888f48dc7382c70683cb1be237d2370c7db034d1b7e3d285368dbb38043528e028db3076c2b982a507560ac426f8c068daf200c36ac8a511251b4e0d184a08da334946a486cf9a5a1b366888d188d8b351468885768d7f070c2c283530d651ae6495848113c91ade1a7852c8d631e5c04989d68b2f08a41f4400b8ae6165c35b8c050d6a1ac400546b7849e002a35ac66d17dd19ce4f38dd3089237522b9cbb302c62ed212fc57313cd076e0ed867313ae167412f441d9b6236bc20e88b913ad1ace73681f88d6307cc0f846af8b4a181a356c4df17e11aae4f283490d5312e423446a7808a009401a46a5927624e40d3469f915e224a1bec9e106920df234dc34f11820fd20e5c5a503951a661a083fb06b91a5e5c8812b171d1a5602889e08d1b1f444774683809e1a0601e80348cff275c32a85950c8a29f42ac46458c8a275a0a9c81f02a6207233ec34506490c5e18b89dc8cbb1974412467b8722068233cc08908b519de6fa8e06844f) (ReplayFast.packedGroup 6 0x27944be818f04e2275c041892712520a140ae80ab13b627643d7842b0c520ce22dcc15b0341165e44b8893069e193a2b9c9dd09761c7c37a456f93ca12ec234455f93be0f742aa84fd13ba020c23f84b50abe0cf44f0455f8e1a25f41fa835d031e0d3c4ec88970f5e18a225ac9e5097611c223fc47f125627920a6c9df13ae25bc25a871b01060f7427e855513ba09c446a89e509761bd4238820b08fe02ec2af409793be13b427384f3012e25bc2b7809712de137427684e709e6053446a848d13c915be4eb871b096a020c1ee84fd0aaa277413888d513ca12ec37a847108d2082c05d80dd0abf00ec0d044b593ae25bc38d88d50dfa2792246c26d13ba13f437e81a913b6122c080809287af055c4ee42fb822a288408b426d836e18120afc8af114a0f4a0a6c08311aa1aac4f040e182c623b2064c4ad097227944d3855e812f017426e84ed09ce13cc278875f0192275c04b848d02be12d204bc0c913ae1d7c02e84dd09da139c27984f1029a03244eb875f00ba277c26e84ed09ce13cc278809701c2058c4a388f281c305744ed409781c21e5c3a089d904da025c21b80fd0a0509b64ef87970e8227642a686fd04da27942a6817f13be1574114835d0fce0c6427e815713b903860d789df05f6276c0d4854d12d22594389817f13b606a40d7898b09c61344395834f06ce038417382630132141c05683f110ca05ec2ae42fb85f61d5c26842fb93b606a42a689df12fa1c8417d89dd09fa0b9c3c8826905c627820a6c48d07ae22a44498897096a275c45484cf13be0f742b7814d13bd15be2a9856f0ab205740b189db0db611621ebc9df13ae0f5c1e888af0132224c44b84cf096a0f74167814d0add057e4ef89d7035e05744ed83110fc202641e885dd0faa067a0a6c9690632057c0a689da8adf0d3c4f0835909fa09c43198706896b277c4f0854d096a1c8413687910f3e0b8c13444b593be12d42a6817f13be1e5c37e874113ca15744ec822906ba1f9c18c84fd02ae277225ac9db096a15bc173879104d2098c04c89df035e12d42a6817f02f627942ae89e105c61f9c0cf850710ca138a2b7c4fd0e4512d60d7875709a1123606489d713be13b427384f3036e025c0d4848d093212544ee89db0ae600ac3cb850301fa2762136c96d04d90b8e13a80e787e229541f740e193c20d3c0bf835909fa09c40bd89dd08de157426081a101be165a064c0e10192039c3f0815f019e276a073c0c905c603843af805d13be137427684e709e613c42b789df09ba13b427384f309e2039c0db8097092a10dc4ee848b0b7225b418c84b507ea1d244f045b98aa6040404940e793be153437e817f13ca055c4ee848b01ce0f222b7c9db035215342b7874f12fa1c8417d83f507e2277411480ad09fa1f842dc876311e1193e1b3846e82bf057c47845b9835e141c3a9819e8adf276c3a28092896b16e4400864e81930b8c070875f00ba137427684e709e613c406484b509e2137402e872901c21f7406744b582ba276a073c27507e21c84386855d0cd20c62064c9df0e5215bc07384e3114a0ec4449831906ce25f430a80c9096a10dc2a98764896b278439084b50ec11d9604981008ec30fd419e81a08adf1ca40d789df13b622940d4854d07620c640cf897d05f61c844ee83f109fa02b4173856f00fa098a394c3d714260f420a6c14d019d0b8e1a784e281cf0b8c245854d036e2772070c4f309ba13c4276805d12d226244ef84e3069e1d8450983d113c21f844c5874513b61854138894711e6058c131810101c2039c27e87410e5208da3b0c09307a51ca639489dc8cd31f9c33443b993be18241dc475f821601740d784dd09e21d7c04986d710061d641e9475f89a2275a0b5c111021605ac4ef475d885227823adc05506ad1d6645788928e9308a41a4874393ca157c544855c8e7f02ac1f8471b93be06dc0d489dd13b61e5c27e470793b21a964ee867388de1c1a25ac27113c20d3c4ef854d08de122c3d883c913b209d4092874888df27844ee804b09820eb40328322885f012408e43e19312235406743dd8f2e05744ed426d89fa09b21b4c6a500060682171c48b04db0bec4ee4179809206820b5c78f0c12154a09fc3e9112d033e4788a8511ed03260ad8295079102c60bc846880bb017424a80cf02d6277c2a0854709ba13b427384f3027e03244ef874f0162122c4ee84c113c102c64ed826d09fa1e444eb803f016109b64ee84c113c10326064801d003606bc4ef808304c6099420f80cd05c6277427e875709a2138c4eb82750e8a276c35d87410a0627641638369085d03262a6815d13b609b4064861504e20e12136c9e10966060209fc9df027e09b21b5c7e70ac50c6e18d89e086d301244f042e3896a0602160c98b12f909b616c89df0e3615340ac80b913b61854138828e827f1d3c23782d8816f275c09f82df01d902c64ef89db08261d142a2874f0e320b8427e8181096a277202ec0cf02d615042a384dd09da139c27984f104da126417189db016e0b64136836713be1cac4eb805d024a00cc03089d9075e1aec245830d096e1abc080896f12d20c640b187d10eb5017613682e313b602dc1ee83fb06ce005c00789d70162276c4a380b705b20fec1b389df07be1cfc041816308d22354160879b00ba22bc449405d861e277c33980ed0fc2)))) (q (q (ReplayFast.packedGroup 6 0x6823eac3eb14ba0fb23e9c7d30a3119860f681ba84af198412b447d8cc211f2140c661050116a633085a88447198411142318cc208c23e9ca930a251f3e456889c8f9b10d4289450b93ca0d2425380b508d1071628581c48f97275c01f80f08cd30d3c34d80730cd11f264ef86c70ad91f1e4f38443094101ae0be847480d301a403583ea80e70fd403983ea8ab7275c45985990ab51f1669986d085e30bc44f4408184960ea4053808089a7134c6bb46b9886a262c131447f88fe1ae40d044498892279a2c7c5a50b1d1d1e60c874718350da635c83688f870f2c70347c19a7234ec09c867a8f7f2624392465193ce194451b838a8a7329e429c47b585921ed429f47998f161e644fa47bd800a069a1b4c47f06d11aa64f286a909721eee05a84728f730c64392441f883e1b7e04686de8d531aa44f247b593ca05fc354456f93ca05f42b747ad82fe1d423d5c299052627ca08fc09f023d1ea614a81750ea11e9e4f08389141a07aa3d2cd3907ce34ea3d1c9e1098e1e8602a852c8cc332641738c9683e319840f8879f181d07c60f88c268f3f306460d8c07148230123cdc6930fba23b454e88ee8ccb278419e83f501d20c0232fc65f0cca069a066c263019a09923cac39113c11e1611d84470df91e0e04982e504c6290c1304781895a12e42ab477f914a22bc0af80e3079d0bce4f2852705e51636401858c8ca3110c328477d83621a0a0f7c14d03dd085e4788a9511e9084e10b821313e51dee2ee85068dc706841ed809100eb01d4371870d01851de65f882b913b6308c612866d180a094202cc7cf0ac5015e02c805713b11dde04982628dc31f44321426b931217c437283e10d1e1b82112c269142e09aa10ec21d044a0b623bac8c111211dce28a81c48b3f167c62b8c628e03262c47741418ab205042ad4621831a18822eccb7b16a6071a2decd39106234ea2ddc9dd07fa0fe42e685d8857f0afc2de42ad857e16ea12bc2570559093e1278c268cc307c461445bd8e0216f215ac7011bd10ace1598661056a348a390c2b31a3d0bae1598d1c857b36a415e42e785ce276c17587ab13ad0dfe4f089e5123e246c4aa822906fd0d5623783548e3f04a438f46bd802a1c822dcc0210b7103d64eb8125029a03d2357c6bd0d5d1a0e063868281ab035406883b707e9127624e89e68b9f173c4ef45d38ba6277a3b8c9e9131223544b9449b93ca149c24d41ef801a07ba30ac61513bd11ae4f280d901d611aa2ebc74d0be6175c28342b98b120ae23b7c8a9112d1db64d385128ed7263c2884769888a111c0cd47678e9e14323b2c0510a591d864c489e88ebf1f744ce884e8e83369c15e472380a200d2390c44b0cf9054e0a981a68e3f17c434888f08e371f74321441d883a16ea389c34913c9169e1ca839913e50ac615282b1075619b4602405980b2169c4ee411f93b2046c506811e8e1b01b40388266849b1f8412647039b2606ee3818da303751c2601080190a0609c404f83e2883f01e420f4707804200641ed809f0c4d1be645284ce8deb04bc32d89d88dc701e403f826680eb01d403d82668cd7275c1678a75081d107e4ef807f00e6099c20f866a8dbf008400f801907b616e236dc021003e2e445c7813d025e275c37689d88d67377c6f18dfb0b8a171c0e186b306a61614371847a8aff265c29a43999a720e6469d43959a7634e41ca89e087330e644f042bb8afe0aea335c50304e20a2a280c72b006f200c01b44fb93d213ec5308500825704ac33589d68cd303a40d0407784c601dc134466798be31d2327c9db0b321b7a314c9d716ce1c22302c98b11ed16e6163866687b70a541ed45978a1e1412238c46901ba11c22b9c8a50dae0ec40cf455f9182138a276c9e103d629541d644b593ae22b42cc8558891b0bac186c30d13bd0f7663586f918d908ce04c83110125017e02f806301d908be117823313e50f5e053854a829b0314063819a812f1c046f340958156039a02ec14d00ba277c26e84e709e613c41ee848d012e02540ae89da812b058c041809513be18544a38271061e1ca4271834f05c6056c449836713c20f5c3d880fd13b10f5e4ee846f0982068406b80df0e3909b63c989430a69025e25a84f109ba01740a681af0ae6277c24684f109ce13b426e805d029a0f7404b84f304da262c049810109fa0f5a136c9e109c60d3c4be855f13ca09b44ee84fd0b2e122c4ed81a90e420d241fa4597812604022b9c19f10060b8c449455f92fa06341a789df0e1a0fc405681570156141c4ee89d9013213f445e81010f261e241a8448d89e2139c27684dd13be01740a683dd09e612344f0808311aa1aaa246c8d5091a279225ac4f109ba01740a682e307610f760c782e38126057a0c7c3b11126200c18c414d812e01740d789df09ba13b427384f309e2275c0a6875709a105360c783dd13ae063c25a89df029a1e443cf82690e3615344be872105c6278225ac9df0e3615344c2898b115a225c4f083dd0f1a1e7c13482e3117e22ec1a886fd13c90f7627e815713b9063e4ef89d70e36020c1ee84fd0aaa09c40c78989130a056c25a8597115e0f4c12e828c896b09c44ee89d7034211fc25a88ad112e224c1a7819106ce27841ea835500aa0b3c4ec80990d36035c1e8418f93ae05342af85b913be275c1ee855504e213f4041871b0ae6) (q (ReplayFast.packedGroup 6 0x23da247c48f109d223e3908d308a9f153c3d2431585ee0c5222dc8a5111d0bb612a845a838b0bb40e2466b815a1f5232cc5e10cb117e62fd85f9033d06a60d4866a8677220c19d489f8a1e0c761cf831c8d671acc13148999a363444413473f8a521cfa445c19f0bf61a2c47744fb886a262427d47ef91060dfa3dfc9df0e9e1e4427e44f9858a13e21d4c5290751197e5c8865f171d1cee0e382508d07351c409431b8a1e024c133410793ce222c452810713c2277c3a7831b09e2139c25c84c113ca277419585730bbe01f43af848f815a1004073431b8f7e0c6a083c9e713b6124c39d888b09e213cc26e84e70a82123c24a810705ca024c42f816313c20b944c488a50126102c133874513be12cc25c84c10f5627944ee88d5042e223c34187ef0846276422a88930f62000c400818f09fe17c42b885e0911f063c3df473b9116279c4ef89d7111e1d3c39d488f93ce277c4eb89e10982277425c89e5111622a444b834f096613c427984dd09ce1504083818f07621efc27e82e70fde02541f889d9015a15b421085e0911b344441346838d0602042d0488b93ce08fc1964889873e06041f8473b93c21fa439d48619886312c2438860910f36146cb482789122054692857686a7381c1a9480b988611e41d187f48b53027c3d944338042027c1f140b188663062009c013001e02c20f7c013002a07ba02cc80100b10ace2d482b28447088c15945ab8b5216aa157c2230b55070e0e182ae8b63202c2d84825901635c2409c80b1add093e127881283e307c4409428199220a02408cc25102107760ee89d68cd3230433447ff904a277a38fc82713b5179e3ff89e4865b0cb44f4458f8d92163a098c1310e3d16e600f85b8855311242f340c58552275a040c0c5010105960b18164906320c437e442f93b2049421743378a1e1e0a043c08708b50c9619b832481370b1c11b408581360212442c0910185220e3ce878d06a11afe4ec86f50d7d220614280710519146e4d5851a90ff09c427f487d98ea133243dc16304c521e6206850f0dc5207e294881e90ef0eac243429f88f6119c14f4875812e378c6fc8df51c16381c439c47b06a507460e882bc8f971f2c16c48578f2614d20f9c1f310211de63bc8810902b351440a44d997222e3c42b813c86a70d8423381c309b20abc1a981f89063058c47a44f9906213e22a7c1b90f8111f62a7847c90e307940b188ee85f70bec4ec486f96ca275c5f889db13b22dec37682b090c70ad46fc454f907e153a428cbf113b62774603866d10a121861d18c7490bf13cc26e82628bb3176413e868316c90e1617a838490bb323c140447f9c0211fc701485b984620423f7c3c707f21eac13344338866306a1d4c3a90fdd1af616286bd033521666a1881490af06e432f485184a20eaa426c2490496066a425c07100fe039a424c34f11350a1e5218286908f09945158266908b0eac62648418146189a21ec627087a0f6a41fc3ab098920b616c84548b7b34e469d85bd105a27d241dc4d906a520e626287f4906f350c40a8d6a872334e41c88d3a8d8b1b1440a4835869a25f2314c1710c511cd660c8c1b046a06d439a454b9afe1c0a22ac3f507e20cf422a42579916095a042c0850a9520c61a18324905708a418044af895e11f2413c7270d1e14f23fdcd6d1afe0d7c6c945a18ff6066a17dc0ab05f516362d0858c904b1ec425b8a910a05208e6888230904315dc2bc47b385f6276228dc7b30a35207e3078456902f001421547858bca156a39dc4c113b9116612085528293069c2f8814908b10a261ed8288853f0d8426c829e8d8b349468d8d2d0d8915362b885f082db05b42a6469186a20322094c12902621a4437243e58a6614a41f247358e6a1cec0d3466b82ba1e12153cc6b054e31b20ebc1d717e1103e0da81a683bb19ac207859d03b920260128808853f070c1a9829e8ff70b1423047c393ca37bc6fa87c28b0b16141a946b385ce154a158c7fb16a60ac21d9c3b30d651b663fd8b530db115e66a785788b63353c2d8435b9a9e0d6a0d9cb53036511e65a987fb08f10aae5a982aa895f2d4c3fd84ae838f2d4c0e343ab8ff60eaa2cdc7fb0b35002e3fd800b187e31520e1c3b303850d4e1d98352902b353c6ab48138ff630ea408c7fb1871202e6a78d589013010c01a47ed93ca1a8449487ec8d7f027c08b42318ff6353c5a98d250461161e1d985870d7d1ae635c80928fff14c42b744cd899a095a3b3c9e913161d9a1f6c34f11820fb23fec427050515360ac854c8ed71dac4f444c398ca130a3adc75b13c1087613885548437086c10e8180859717843d8878685530b3c53b82ca854f0aa415381a08ff730bc1208c308b27315c63185928da7130436947f9812e37e2306c1b10c191fde454884e8feb153c23e43f389660e220b3c3f3143e0fd20a7c14f02ce1d0a3f9c3430a590a8663582a118d905be62183a31896199a0a8c15102de1d0a314c52909ad0a965a989d916f61bb4152427d96a609f431447f185d634c2196c529073e143c17e8a6b06591fbe05483ea8d5f1d2c3a6819e84fb09f40e386ed16f9112e40186ae81632794225834901611fb619d8a990aad1f2e4eb81250f951fae1a485310ca51fa64ef879109f91f9e4ef874f09f91f8e05587d48fbf095c63a8c8a8fb70e740cd47d7817a) (ReplayFast.packedGroup 6 0x1e406980d109e2139c53588ed13c2276429f845b13bd14fe4f286a909722384214852d0092068405083f70781050e36b88a5031e1d7c2ef81430ae617842e4853e8f0b26244298855107a25f428385c88edf1a8c32c407989e201e44f0475b89ba13cc02e815d0122240a3a6cdef1bca37d43e18e0d10e51186452818f09fa278401a89dc80f3113c230406d80f201b41f846ff803e006405082d907e1030e1ff80a10246030a377c05704891bae01a89dc8bcf0d24039434793ca0d1c22285e68cf72524187458788f6161a31fc599128e1bfa314c74d0a0d188e12a80868beb37bc4808df08acb276c10a803f10e114e6254849e82871a2c0a144d58bea141a13ac9e10702296c180423593b60c8435d82350f3214e211ac9db0d760c842b24227872e135210fcc19183608d44ed84df13ba089c10f426f84ea09bc08a460b815a18fc08a44d782e2135a2fbc9e9134e14622e9c2150aff012c1d745759886315c1d18838899b229c2bf447984fa1624607885b04a20eac4308c4308f20e8c26640b593ca12e43548473071214b402980eb00e900d637c8034814b27944ec8055098205f408e842f060a126c293847102461ecc0d080a5118e02d22adc429048913ee4f4898909f514d62ee855a8a3b1ec431144fb8b92143227cc7550ae50e6e1cd867a89b7229401b889287cf0e443134085810a066a05fc3e70eb502d605f80b5041d0216426814d010911361d683e781b214b21c2c7970aa50dce114852c861723544f242ff863214320adc35b0b65052611f8626827f0d3c2288529047e101416280a9087903fe11f851d05320a2a01ac0ff13b210a401a89d71166251c3ee859900aa09144f2881b0eb620cc414879706e6140418886c10d1223642f281490dfd03fe01a89d711660ce43cb859906e614043b786c10c66140a01ac03513d2262407f84490a1a22940c740ff806a251c3ee88a50616182c0e94035806a1e1445288e711da03fc01a8a6b11ce074c11f813f11aa0cb209fc4e3069e13043ee88a5128e14b419e84ed117a230c0e9823f027e08fc452818f065904fe30a82710f5e1ec440f84f9073611bc40d84370dd6154a07fc529047e29ac025805101fe0d0c19e881f07b628bc3138603015206842fb85a081ff014402584e3069e224c294823f0a8229ac2a384c1075204fc2d081b702ee11341e283850c06056c07f81a10cd203a4075838d09b61eac17f439385ca2fba1c8c3db07261eaa0dac77d033500d64528535128e22943ee84c10722015427d84490886113c22889e5029a232c21480810a5a1014463833d0d4e00d4276857510360f9c0da81a1047e18a229ac9e9131214d4224818f0a1914d64a388a50fba0c2c30581d289f70e4402a84c108520204296834311990e463ee89d9047e0e44224844313ca138c46188bd065a26241f088a3124a1e6443a4391847e22943ee87850982233c27d84e300260e441f085d30a69182e4f487dd08be1dc41f088d511fa016418c45238d1200da27cc60b132623e21c8c9e909821bbc1b781b709f104e642c8899072204e415387f489cb0c1427244318a4610c4141490b83b619d442d827d1216303a2b2c7990ac91c6e459871a8f3726743cd42f193d21d3c178479b928e1e6a485cc0700562d9a3c2c78513d2242c22488a5031e2624286407587b601d40d0490b8f0a27a40e988a5031e1dc2035c531069201aa484c7970aa51e1e3cb8786920f251c34488df061d087e10f81a0920b0d3c44b4903852e0992185c80306150b7e4f987ab05be099a240c48103f102ee05d826091ff1e5c2b348fb80ba13aa47cc0cf124a182a47ac05511e30c1417c48ed9182138a463c1bf118d23a63c78100852305c4148450b93ca149428548e793b2015418288d08bef056c2fb48db9c2a11ea469c05109d9232e347892911e5190e01b86428ffb1a3c215408d81ae037c0f54075811a01d2305c60b128a182c4cb88ee80270d3c26089e5002609120ecc2e503b2098a290c5210ff903be173879701dd2326293817d05091fee293806a8de3149c37846af8f1e1abc2a9401393ca014402585250692004c28583e9058a19a2333cc4b0cce095a3c2c7850ff519d615c885b0cea2042454c02311951fee11f832c8f0b1f8426087fb088613dc27489e507c21e143fd844313ca1f8446483e1151a21d23c2c9d90e0e0c141ec878513b20c1402a88d08f0b275c3cb88a9099e23840d080030f0a17c2464c7fb088627943f083e11246249446447fb91a62a3436087fb13ae22a42b9859906e5026e4ec820301351fee3fd89d9060a236a472c9e50a4a004a08fc9d90246047a471c0d701be0e02470c0d701be1e9a469c7fb13b20c1446988db93b2015446848d393ae1e5c454818f0aa523464ec842905f5233e21b836e919b130437788c706dd1fee0e987e107c21fec5468875931222940c785350f5e15523fdc7e107c2248c49288c8857b35dc3fd858b03760af443a45359246249444b88bd11860d443cc85349197038c22a48c9914a138c0c788bd11861e642a948c7836e066a29ac9450a6923163a7878f0aa522e62888aa10a1919563c88552850331d4140459593ae165432a8558895b12b44f348b79a8e16c240ec7dd103907e63e081b50f49070e0e181f8916b17c410b48b19b260af2451c93d1246))) (q (ReplayFast.packedGroup 6 0xb9c46a801311ca142c26788af069e279400983490dee13ac034806700dd0756473813a820704ec05f84f109ce13cc535822d069e13040d187e113be1d3c2e788c3117a041c17387930206277c3c782e703461f840ea803f042a15144c5822a845b239c09d41038422142c1a8898b042e23dc4a48102845725242b241d5869e20b20a1c0e301ae1a6a083c4c10346277c3a787e70aaa20cc13888a9020e06844258840820f0844083413b817e13c42738a6b13ae048e3f088ad0f7e277426081a313be1d3c3c883590caa225c44984cf069e04ec25089491316048c1d889d90c7a19244458012817f02fc0a180bf115e13c426e88a501260f3a0a1c8ad13ad041e0b8820a81e3277426081a310a6047a05fc9e113be29ac44b84cf131602fc4ec81d5112e02fc4ec88c111262784267834f13be13c426e84e70a8229ac07887b113ba004c4ee84c10346174c1e284a9023e277c3a7872910520fc2078c897017e276446188bd13be1d3c2e789e1099e262c27884dd0a82151c30a82ef0aaa1e4c0788495090a130425984b9020e27744f28729053a23541a881810456040c10b40f193be1d3c44980bf13b2225c46089e1099e262c1a784f109ce29ac15189df0e9e29ac40085550f260bbc30a88c3117a173c4c5834f13c2001c27884dd09ce25ac116896b13161f740a1893d114603c447b4143918622f41a689f500261aac0c589dd02fe050a116c72907f60ffc02e80f906a2085c0b1868b0ec600dc0d685d70a0e18340cd862d0c7600f40f2834d127a228c40688050bfe000c2a8822d05b10a8e4be88d513ca0d2403983f507f61d7a0eac9d70f7e1e444ee86310346130400984a111aa25242ca862e823f27742dd82d881f327844f283490ebd03c649b84a6817f225c4f084cf069e001c27884e70246275c3be80bf1182029c0738298817f225c1a789e1099e277c3a780bf13c2133c3be8007029a01740d7898b112e0d3c44989df0e9e13c42738803006e1bfc07887dd0bbe1e1442740f189e2137414c8728817f02fc3df879113ba0d640d184c100aa03e205fc9e1099e1df444b834f13be1d3c00384f114d602fc07882e100f2279425c82a309fe09c408f805d0c46066a05fc9e113ba068c2608055017e0c1404d412393c2277c3a787bf0f2227741ac81a300aa09c41aa86ff00f223c44f240f984e202fc04d40f193be1d3c27e82e7099e1df444b834f1126001c278880101f228dc4ef874f000e13c427384f314d617840d6819b00ba048c37f80f100f2075437e89e481f313fc1388623023e03e2170c9d909e2139c05380e705310a8e36584a0853b277c3a784f109ba15042a38a6b09fa122c3d886170942041c39482d9007e104c38c40a78142029c07c429989e607ac1ff80f883d7029c0f740f980ba066a003ca6b000e03e2081c1630d26078a07cc017002200542d089e080f3262c3924007853201e427884dd09ce15042a38a6b01a2034c003829901a6034427884e7077e21944f04007800e0ffc4f0898b13be1d3c1e980f90abe028c07340f993b20d7439289e50972157423987a713ae03e4081829c800f262c19380d301a2277c3a782a3064e034c06887e1076e277c3a781eb05c22a6c4f0898b13be1d3c46a88a307fa0fe400389df0e9e262c39288d509fa194c3c9878913b20ccc271400793ba068c26083c50f42181443a840313b2001c271897d117a215c31042e185c213f43df870085c327843548853034107ae4f0898b13be1d3c0f589e109821e844ec82e10add07ae4ee84fd0f7e0b9c3c9878903d6235445187250ca62764199889085470a8c4f0842906ba1c944f286a9097210540d042a393b21a6c271429d8b720a7415189f28e030b9c0f5433392fa22f41a641eb93ae27844f286a90972068402f803f03d600cc07642e187f20ff44ef874f0b9e068c43a898b11aa181438086930942224c2548403115a17f44eb87b711860ccc17084ff0e2e15940d085bb82e216ea3d0c9e108521e8243ac949094118163028949094121ce02084be90cb21944c589df0e9e0d7439289e50aba024c4eb486593b21a6c27143f387e6277a419c7e710a51e8e214852c8abb1efc21487a313b90a6627884e709e6277c14c80990126275c43980d101a60c9c1df88ad13c215744ec842906ba1cac271818f117e22ec41980550092277427e82e710f120ce29684c1097227744f2830109fa23544d3888310ca1e04283883290e7005c008801514d616844f048338d4600da2aec69b09c50f56138804b07b20682180c9e511aa277c04989d70122026444b88bf118222ec4ec818f0e4a261418083d511060b3a180c9e5134e1d0c064855d13ba05fc0d185cb0a850a6627884dd09ce13cc2a0854714d621cc42380d101a60c9c4f0829913b220cc14b81a108520124296830109660e42439c017002200542d089e087e717842b6429993be211c14c818f09c6057c1a783db052606041cb83f28533277c42383db05320a4c429856d0d96138c34d83f90302100c25984a090a727740d184c10ba520e64eb82e5007e12fa419c295108d14fe491893713ca12e4239407980f213c4068853f09ce229444b834f07ea0f02414c0ad0dae08e42b982d3015627643e489dd03461284345867a8f870b74134475f93c2279435484b9048a0684029871c8a7f) (q (ReplayFast.packedGroup 6 0x48c09d84c10966277427e82e711060e4442f827502c61d244b282168277019c4f084f309ba211c0d6800709e2157c273884b00ba066c0918a9b112e0d3c30683670a82151c53583c509520e441d64123808a0f6a07cc0990e15036605b8a9b112e0d3c4f0836709e2139c53580f9000e02dc4f080a5035a27941b38a9b112e0d3c06c819b009e091207cc9d90abe02fc07c40fb85ce073c16b40d980ce1d6a053c0930e8a040a052c9df016e200c400831913c2019c00384f109ba139c27985410a8e29ac01b81af014a029c279806714d6151c2a084e709ba13c400380b7014a0b946ef80930e16200c4ef8801063200dc082831b00de310c2cd83b917e2076c0f88c4f0b3e17240098d631c2a34944f08c811b3e0f2c0a1876f13ba301c33684c1181e0f14688885b039a0abc2c9885d05d634c42d6835b01b2277c27984dd00ce0c6404981050ede27742608007028606bc08181ef0276150c13f832281b327645bd855f038e35dc425885106be1f0443085b31a8e095c20e88131a32360c6968d9710b21d040f68097037617046f18dfb1c1611ec1b081c31076119c7038581057615ec2bc85750aed029e05380870205029e4ec83f303a62772052ca9b112e310c4ef880310020c641dc8bf103b607c46278b6504fa1de42c9859b0b3e320442e82b3006e17240098e151a4a27841b38d9f069e02944b2898512fe03ec01b88030b92277c400831913c20d9c47689d90246050c09d80d913c2029c47a89dc81b3277c45f88bb069e00dc40185c910020c644f0836701b2277c27e86a30fdd03664ee84c101b1048e4018801006e17244f0836713ca029c4ee80550ab503ee6bb835f01f6259401b88030b92200418c89e106ce1bfc09189e10d32156c09d80f8824727940a1813b028a052a07dc9d916f621bc37683f3017e21844ee8c0701f2095c0d1866d0982202c1e58721078a377c68d86c51a621f1441281ed0b5a16c46c185b50376365c20e8de30e82025c2e08dfb1c1611ec1b081c31076119c7038df51bde0d24091869a814b277c4018801063217244be886b069e00dc0d788030b92277c400831913c20d9c05283fb07f203e40918143078a130425989dd01f60602052c9e107ea0fc419e80950152028c4ec860d03360fcc4ee84c10b9602920a5c9dd060a0d520a2c9e50d461dbc475837e81b3278454d8367078a12a41a789e10a5a0eb41b980d907220c04423413b835e013c02a813b0335029e4f084b9069e06bc4ef831909fa17843d482e70f1a0b340de814502c6029c3da8297067e06841c88302828b278413182690116066c027852d075a0cfc1c841438c1a068c09dc08b13ba04143b7412387f20ff4254840301e203ee3d5876f02c61f0a052c051075d004e40189df10020c644f089890fba138c1a7801302c601bc4eb81230b9200dc4be8105028a063404c83c70aa61fdc3c6879d0f0a060c0c589f507ea228c389401393be200c40089e109c61f744c4831906ce004c07d84e3069e26244f082e501260c6c3858745014a27642af8571109602fc07c81a111aa000c45a40fb8246275a009c9e11002200c1b38037035e04ec01b89df100620044f084e3069e1f744c4831906ce004c4ef88031002278418c83b9006e06bc4c485c912fa138c70a8d2506ce367c6ef80fb042e0c3c4ec8b7d127a201c40789431a76344405281890bea20f46c685e51886166c5f881db03e2313c2cf834f1902277c5b2827d0ef2164c42e82b30b5e0bac6988d470b62050c3c68611059a2e446bb86ff056216cc1b48861083a380412b85bf1a3234b442c88251b060af42bc85750aed050e2aa81e1030e052c31040138fee1e140c1840100260fc405589d88277275c05280fb13b1048e2ee84210fee02b442a840101cd04160b181450d65004e4c489df063217244be818d0fba0fcc4ee81a30982004c43a80fb11ee0514441855281f7277c18c85c907e619ec36989dc816f13cc26e80670e56275c037816305ca024c385831b09e215042a386d509c6224c3ac834f05c61dfc1e7807f020a06843f0805f007e03b405b89e1006603ec030840313e609d4259822706920e0c4f2849911aa24ac0ef894711e502fe1fd833d0d35029e4ef87ad0cb10296040810280fb130425c89dd0ede2792037c2e50eed019e03389e080d3035c1ae406780ce01a4033813b13be1d3c00384f109ce13cc21481eb0206003c053829907ee0d2403c89e480d3157c4ec406780d2277c27884e7017e0f0407380ad00fa019c4ee874f015627643e484da80d304ec00384f109ce13cc034842903d61bfc0da406980ce27743df813b017e1f844ef874f09e213742738a6b13b21ec42b6833505de138c1a78143014a0d9c249869f00da0174275808900d206b42f082d30ac608a41d4406993ca142c1a4806900dd02964ec806713ba277c3a784e709e202fc53584fd0f62185c2718143117a230c1a787930b9e1f8407c80a5024602fc3f089df0e9e262c4be88a3069906d602e810280db0ffc03683d2814b235405240f993ca179c07c4123897223544f2406780ce138a083c0a9014623ea052c3510c09019e4ef874f00ce01e4052410389d606d2052c067069e23044ec80550276001c53580a5029a017418285a880cf0d3c26080bf09e2139c2798a6b0206048c0ea8143020e) (ReplayFast.packedGroup 6 0x2782052c12507c502164ef8119070a1d5c268404780da016400a80468107278402a89df0f66045c4eb8797115a17bc25a84cf025e03e2023c9dd09e2137427384f30a82151c26b80ab060a189c12e808313ba011c00e80ab0c4e0a4c18289e1002610a40af84cf00f9020e40f82d907a2035c3ae83f680f701b427884e709e615042a388ed09c60d3c055873f13c201cc4ee83050c4e10f402a8293002501b600389db13b22dec0e38059002a2fbc27884e709e615042a389e111da138c1a780bf1a2201cc4ee8c070982094404189e1098227644ef88ed1aee0d7c6b18c81000e2fbc0ed81f113b62dec0e3867518a2164c42e82eb18ae002c1d185a30566349469885ad06b616cc27384f109c602fc1a784dd09e6367c2a085470e9e1d5c3aa818f02de1404457823304ae275c1e9806d1a321b441fc83fd00ba087c696881305be0eac6c183990aea365c42c85770e8207b42bc82bf037615ec15a82bb1bca37ec2e2807b09e2139c0838e150dee1d3203dc07b01520f7c3b2819a80f72784313843d04b601ea041c61504e20f6440f804b00fa126408384ef075d01f64ee89e10096130423784ed118e0e5c05483e680f7017c025835680e7139c27889e113be138c47680bf069e001c4ed84dd09e615042a386bb091600e4225830d0ada275c18c82e70d62063c18d8801115e057c14983db0fa2060402f8563096608a43ea810707d101664ef80590eae1d5426d406789e2139c27980870336017404182970ea1016600389db00f6019c00389db13be278401a89dd0d7615b4090812709e2139c02c8229114a00dc44d89d913c2219c3294067800e276c30a89df00fa001c4ed8615010a0b9c033864709c5019e4eb801509e213cc039814d00ce02241eb406793ae005400389db13be05340cd80670d76277401a89e080cf06ac4eb800713b6185413884f109ba139c27989df14d61abc2a980670d620c6c0cf870b0daa138c1b389e1069e013c30582370a0e0b1c421866512fa269c05a826f01ba079a042c00713b6277c27e89dd006a278203ec9d90f62277401a89e080f7277c3cb84fd0dd62782039c00713b6185413884dd09ce13cc4ef805d010601cc2a9878f0e1a0a12039c6bb0e0e2772033c007120e276a00ac00713b6139c535806712d2005430a89e10fc2276c4a388f312fe261406980d113be14fc03d86bb09c627740c884c100e6277402a87a280e727643d7807280f725fc4c289db13be0e144eb80930aa6275c4a387e105ce1e2c271834f03220b343cc80d5114222f40c289d910e6206a00aca6b002a005c4f080110b4101ce45e89f480cf001c53589db00ce278400b8011002a1682037c093079e22bc0c740678fc2251c477401393ba2784260821b03020c8c1cb849909d9001e033800709e2137427384f313be15042a38a6b016e0d9c4f0801300de02dc40189df10020c644f08a9b06ce001c27884e709e615042a380a5035a183444b834f01b2235403989d900f6008402e819b009e199407c87b9117622fc3c6879d110625fc4fa81bd089a269c4f08781019205fc1148751019609d2037c9d716ce0b94049831b0e16048c4eb806f02c60b94049870b0e8a200c400831913c20d9c053877d029a06b404280f70b9200dc0d0807d01f5048e4ec813b02860b946ef8d9f13be157c1af8d770026358c4f080930e160c6c42587c11a4a310c13e858903e2313c1b3880110060c6409d812305ca076413181c90941048e3bc85930b36167c640885d056616bc1ad85b3083a1d1470a83cb028a27841b381ad0c1a066c27183c5069e02fc254812307220eb20a2c3f310a22184688825705d634643e28d2d102621646c181ed0b1606ec3a08de3056a37ec2e08e0b08f60d840e1883b08ce381c2c082bb0af615e42ba8576828727941a484e30e3a1adc02986688277024c25982930f56060420c83d281f7238439480e901b61e9a065c38d0f5501ee03989d901b2235405b8a9b13be029444b834f000e06b4306880310020c644f0806709ba139c27985410a8e29ac03d84f309ba001c03380b713c202940d6807313b2029c54d89df112e0d3c306880310020c641b384f109ce026404883110a0e02ac02e886d01ce066c027813b13c2013c1fc83fd012215042a38879081a104c01281df03ca1214201825d07060c5203dc84700f609c406585550c261e343ce885f02ba066c02780ab01f612cc44488bb117e081c34840fb93c20d9c1e283ad09520e4203dc9d9000e183440189df10020c644f0836700ce29ac07d84f309ba019c42389d9000e18344f089df09fa02ac173879710be1c2c0ae819b009e045408b802700f60e0c0d0848500c2151207dc9dd098201541e2832301f6073442f40f989fa03e42aa413b93be0b9c30984fd01f309c41aa407381b2235405b8a9b13be029444b834f000e06b4306880310020c644f0836700ce13c426e84e709e615042a3855f017e04ec4f080bf069e12e43e38349048a1bdc25483f5071201cc056818100a615ac16e80f9034104ee09d809901260c442838645015a18f42f9838f0be2039c1f58613101a1674407840d0dc608a442984130e862594438413b89ce13c405b8a9b13be029444b89e10abe02fc45e88c301b223541a781ad1006200418c8067000e137427985410a8e211c425805d0336))))) (q (q (q (ReplayFast.packedGroup 6 0x11241c340d785fe27a206ac20b00761f5a066c8b913d1032e3f083bd10f623ba05bc9e103460d9c260836e814b1a74342865881372794351876f11d6155a048c4ab0ee502263a7898b0a55021e4ed86870c9d00ee105803b0401020e2818a9109fd01f6519820480f709043a7840a80e70d3c271406f8eea07d44ec406d93b61e5c35d845c80d32624286406781120bb202ec9d90852045a026c2290a5900e604888468023005c00882c50a520faa012c6cb13bd004e3dd8468801f1f441b5400793ae22b433f400193be00044ec800713b6137427980390026003c4ef800113b213c427384f30a82151c012827109e6277c00089d909ce1ec44ee83d913c213c41b3849911221dd41a780b71059004e30a874f12de004c0b18015115a08cc28189d7086e032a012c025069e138a012c9e10f62009405f84e280732784007800713b6277c00089d909e2139c27985410a8e225c267834f017e00e40c789de807318543d8802584e227844ee84c107aa207c3f9807c801f008400c800713b6277c279800f0e9e122c30a89dd04e2207a007c021003e006400389db13be00044ec84dd09ce13cc00782970146189a007c9dd0d7600e418689d705ce01d2000c4dd09e6277c026874f00f60004007801700ba019c039400193be01343a787550eae278400389db004a277435d84f109ba139c2798a6b010e13ac037814d083e000418c806900b2140401b859100da187c1738567128e0c7a03dc9df009a1d543ab84d113ad01ce22086de80df13cc27384dd13be001c4ed802513ba1aec026874f083e25bc4f084f10852063c119877f00e610bc02c406d93c201244eb86d7100610a43ac809300be0f3c068827480d30c94193404d93be001c4ed802513ba1aec02684fe80b30f6c0d083c9015e1d42026c9df000e276c01289dd0d760e144eb808113c210a42b684f109ce13cc535827101560bec1458049009e0a5c14a81a100ba0cf42d080e307ed010e3aa82c8804b001c4ed8025035a010c01284f303d5010e4eb811909a1009600389db09e2137427384f3004a017403484e3060a0d3c37f855f13c2015405087b2804b001c4ed84f109ba139c27989df004a1aec04289d700862784275804d00b2277c2af89e1000e276c01286bb010a239c4eb40598ca602541a183ff118e053402c4069836e06bc4ef89d706221e5c26888ad0e561664042806d09c60c142ac875706ce1aec1a7863713c201a42608055092d013618283d88087001c4ed804313bd009600389db13be010c04d800709e21374037802512de276c06a88d513ca0c1425d807b009a126446389e1068a1e82026c4bb13c213ac3d080fb068a013203dc9db060a03544ef89d7115a17bc05280a1010501be00389db13be13cc26e81630d26005427880cd00f6126451d8437010a154c4eb806f01a21e82069c09901260c42066c8c700f5026e1a784e280f7139c279870713c20c14275805500f60d52034c9e100aa0d542298082809b05340cd804d0135005617386b104c5004e00389db0026277c04c80930621004e4ef802513b2001c4ed801313ae1e5c45684e3096a063c31986148027005401289d9000e276c00984370195004e4ef84f309ba001c4ed801511d2278401289d900d2277427884e70a82151c2a98567118a09c41e480cd07b20a5c271818f05c602fc22b83d50025032e4ef84f309ba001c4ed88e913c201a44ee84c109e2139c2a0854711da138c1a780bf019627743a7818f0792057c1ed821b0afd032e2f580b7105a05c410580bd051d02de4ee89e109e2139c2a085470036012c2378329020e13ba034c00713b6137427989df0d7600e418689d70d6223a2012c0b713ae024c0124043806a2782012c9df09e6137400389db002a02dc4eb88e9004a277427384f30e0e00944ee84e709e6032c02e89df000e276c02186c10d8600944ee80b713ae13c426e806901a6035418284e3069e0bea06ac4e30c8e1852069c05513c101ee1a784e280d31d5c18c8037000213e43ac807a8087001c4ed894713be14dc2c8855312d21d5c3aa868c804b02dc4eb8015000e276c27884dd09e6277c35d806905da0a5c4a380250916276a012c101052a0c341898591004a0c642a9402580ba001c4ed84f109ba000440087d10ea600940cd822903421dfc424865d0f2a27840278274804b007402e89d7000220040a6819b008600942c180f480d3001c4ed801509ba139c2798265015601a2065c0ab0c4d01ee4eb829500f503263a782c0816f001c4ed89df023202dc3ab84d0816f277c00389db02321e5c00a84dd09e613f41ac89dd04e202dc28084e3069e191c04180ad0c92114a05bc00713b6277c3cb835904e20e1421b84fd115a029205ac295052102964ee889711260d3c4f083670ce501ee17683d3079e066c07181a1004a03d2036c1190bb61402034c9df0e9e145c138828a80b307ac0cd880905b206840348728808f0594126833102d1005600389db13be011c35d80b500f601b402c8015014a024c14b80c2814b01740a680a4816b02144eb40a589e6139c26e8093019202d40f584f1014a010c1fd80b707a2043406b80df04e9029605a84f3012613c426e84e7019602ac05b80a4819702ac08d4043858e01740d0819b00860472064c0af01721d4205bc3fb07a2035c1fb40b58852) (ReplayFast.packedGroup 6 0x88a0f0c1e113d107160e289dc824f235411b409b824e026a0d9c31503650d166a4881286833524412433f9a9216c212dc72104b50cd63908d3285d70bac12d433385d634ca12bcc7704ad051e0a38c4e8663051c628400b828e002a0f8c1f1189d0cae0f88c50865307c400540438086121a193c04309890ae60218c4c84fb09f415c432584fa16220e3c1c70571035606a89dc819f033c10b43018602277a098c13113c90aee15d89e685b70b6c4ee429d803e0a72123c24713d101a603489e8811302244f4422b84562792136c99904d9048609084fa81230ba40484187821e061a18fc7d313d1029646f80a48547200400742238b3e0a8c111431798ae0e8c2d14315838e1622185cc57074601fa181c3430d6d079e0f389da8397072c298830a86031b1c25b42ff915a224a17ec0930a1e09243a242fb862e276a162c02305890be6138861480fb2774263817d04a60c1402a807c8263149421d40e39316235407181a7152a04c20a0c9d70b320502179c4370d760be2178c66d13b9061614b83ff03090a8628782a10002110c28242ed902a34942bb4287860e0a1a129c9dd00aa131c129402b93be00ac171c03513b90b864ed85d90ef1079e0f3853c819f1a24067819f8fa2067a0f0c1e100d10b764eb85e306210b6e02a832285af0b9420542d393d20bc4550876a859f27943b486aa859b024c204422d873e08b2100c07d04010b2612d8d1105d50b1600e833d03b90aee259853885070c2414141bd82c206f2053c0a717e21e5c4ef412f9006163a053c2bb03e604bc05389df038e2dec4f4827d16ca186c30e8619058a0ec416086c902a10b163ab85070c82225a160c9df06320fca15ec9e106860b0215dc79713bd029e15d812f057a27840e38b7b0022276c13e8b65038e2dec053879113bd029e4f3813b0102213428780a685830d8c29642bd8f2e277a15dc8c1025e09f45b2861d112d0ac64ee8c0509be093a151c59310b903764f2844301b90a8621f8a6b05f909a645688928173276c0b080b904d1000e15083dd00060a1214ec01900421b8a14cc3190a390a461148274838b0714142c52905090a1e264852080e3028c038828a850b0e7c416427f838a2772137c78d0f3a27d2132c9d713b607d43fe833884bb014c0d041e38022174206ec9dd13ca126c17980dd03c5032646a80c884b716b46928d3084ab279c26081c8802310a405583430021094613e8250844f05f4113425393ba05f4396420d8fb2249c106424f981e216a052c10f0226049c3aa80a4849b024c133831b0f99091e46a85f680ff318c63c407180e201fc1f842439832306c39b873d13e906de3a381b68473101444f4207980e27744ed8bf1040d08de1a689f512fe25f2119c42713e508b6292859681c3058c0708a9f11e508ae49486a1065d072e29985290a5507160b882110389054640181ca829f27943f28151029e090a0f1c17d00761bc4464807101a902e605c80bd03c5089e11389dc83eb07d44ed4227898e080210ac3270649084e3f689dc841f278469287c10b5d083647b8a8711e5082e14a82da840f19b423c40c593ae1e442ed8629018a138a102c9db0c12251c349864e815b02b42158508810f276c360808683eb166429b41ef902e06820f5c5ef13bd079e546853a83c3112446a83ba8123106c04841dd873e0b641fb41d98f6209c412341d593d223543b34187821600dc0c340df905e1ce406f41cd8d4a27820e4c9e709d60dba0e2c9dd0416283c10641bd847e0f220dbc0f3081e087a0b9c34107f60fba06ac0d502e606820dac5c90ecd06961cf850c83231454109418d914a20720c5c2870509062604982630d72143c28941878d86181a0c2c0a31109060e4f384bb0886128a0a6c23f103d04fe3a787910bd504161828055041d0406129825509d5010e36c82b113b500f627e85530aaa27741388055040210dc0d289da801b112422184f709c227944c487dd0202277c0c386d70892262422189e508b622943ee88a309c2114427b844f09d213d40c7897d030600f40a684e313b20d3c4f088bd008600340d683f313ba214c09f4043833600b433280430b9e0d344a181848087024c172884704c60f6c0b1800310a6085c2a683f2807b13dc1e18183131222940c7844313ca116c3ee84e108a213dc22784e909ea066c30686810312066c01e860d13c21c8c4ee832b0086024c0824189833e138c4f0834f0d2a040c35389dd13b20d2c17781890bbe08e4247418981261c2c22a82d88203276c3cd894711de024c0b1810108c2277a0c3c1270242136a0c2c7930999060e1b386d48303067c2d286248137043c04d4147849e30640f881db17e22fbc51f8c1a81970efc0654105828e041209cc13913c105fe48489de82df174c4ee400f91ae003a00ac78f002901ae263806a82d313944ee416591fe277a0a5c41b038905164a9851a8107020c4ef40c392f627a2033c3a500cd01361b3804c80871b1c021408f811e030a0a1c34f06e504ee1b2877c825f19d43bc41238eda27a208ec01d0032087a08dc023003e087a086c9dd06f20ddc19e85cb0411041e16782e703b903ee21a898b01261d1207cc46d1069031631680c480a70e24029852c81ef175426a40f593ce0dbc51b84a481c723544c5862e81bf25442b040d993d2279c45c850d13ca)) (q (ReplayFast.packedGroup 6 0xf544f4413183ea2762090c52f0505010e094804282230444090412984fa0ae2086c72f087104060d9885a816f22ec1bc408986b616d200bc00311da239c4f0400787ce35aa001c9e7000e000c00b817d0976110c09889e0802f000c4f3840f13c1001e003819f0d2623544c580030192240410b400793c234444f3819f0e9e000c09485cf13b623544c5826d021a068c00387ff0e2e1c1420780c909c60f0c0c18901117a18ac2b0834c800f38546928c8117e2076c194819f0e9e04a40c3832b0b3e0abc4f380070006173c4ed80b711aa262c0d28ddf0fd62dec1af8d6304da04346cf866d1aee301c39d884509862174175835b0b66107404484bb034605bc1a485310886060c1c5814b0ff6005c080892b10620702044ce4101120b544d180ef0b7a34641d28d2d1b0621640ac4129800e239c4f0410d833e279c00081d4800707cc0cf800313ca1d3c4c5869311aa138c46188bd0b9e0fcc10b40f980160c5a078c5e1096d000e6ef89e7000e067c4f281f313b61d3c2e780b706be358c13683cb11aa32046888bf103b60ca40c3832b0b3e0abc6f78d771a4a367c07889e7000e27840cf89e503e6276c3a785cf016e06645bd8d9f131623546928ddf06be358c13683cb190234445f881db0652061c195859f055e19b46f78d7703260324271807318ae0d744cf88bd10ba16f407c82eb0fe224f41ad8683025208342d98d830006197c20e8d9702d616fc3a08c5f012e1f7c6fc8d191c1634b442c81ed0376378c6fa8e0709220d840e1883b1c2a119a078ce4101120b541ae89a30b7a21742d787f106b61a0c2d98d83083a365c2df8741012e37e47058e150b0d005e26081a302e209fc108820900a203c4054827b080a055c00b825481e3105c07380f1057604341bd87d4816f1d3c1698001016d07ce00388e713c106de0db87f4838314941cf8417088601ac20081a1015203ac07284eb06fa014435e419f93d2279c1ea414b8956052a0ccc529073e025400885cd0982068c10281770209061e15581f282d7071c15c884516ce1cec3f48c0682b3365c0f68198810f0c141c8400793c2001c04389e7081e2792043c9e713ca110c0e9400793c2275c4f380070f7e27a41ea400793ae102c04389d7000e279c3c881c108ee11643a7832c810f27a408c89d70622176c26840618982276402a8429060a080c191837300c220b2003c40b13ce13044eb808706220b7445688530bb6056400385f102d61d2c0c3803704320f620c3c9d7062222b40c385db033e190a043c9d70622251c2ed8086881707544ed89e70346275c294885302b2001c300839f082e102c09f80e304fe132a205c3d513cd05664ec8429060a07120abc19b080a05640ab40f381e61d1c20544199aee162c1a08d82872f35dc2d9835e86830e5c1a0441781460ffc073429b98da0a6c6354415804600841db4137826a04dc3d244138032006c1db440f93d21d3c0ea85ed03a5102e3de821e881334444468489068109b6455826c88030e7c16c80e687e717f41368350830725240c140b78daa003405b43f190ee00c20efc0250346077a176c2ed1ad50e16607838487b31e44370860907b1086602b870f04320eba102c0670205021e45689db040a021c3e8864287df1d3c4f440ef98ae03ba1f5c1c704fa2dec0338b6480f31d3c03c43e990b20d020a9c03702a50f9e1db885887bf223c0df43a59a320e92077c84501dd0f764228876832b105c10f411798960652050c9d901421bd408b43a5866a0e920b5c9470d2605ac1dc85fb0fa223ca0efc9db0d26077a0a4c0ab0a5205221ecc6930c7d02264f488d501110f5e41d8e1508cd0f5611f832c879f0064219427384f209cc08b42ab8fd21ec45b3851717e209f20fac2f1180a27745bd89d716ca1bb415581f48793315c1d1847c868b1cec3d88b7c837f1b3c1a241158746199a077cc5f00630e8c3ef402f98860e32014c1bf13ba00a4012830d13b200c4017856704e203bc1a784e281df02ac08a402993be27a40d889db006200a40778031037e2774012802f079103be35880ef115e063a1e4c9e113be076427f43c784e20a2a0dac1b513d1007e010801f00320b9c3c7879700ea275a1e2c367115e224a07ac9e7098203d2199cd1906650f0e44983670ca227821e0cd1b09110efe1d087da877b0d9c44a40bb818202ea1ddc327107e1b6c0584025838200944ee41f5908a306c60c89d916f615a40fa43b78f8227821d9c397067d0eb613e82b117e10eae1a4853108521f8a1d4c4df0e7620fa01cc29700710bc660282f0836f06dc41f43a5868a0e5e6928d2c83eb211435682b883bf276c4a381f4808f068401f804682ff1d5c0bf405b8b96068402d81de872302ac31c8a430dd109f613e885b10221e7c1284201840227721c7c83f10f90e3643b83a30fbd0e1e4ec8b7b0dda0aaa1c2c85b0d6a071a1bfc8bd06f3228444e4377907e1ad41934155886a0554372437393b20c1438a436f838e242c5be436b806e0bfa150c39f05410da60d6860886bb0cac2c9435793be1b243ff42a18a4e08fc150434b84a220fa141c42d050506663a0809703760eca0cbcc570746065662f82808327065c0ca819303320d3406441c7838e216c408879f0e750bc618a8c0f10220ac45f8873a846f0ae44228bf109be0bc45f742238b36) (q (ReplayFast.packedGroup 6 0x27643768b7b046e317c64087de80c3120442c4027804e278202ecd7706be0742013c9e700ba275c01380610f7d02663a789d70f2222b41d880c5059501864eb89df13ba13044c587910e9e04fc00181df0e4a037202ec9e702ad009e01389e700020cb202dc35f110d01166408138804f009c07989d7115a0f0a013c9e7004e055a016c7270d1e1aec31f402793ae277c07989e7004e068c4ee802d13ca235445683b105fe026c3f68803112e063c4a989510f7222ec27e897f04dd00b60d888ad076208e405881ad025e0b02013c9df13ce03cc4eb850f004e06e4016839f0a52011402d89e110a601cc416404593ae03cc4ef89e50a1e009c4f3802d0a520e7c49481b9115a0ec44ee89e10162029409787b1082e140418c8359035a225c26780730f1a1e7411c88bd118620b40938045127a1ccc4a8856104560e6c415402d93ca235445683b113ce157c17f89d906ce200c4f08897031e10a43dc8213117e22ec4bf849f005a27943f6809909f900b64ee8055060a0d5419181cf0539009e4ef8e1513ce27941e58def13ae367c0798d1116ca0c94621815903e2143c1d180ad1aee0e7c1af85291bbe320415780270cda016c60382091896164c42e82eb00ba2784692841710a61fc4016830508520712016c2b9005e34641558d2d0792095c20484190e8208446bf8d6b1ada358c0f78106804f2d941928c4302b234444eb80f313be279c28780ad19020abc6ef889f08a214a41af839f1aee22b41d88e1513ca0f2c6f78d9f03e22774602821913c20464625859317e2217412882eb016204bc3d88d2506320b041ac86130fe206b43c6879d081a08e4275889700e607e441688bd118622dc08e86a7024e16cc43b893d083a16fc0168163004e098c320811280bb14a41cf806113c1016e44f845113ca23544eb88ad0762046402d812f0f62278418c82c106b213fc26081ad0e2e1c4411c84eb112e01440a188bd11860cea02dc52913b202ac182828b01fe02d40c583cf052607f40fd812113c2276418280ab0a520e7c214809500ba0b141fc840300b502c65b28325188605646888c81055e07c410c859310ba0bac60289dd02322fc41288c4b13c2377c1af8d771c2a27941e58def1b3e03cc4ec8b7d0162346419a83b318ae07cc446840908321d041088d7f1ada349409540ad93ce22b42af82ff13b20d9c4f0890501362774429830500aa130416d8203089a127c0e786e2813727944d388ad031e23544be897f112e22ec45f84fd029e09bc441893d01be25440d3809b01ee0daa04cc95104dd022e4eb89d90dda2dec5b28c4b020204c203bcbf10252310c1278206805b377c4f288d5079637bc688830f1ac60e8c0df87df0cae34643a08d2d0ff221647058661053e378c099402788a213d427489d913ae2784456850f044a098c03b8099011602e42758405090600b401381e5017a02b42af89d8815b13b403281a10802001405f80ac842712b4260821281e7279c07981568293275c4ed87970e36052417189e08293276c4a389d70b320b542918312826727946f783cb0ced03ce6ef8d1116ca0c94621815903e22fbc13e85930b56312c4ed894713ae367c4f388ad13be1e5c25a81411c2a0ec44f08d250266157c2ca865b1aee1b740c2827b06be03cc2a789e51bde16bc1358d6306b60a64603825105ba1fc434186570e8208446bf8d6b10b234b468c83f1190104ce4f089d713b61e5c25a89d90852276429480ab02320b144ee8149060a04ca14cc44b053104365b28b7b05720dda082c05513b612ec0be830504a60bcc0868104862300940b242318a62180a0f7c02b17e1041e62b88210462135c1db40b980ee275c05c86fb03de041a12bcc4310b2223420a821f079104e669282570ce204e216ecc4310ee044206dc0db070109fe62b83a304fe21f20acc1f1033104ce09983da8233275c4ef86bb0232056416e428387be0a0c341410f821e042c268415393ae16644ef8797115a056408c814102a50b761b589d682672764024813300b90b5629a89d685a7310c4468859082a04dc169412b980a04ac4ee41bf8d0606fc20a8413054e1f7a13fcc0504fe2772118cb6513ae27645bd823085a71cd41e442b996ca0e1c4eb42b58faa0cf41f142ab8d9a0eca141cc43082a104c09b82a70e6a0e3a095c821082a104c09b8735054e208c5c88b8f0db604ac2a7411187460a02078c11101e102c65be89d9071a093c5c88b8f0db604ac058427f93b62fbc26f834a826b2d944eb8135107d09ee287800108860c72118c6ed046107ce1d18c5718862d944eb83c90fea04d63318327077604d423241c1838207ca127c03107e21ab40214227812e170c1e58df084330c941d642178662164a0f6cdf5038638340f641f59aee0d7c2d981f484231fe4705847b0b6a1c0c20e8de3038237d41a94209841209f20fac41d03e907ce0c381f284131ad41274101838e1ad408041f58cae07d20d9cde3036507d62df8741030e1fe40f9c1c31c1607b623d818283830ad42e041bb856a37ea04bc0970b8106ce04b8dfa834b360c2db419f8b36168a0ccc3290b3d002e005859e830f39042e341839c8216120bfce430b8d05be721858482270264283406180c2277204dc1130135016e02d89da81e303c44ef416b844e27720acc17f13bd052e2a0814a82af) (ReplayFast.packedGroup 6 0x9e01389e9047e0012013c9e113ae01140028241004e00ac039802d048208fc3b8803b01e22794299877b069219aa016c9d9047e1dc44f283aa8057277c013802b13ca38541e58def008a358c5b28325188605646888c81055e07c44eb8005048213f43cb8bf104fa164c42e82eb06b634943f88c4b047e315c62f81bf1b3e377c0fa402b808a0eac4eb89d90dda2dec0138b65064a310c0ac81f1000a090468889df0a3a276c5f8808b054a010c26185ab1c2a320403b885d1a4a0bac6cf823f1a2234640228d2d06be009c62b82d30059009e4f389dd00560154214802713ae22b40028241098200bc0d184cf00a61dc44f283490a5900be013814913bd00ae4f389d713b2009c4ee80050482130401589db0346014c03487710892074a013c9e7008a0d7c6bb8d631a222d941928c4302b207c44ee8c070412164c2d58c8110ba0bac1ad85b313ae312c0028241098207ac01e89db17e219b4128802f1a320e9432b8d9f004e014e124824b09e613dc0e4403d93ae277c4ee8005048207ac260805300aa10a445685990f2e02d418283b90c2a156401e81ad0c6a027427580a10399014e022835f1aee2d941928c4303e2277460382090b26014c0028c8110ba34446b18c4b05720184336802f074a195c68c81590b560bac1ad85b309e6367c013ce150cda0f244138661004d018600289df13ae2764456824113b60ce430a8633112d014e4f389d713ba001412081eb00a6092412584f704a9014e6cf804506be35dc6b18d1116ca0c94621815903e2277460382090b2616ac62582b900c219b416e82eb06b616cc69287f110ee315c1d18c8100a6026c09c8d19083219843a082bf1bbe3854062406193ae00144ef89d9115a276c19c879704820d64319889680a7301c4ee89d713b21bb4086404593ae22b40028241047e00ec4358896807727a40588518800b00144f3402d8fe235dc6b1835b05060e5c32b8661004f1d0415f8ddf0189001600289d713be009c4f4802d0e9e1fa201cc9e913161d3c456810f036a225c28888690c9100b64f08d1116ca0c94621815903e20c2c2d58c571b3e00b4002802713d200e401d8039004e27a44eb88ad112e21ac058851880770eac4f28def07961dc470a8d631a4a320408c885d17e20bac3f8827d06b6312c62f81bf1bbe07d201cc9d713be009c4f488ad031d00b600289d713be27645bd802d004e27a44568d1116ca0c9462b803901320ec462182991a4a0e8c0f8815901162fc403f8c5f032e0a9409a85ab05d61fc443e82ab004e27a44ef89d7000a02641d1887d1a220e5c68c8d250fe21ec4016812f115a0ec418c86131aee103401d835f004e27a44ef89d7000a0e8c43e8d11025e22b41d883190ee2358c1d286571b3e1d0415f8e151bbe011201dc9e91a4a34b44f0812f115a0ec418c8d9f13ca0d2405e8ddf076e21641a0803b13c2377c4f28349017a12e46f88d9f035a02940398e1500a6018201dc4fb1c2a00ea030c47f03e900e62af89d8805b275c01389e913be00144ed806d0f2e251c01686bb02a500164f089dd01aa068c042830513be009c4eb88ad000a034c00180ab10a610a402a82db056a147c297803913ae009c4f489df115a001446a807d01a627740018085060a18e405580d510a610a415a84c100aa080413b866d1ac634445b28325180e08241958199042e16ac6218c4b032e0bac1ad8c5718be0e8c6f783cb1b3e01845f88251107e21f41d28e151bbe07d201cc37301ba00e4096819081bb133c0e640d593ba021418289df13ae22b4055820b13b61e5c25a89e1098210a402a80d513ba0c1432d86350c6e061418883bd039903561b986bf099e0e0a069c9e9031e091a042cd1116ca0c944ee8c0704120cac0cc82170b56315c01389df13ae22b44f4800511aa01f46b189d916f60ae4376855f046e000c0cb8c5f18860bac1bb835b13ae009c4f489df0abe35dc456800511aa01f41af8d631a220e8c43e83a50cae16cc6cf8741057e377c70a804480fb27a40c78068808b0d7c1d1887d1ac60e9432b8741018a1984022406193ae277c456802713d216643cb89470282034c2ca8155108d00164ee89d713be009c4f489e5000a1d3c0f589e100c2094c4ec40618abe000a01dcd7706be195c2d98741057e37c44f281f5018a3804701866f00c21982002c9e113ca00146888b65064a277460382090656066462185930b56312c0cb82eb18ae317c1d1817d13ae277c01389e910a601f44ec8b7b05721bb41bb887d1a320cd41d9803b13ca001403e855f13b100ee11881d308fe112401d80691ac60e940138d9f1bbe37c470a81f4807722b40c7400593c2277c4eb89db128e1e5c2cc89e513ba009c4f48005020a009404240059a222d9419289dd180e082419581991886164c2d58c4b032e0bac4ef81491ac60d6c70a8bef04a2275c4ed8797115a050405a8c5718be0e8c6f8802713d227645bd86ed0b2a0ddc36e887d074a00146ef8d9f03e900164ed894713ae1e5c4f289dd02fa12ec45688c10f9e200c18c81eb05f214c40b5803b051a220402880d5000a11c413283690ed103166f181bb0382089c1e581871be207b205ec53101460ffc05cc3ed09c502d64a387d108c502c654f8510815b0d2402940a58a620d94275817b059d026e4ee8b65064a301c10482b913ae)))) (q (q (ReplayFast.packedGroup 6 0x26e4ef810513d1024622185ed13d100060e18183000205ba008c01113d1023605089e8801300244f4406d800201b2041c00102ad020607089e880f303ec4f4407787c227a203ac75313d101be19789e880cf23744f4406592c627a202fc75713d1016646a89e880a726144f4404f931627a2024c75513d1011e192835d061608640f88017188500ce4f48757019900be4ee821905e22d9c5be80a70619007e4ef834500f1004600087710eae1d542b940018002279a006c0bb08e900064f0800300020034017889f089e277c01989db021e279400f89dd1bbe0a1c0238bef1ac613046038c811bde01240088c43028e0c2c42e800b0566315c1cf8529082e0d7c6bb83a3047e367c1e5808107d602a45bd864d0c4e039c39d87df052a0fec12d83b7043e056c1e4841d00ee16fc341802b0e82367c1e5805301fe03c2024c8c7047201441d7839f0022024c287823f09da019402483fb04360f6c038404981fa0f44457808d031e0be40a6402f8abe2764033801f13ba015418280470022024c28784c1047e277c00084290a5a1ecc04f8355004a231c22783a701a214143988279031e00bc18d4047803e27742608367008e157c03789d902d2019c27540478022310c00f8c070016320468882af06ca00cc5f7800d1ac6051c1d18d9f021e27941e58def000235dc294839f0472377c20b808107d602a462b830b16f6039c326885d0e760fec3ef82eb0106026c10f802b083a0f243a085bf07820bb402740338022024c287801f047e0b9442982fd10f200cc1b3836505861dfc4494033802208fc049850f108e0a4c172801f10a60b34206800101220bf44ee81a30066113c10289d90abe0a1415d80e28067000444f400d803e27744ef80010df200d44ed800d01e9007e00f89df0d7600cc4ed89d902760044172823f0002143c18d82fd081a019c10282c3080a13ac10a84290a0a01d4163804904e500ce01989df003e1aec4ed8011066e058c08789e511aa000437c867b001a1272019cd630022277c00f86bb13b60b9411f840d0a1e0a741db800105fa043c4f28c4317e2076c0f88ddf0746367c1e58c811bde157c6bb8d25113e0d7c227820516f6071c2c9822310ba083c0ad841d0b7e34443f8868300561d0402980f1106e19c43ef8c570c99007e019855f002200044ec80670a1e14a4055842904720b14063842f047e007a019c011000200cc023401f80ea016400f89da808f27642148081015614a411f850f073e0b1411c86ff018e10bc02c40338a52004411f89df021e279446a8001020a12dc246896912da1d5c04984e3021a01cc280850f113e0e7c14e824d031202fc457815f0e621c2c227845107b6032c023805f103203b40a88033052217e2088cbef038e310c602873b07ba21f462b80f6821f0004221823f0459007e4ef801f0e1104364ef818f0ad90046008800282130c644f441078ce2035203dc2e502c201ec2f48782820b1d54180407587b60b940de8074815b278425c80ac814302ac182801705ca024c1ed808f03420584050843504c100264a98008820325fc4f440fd8a1e0e7c1e940e3884608ca06acc4301a9037e325818081ab20dc06a80fe816721f41ef40998746315c621831503e20c2c04c40af816602bc1304017802e000a064c2e70aa902660e38116812b310c18a81f105e2164c60289dd13b62fbc26f873b0131020e68883a480f309440b28b6680e3024c174851504cd005e00b89de809f03c4029401193ce277c008874f02ad00460ab89df002e2774027826d002227644c588d506ae173c064819309c622f41a68351127a037c451820d01c61f442eb82c0809f0a844f2401193be00443a78156802301c4294807913be005c4ee86bb13b627840a5813b00ce10141cf809507fa0fe436581e3002208140b682d9007e013c3f4808305de1f2c0848101045e05740f24083807e01244ef88d106120bdc10e822f08061c6203cc04f010501c64ef807100f2055a038c2a113c9013e4f089df002e27743d880fd002214a40558429009e0e7c2e882c500e100f6367803c81fb277c07e807902ad04062a384bd086103de60280f713b903f64f289e10972110c4f2852713be005c4ee87b104e2142c21480ab11a20d2402481dc80a7218c03e82b700a6381c1eb81c280e3276421480ab04e20f1c07e88d100e202cc0bc404f93be005c4ee804f018e076207fcd11008903de4ed8bef075101fe03e807f079637c415b40f381d60972078cd7706be152a077c76900d503763418d250fe1034e1af8d7707d200ac3a082bf106e034a06ac415026e02940db40d39afe1c0c43185c300c2034c0e1400993460022069c18300fe377c15b40c58ff201f2005c147001502f6198800a81630214198403187ba00c2052c41508260a9a050c1710416062c12081ca813b22fc0a2409b8086056c1d28d8b1b1a10440ca80ee808b0f0417640398072134c022409987ba0442045c32504120862042c2f1062a0e1203fce0d11b501f670588da80ef346c19a406d9c2a05fa030ce15030d014e70a825e808b0cfc0d2404386b6069201ec33f0b6500e619f85b4805f0b9c2a9402d814a2792013c9e912fe2684289400582020862001c003047e0012001c9d7004e000c4f487be8007009c4ee89d70006277a015cd7706be195a001c0390005) (q (ReplayFast.packedGroup 6 0x27844f384c11a4a344462184e3060610940cd8071035e05dc640828f060a0c1c17a8b7b062a07c4185885d0fe200cc031400180561d0400082ad00420224452806f01ea008a000c00313c2239c6ef8d9f003201b403f817d01e20074000800313c201441a4853102fa279c2608017012600643b482cf00d60164495800d13c2279c028876900d6005c0438b7b02fa349400c8d11188600d46b18031052e03041ed83b701ca20dc2588671033a2fbc64080e28063000c4f38d1118ae005c0438b7b13c200d46b180391a4a005c0d181e903ee32045f78c19180e071c39d8030807301440be88e70982349400c8c8100721aec2b681ff04820a3a01ccc07010a0d242988c571886036c33880d5106e1cec69c839917de0dd41b681a909420efc255811f07e900364ed82e5034606a40ce83bf09d619f420b821510ea1f840d088f7086a0032000c03f000227841a489e70982138c03986b704ea0d9407580ee8003000c4f088e700da0064640808716f6279c6ef847f0342025c000807d0ff237c402c8039047613ac03982448047074c22480688043006462b801718860e8c0cf8d11011a008c010820f055e3202046c00318ae005c62183a3033e320415782eb10ba0c2c0f881db062a2fbc0468b7a800b005c621831503e20c2c688885d0fe2000c00b8c43062a07c4185885d1a220e9434180db026e02140e384d9180e2fc400287b10d76112c5b38787016a02fa037c0fd114a03d2031c00318860c540f8830b10ba0e9434180db0b4e071c1c982cc8053000c025804d00b2006400b83db13c2239c4f384c11a4a315c6888c43035600a41b284e300e6050c03a80d7017e02bc6b18c8100c61ec430a8bf105c2076c19585930c9a036c42e8333037d018e00189e106ca005c603806316f60c1404781cc80c7310c18a81f1061634941d18c57010a193414087f1037e3202026c01913c2279c4f281d3068e05f4223801d09d6066c02880730489012e4f389e10982006402589e1067a0fec20a8d251a22005c621807302ce0e84026839d00aa01445bd819b062a06bc64081f1061621743f880330d0501364f0833d082a279c2608d251a2214b41b386f90e56358c5b38683008e1fc442e8c80809727940e9834702fa14c4223801d08d613ac469819a8067358c01984da807f0d2429883ff014602e201cc003002e024c62189e70c1e0b5c4ed8bef05f2071c02f804901b6044c074401d8a620e8411e80a902e60a2200cc00313c2239c2af8d7713c2279c00e89db006a0d7c6b1801b0032315c00b8c430746067c6888bef03b607c418585ab041e056c6928413023a32041b7885d01b61fc43388114803b000c2af8d77002e367c00e89e10126104c00d801918ae310c1d1819f1a22279c172803f10a6018c0258b6701da011c64088af0b56026c42e820f0072042c40185730196358c056835f02b60374087403980063444692801700962d9c02389e105ca00fc00e8093190221743f8801b0032315c62183a3033e16ac10780ed115e0ec44f3885300c61ec42af8d9f082602fc30a855500e62fc405380ad01b627946f7867101fa0fa401c80d28097018c4f089e710a61ec402584c1115a04bc1d880bf09fe1554449807309c61c4438b804d015a230c45e806f11062792031c36704d2000c172801d007e024c1e280ec803b000c4f0804b13ce130469280170036007409e84130032315c62183a3033e3444092806313b22dec18a81f1061616ac1078d9f0abe35dc27686f91ac60d7c6ef815b083a039c1b388ad1125039e5b380050c9a0a043f8868300561d0403f80f1106e320407341159ac61a0c41b805b1b3e157c0788741057e377c03f40d39ac6034a089c003006e310c08d83c90e76301c35d848d01be1f44068410f80560382041c00303360efc33c4033810600ca086c08305a10046041801080c3020c030408d8106023204dc08301350026041800881a7020c06940278106009a01dc083007500a604180288213020c0da410781060782040c08301010416041824680d3020c03441018106075204fc083013d03f6041877080f3020c03c40d78106035a061c0830185036604180d881f7020c09140cd8106033207bc0830ecd03d6041818f13d101de041807680eb020c03a40f381060aa44f440c78106117a037c08300dd02fe041810880cf020c03340658106019202fc08300bd02ce041810080b3020c02c40538106014a057c0830ec1013e041804e8093020c02440a587de020a01cc039011102566218c570746031a00ac9db03ce1bcc0b180148107020c4f340459886011405288368087024c1ca8399082a104c05f400b9a4a310c602800b1aee025407b82b30592010c14d80b2801b02bc006407f8366089c03f800081d334440228d63006a2782009c473002603cc1c44031988600c408340a5814a12ba019c7610065039e06d867081c7071c06d40a784fa029c5b340e19bbe1d04156806d9bde27946ef83cb00d902266b1835f0111007e4ed8bef0d76007a06dcc570229031e32680c681a3024c14a870b0dce0962065c34f1129031e3ef8c80818b238c1e680e901b502fe1ed807105bd02864ed8bef03b60ac44ee84df180a09441ee827e80f727645be869708f101b62df80c500010186049807b13d10006000806d00c1027e18f818913d1) (ReplayFast.packedGroup 5 0x2fc03a8867112100366ef88b100fe367c381400b93ca00440048049001600044ee800f13b602fc692805f006e16444f28059128e301407c80a51886051c18583a318ae2fbc0ed82b10c9a0a0415984df16fa044412d86bb0482358c1ef8089001a02dc07d8027013a10d40298014801b377c01582ad001a01b407f805c802b0c8400a400b800227744f280a5001e276c26f800907462df40888c051886051c1858c5717de076c158864d05021f4403a82a3003234946b183df001600ac6cf80e08013000c00089dd001e276c35d804900be0904246803701be112c4a380670fa201d41bf800900be01242b9800313c2000460280f9014a310c0a3830b0746315c00789db17de076c158864d05020acc1648d2513ba017c024803701be1f4403386bb091a09046ef8d6301a2367c3ba85011aee00fc5b3835f02b60edc050841d07be00ac3a0807f01e220dc688867080132794004801f00ca23f4067401f813e030c0b180810166014c49182348033031c47e8076800f00ac3a080e100fe00fc00380f0801f000c6ef8d9f001e157c6bb80191ac60d7c0008c0501f20294621814706160e8c62b805f009214045b3808b0c9a0a0415982c902b6107469289e104820b942068c8101b60f7c015874101c201fc01f80f1076e20dc68886708033017c0248572801f012402f8573000627644f3800f13ca06a44f0813b13ca278425c8241015610a4298834901060efc1fb844506c60ffc009400f8006000460280f9014a310c0a3830b0746315c5be80850c9a0a041598d1105d60b940498d6313c234943f8801f0112277402c805f009200dc4ec89e71b3e09042148019001e000c00c80a51886315c0008c0516fa021432682e50126358c6928d110746051c18582810fe2007c02c805f009200dc4ec869704822774015805b021a027407d836b004e02dc04f805316ce12fc12181d7002d003e07083ab0972043407d836b001e093421a84bf107201041ed862500ae031200fc1bf1901006602f8049006e1d6200bc00316fa01ec3388044801b276c26f8c431902007c1e4400584821852000c0010abe000c47389e08003377c6cf89e10002000c4f088e71a4a012c026800d00aa2dec0378d63000a3202006c00313c2012c026807300b2006400b83db13ce13046888c4300520af4212800d074202a433c8c810c4e2dec29983e50a5e147c18a80c31ac607c421a830b0086217406e400d8006006400b804b07b600a44f389e1098201cc15e842500e23494688800d06ce1be4275872b1ac605dc6408b67051e011c182830705ea21745bd87f100c5003600180290096013400c801707b6))) (q (ReplayFast.packedGroup 4 0x24c354854901e602ea006c9e1000e14c41a4800913ce013c06680910d51001e00589d913c2002400089dd13ce0034364803b09c614cc1a78007020203dc08489e5089206b425c803f069200b40094007801a001c004803b001627644f384e3069e14cc01289e1015e03f403486f9020e03644f28449090a00fc1a48012800f358c0058001180a2dec0428d25012a001c6888670800f377c00089dd001a1aec6cf800b13b2157c6bb8d2517e22dec04c8c05010a0254447835f017a02c42c982b3059200f420e89e107be001a006c00b13b200044ee80090ad9002e4f08009001627940828059085202ac00682210fa9003600189e1001627940048105068608a403a800d0002301407c89dd01560d7c21480fd1ac635dc6888d25190221fc2b6802f1b3e0abc3d983310b260dc442e8d3905921fc40ad8683021d00360018009000227744f386bb0bc2276c0d6813b020603342128078801700244f0803b075621ac27140098006000460280f9014a310c0a3830b0746315c00789db17de076c158864d05020acc4ee84df0012276434b8b7d0222096c35d804900be377c01b8947001600442c6859113c2349438f818d1ac60eac1ef83b50112367c2808d11083a2d9c00b805b001a15f464088228023017c0248037001227644f0800b0756) (q (ReplayFast.packedGroup 2 0x27643d88007001a279402c81010006032404985e900c21c2c00289da801b002c4ec855f0006001c4f08175003600044ee800b13b21ec400489e7001a024c0648407003a13ac03989e1000e0034004800b13b200044ee87b1019214c41a489e70dde000c0ba84b90076003c02c890f122a018417d400f8006) (ReplayFast.packedGroup 0 0x13be002400089dd0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004200804600000400000040000000000001004a0100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004200804600000400000040000000000001004a0100004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004200804600000400000040000000000001004a0100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 85, 87, 90, 100, 154, 182, 205, 206, 210, 219, 229, 234, 250] 0x40004200804600000400000040000000000001004a0100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
