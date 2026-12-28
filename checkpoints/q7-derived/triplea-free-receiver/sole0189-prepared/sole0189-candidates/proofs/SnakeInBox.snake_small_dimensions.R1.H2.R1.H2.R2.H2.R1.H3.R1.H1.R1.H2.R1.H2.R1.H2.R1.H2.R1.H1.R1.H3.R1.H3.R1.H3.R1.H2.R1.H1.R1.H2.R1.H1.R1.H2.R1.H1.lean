import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23644c859)) (.fork (leaf 0xfa1e43a855) (leaf 0xf35df258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x9a11406805)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc758730c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1ec3785f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7e8fb)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1762744d88b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xdc5b1360)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1f21e43a869) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x16e25c49817) (leaf 0x13c848))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xd3da0246)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23a464869)) (.fork (leaf 0x1922a444885) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbad6e238)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e4788e1)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xe75c7250)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 10 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 3 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 15 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13225c0c817)) (.fork (leaf 0x15229c52889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x2023e47b879)) (.fork (leaf 0x13225442815) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xce595242)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f23c4748e7)) (.fork (leaf 0x12a23444885) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb55632c4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x13a26c4681d) (leaf 0x142854))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xe0dba24c)) (leaf 0x1e2384688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c237c50861)) (.fork (leaf 0xfe1ec3583b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d232454889)) (.fork (leaf 0x15a2ac5288d) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1161fb)) (.fork (leaf 0x1b22644a889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xd85a9248)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x19a2b44888d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xc0d7a2f2)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf3)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e21c437869) (leaf 0xeddd4254)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 8 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(inc h 17 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1f636c6989b)) (.fork (leaf 0x1ea1f43a835) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a29442825) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0xcad8e240)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x133836))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x11519b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xdedb624c)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x116a2b)) (.fork (leaf 0xfe1f43d86b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1762b45582b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1422644b889) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xd5da4346)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623c4688b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215424819) (leaf 0xbdd742e6)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xeadce252)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 7 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 16 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fa3746685d)) (.fork (leaf 0x106a0b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xa213424845)) (.fork (leaf 0x1d22a452829) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x2023e46c879)) (.fork (leaf 0x16e2644b893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xd1d9c244)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12e23c44887) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xb8569236)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023fc788c1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xe3dc024e)) (leaf 0x1b634c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1c236450861)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12581a)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x12223c46889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc3d8023c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e21c434831) (leaf 0xf0dda256)) (leaf 0x1f23846c8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 5 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 18 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ea1e43a835) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2a452885) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x120890)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1dc3783f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe218428849) (leaf 0xb0d5a2b2)) (leaf 0x16e2cc49833))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x17626c4981b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xdd5b3364)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ca38c32863)) (.fork (leaf 0x15a2ac5188b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1422644b895) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xd4da2342)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1922a44c889) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbc571238)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x42004)) (.fork (leaf 0x1822844f899) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0xe8dca252)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 10 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 16 2 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xe21a418829)) (.fork (leaf 0x15229c44829) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23d474879)) (.fork (leaf 0x13a25442815) (leaf 0x13b846))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x122894)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3105209411021441004) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11b806)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1422744681d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0xe1dbc24e)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1c237450861)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1c23745089d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x2023f47d87d)) (.fork (leaf 0x1b22844c819) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xd95ab248)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x15a2344280d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xc1d7c23c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1c62cc538a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21b434831) (leaf 0x12b8a6)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 14 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1e43b857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3a06c0a813)) (.fork (leaf 0x16e2a453887) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x121892)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1de39c718a7)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x10c611420))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xb3d60234)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xdfdb824c)) (leaf 0x1e2384688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a25446885)) (.fork (leaf 0x1762ac5182b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x13225c44819) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219431825) (leaf 0x124898)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x19a23445885) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xbed7623a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc3)) (.fork (leaf 0x1c22844c891) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21bc36831) (leaf 0xec5d1254)) (leaf 0x1f23846c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 1 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 17 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1f21e43b875) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf21a42c849)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2644b887) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xd2d9e244)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1922a444887) (leaf 0x13583a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb9d6c2d6)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xe5dc4250)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1fa1f43685d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f4708dd)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xdb5af35c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1a625449883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xc4d82302)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3205404805)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xf1ddc256)) (leaf 0x1c23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 9 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 12 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 18 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21d432835) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x11e21c07807)) (.fork (leaf 0x16a2a452885) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xc8589310)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x119882)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1762744d81b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xdcdb2362)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1b634c2d853)) (.fork (leaf 0x1d62bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x16e25c43817) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xd45a1340)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15226448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xbbd70238)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023e4708c1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x129822)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 10 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc33857) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1c628c31823)) (.fork (leaf 0x15229c52829) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2744a885) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xcf597242)) (leaf 0x400608be1782c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3105209411822042804) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea15429845) (leaf 0xb65652c8)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1422744a81d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12781e)) (leaf 0x1e238468851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1c2374688a1)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1422744c895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1b22844c889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd8daa248)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x19a27446885) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7f07e)) (.fork (leaf 0x1c629451883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e21c437831) (leaf 0xeedd63aa)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 8 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 1 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(prev h 17 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fa3846e8db)) (.fork (leaf 0x108175) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x19e23c2780f)) (.fork (leaf 0x15229c51827) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13a2644a885) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcbd90240)) (leaf 0x1171bf)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11a804)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xdf5b724c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1c237c6e8a1)) (.fork (leaf 0xfe1f43d83b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x15229444885)) (.fork (leaf 0x1d62b45582b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422644b819) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xd65a5348)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1962ac4788b) (leaf 0x11662526c))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11d88a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x60040)) (.fork (leaf 0x1c23045089d) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x12a824)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 10 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc3a869) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x105145) (leaf 0xc216428849)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x16e27c4c897) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xd259d244)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13222443885) (leaf 0x11161b268))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb8d6a2d2)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023f47c8f1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144858))) (.fork (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0x128820)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1c234450861)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1a2334648c5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023f46e87d)) (.fork (leaf 0x3605009912c25044018) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xdadae24a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a625c4a893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc458123c)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2a04c02803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0xf15db256)) (leaf 0x1f23846c899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 9 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 2 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 12 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 5 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 18 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1d432835) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2644a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xb1d5c2b6)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x140850))) (.fork (.fork (leaf 0xf21c434829) (leaf 0x12689c)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1d638c35863)) (.fork (leaf 0x1762b45588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b22644b895) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xd55a3344)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19226444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xbcd722e2)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4e01c)) (.fork (leaf 0x1c23045089f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0xe9dcc252)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 0 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 10 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 16 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x2023e4748d9)) (.fork (leaf 0x1aa2d44a885) (leaf 0x128649276))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xd0d9a244)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x10f617268))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb7567236)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe2dbe24e)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c236468861)) (.fork (leaf 0xfa1ec3685d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xd9dac248)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3e47a875)) (.fork (leaf 0x15a2744680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1c62cc558a3) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1e21c436831) (leaf 0xf05d9256)) (leaf 0x1b235464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 9 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 2 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 18 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1322540c815)) (.fork (leaf 0x16e2a453827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2644a885) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xcd593242)) (leaf 0x2023045f841)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xb45612c0)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xe05b924c)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1c237c68861)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x19a31446885)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x110a1f)) (.fork (leaf 0x1422644a889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda19431845) (leaf 0xd7da8248)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xbfd7823a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x6604c)) (.fork (leaf 0x1c230450891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21bc34851) (leaf 0xecdd23a2)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 1 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 17 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1f21e43b859) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc21742884d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x16e2644b817) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x123816)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1e23a4648a9)) (.fork (leaf 0x19226444885) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11c808)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023f4788c1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xe65c5250)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x2023f47c8f5)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1762744d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xdbdb035e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a626c4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc6585308)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11221404805)) (.fork (leaf 0x16a2b4548a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xf25dd3b8)) (leaf 0x1f236464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 18 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1e43a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x6a0940a805)) (.fork (leaf 0x15a2a452825) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1a626c49883) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xc7d8830e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d638c51863)) (.fork (leaf 0xfe1ec3783f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x119802)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xdcdb224a)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1f21e43a859) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762bc568ab) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x16e27c4b817) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xd45a1246)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a454869)) (.fork (leaf 0x15222442809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xbb56f238)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e4788c1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xe7dc8250)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 3 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1ee1e43b837) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22a4538a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1f23dc74879)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xced96242)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18a25446885) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba15429815) (leaf 0xb5d642c6)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xe0dba372)) (leaf 0x1e234464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1c23746c8a1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1181fb)) (.fork (leaf 0x1b22644a819) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd85a9350)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x114a27)) (.fork (leaf 0x15a27446885) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7c078)) (.fork (leaf 0x1c62cc528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe21bc28831) (leaf 0xee5d5254)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 8 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 1 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 11 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 17 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x15e23c1780f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16a25449885) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xcb58f240)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c718a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xb355f2bc)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1422744d88d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xdedb636a)) (leaf 0x1e2384688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1c237c6e8d9)) (.fork (leaf 0xfe1f43d85b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x13225444885)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b22844c897) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd65a5246)) (leaf 0x1b232462849)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15626c4788b) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11d80a)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e899) (leaf 0x14785e))) (.fork (.fork (leaf 0x108a0f) (leaf 0xeb5cf252)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 13 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 10 7 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 16 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1fa3744e85d)) (.fork (leaf 0x108177) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x19231c24847)) (.fork (leaf 0x1d22a444829) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1f23a46c879)) (.fork (leaf 0x13225c49817) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xd1d9c336)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14e25c47887) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xb85692d0)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023fc708c1)) (.fork (leaf 0x1ba2744681d) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xe45c124e)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x20238468861)) (.fork (leaf 0xfa1d43685d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc608bf)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023f47a87d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12589a)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340580a012223044010) (leaf 0x11d633270))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc3d802fe)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1201c02803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1e21c428831) (leaf 0xf0dda3b2)) (leaf 0x1c236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 2 3 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(prev h 18 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11e22c0780b)) (.fork (leaf 0x16a2b452885) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13225449885) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xc958b240)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea394718a5)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe218428811) (leaf 0xb155b2b4)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12681c)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1ce38c33863)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fa3ec758db)) (.fork (leaf 0x13225c4a889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xd55a3246)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15226444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4c018)) (.fork (leaf 0x1c22844f899) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0xe95cb252)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 7 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 16 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xca13422805) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22a453829) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d46c879)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd0599244)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239c648a9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11b886)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x143856))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe25bd24e)) (leaf 0x1aa34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c2364688a1)) (.fork (leaf 0x1fa1f43d875) (leaf 0x104e02262))) (.fork (.fork (leaf 0xda17426845) (leaf 0x202384608a1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1b226444819) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xd95ab354)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc257d23c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1c629c51883) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xe21b428831) (leaf 0xefdd8256)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 11 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 5 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(inc h 18 2 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1e43b837) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1a624c29813)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13a2644a815) (leaf 0x124641274))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xccd92242)) (leaf 0x1822fc50841)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb4561234)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ba2744d895) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdfdb836e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c237c6c861)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x15a29446885)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1b22644b819) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xd75a7248)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15a2744688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xbf57723a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x64048)) (.fork (leaf 0x1c230450899) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1e21c43786d) (leaf 0xecdd2254)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 2 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 11 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 120] (by decide)),(inc h 17 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xf21dc34859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x19a32c2684b)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xd2d9e33a)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1f23c4748a9)) (.fork (leaf 0x15226444885) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xba56d2d8)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023f4788e1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xe5dc4386)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ce39471863)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x108609264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e4788e9)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4e89b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xdbdb024a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1161f5)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11e635468))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc5d84306)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x9211404805)) (.fork (leaf 0x15a29451885) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xf1ddc3b6)) (leaf 0x1f236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 12 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 6 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 18 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10613f) (leaf 0xb21240c809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x120810)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d2394718c5)) (.fork (leaf 0xfe1dc3785f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb0559232)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1b62744d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xdd5b324a)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23643c859)) (.fork (leaf 0x1762b4558a3) (leaf 0x181efc5f6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12c651278))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xd4da2246)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1922a448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023c4708c1)) (.fork (leaf 0x14227c4e899) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x1298a2)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 0 1 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fa3846e89d)) (.fork (leaf 0xfe1dc33837) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x15229c14827)) (.fork (leaf 0x1d22a453889) (leaf 0x173ee05be)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1aa2744a885) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x122814)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3105209411821441004) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6d662ca)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12789e)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1c237468861)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x131832))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1c236450899)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14226444819) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa352)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x19a2b446885) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xe21b434851) (leaf 0x12b826)) (leaf 0x1f23846c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 1 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 11 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1e43b867) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x3205c0a813)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16a2744c895) (leaf 0x13a844))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121812)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1de39c718c7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11a884)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744d81d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xdf5b736c)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1c237c6e861)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x19231444885)) (.fork (leaf 0x1d62ec578ab) (leaf 0x188f0a612)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1b22644b889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x124818)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x15a23445885) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc216424819) (leaf 0xbe57523a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x43)) (.fork (leaf 0x1822844c891) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x12a8a4)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 4 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fe3846f8db)) (.fork (leaf 0xf21dc3a859) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x107145) (leaf 0xe21a428849)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x16e2644b887) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xd259d338)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d2394648a9)) (.fork (leaf 0x15226444887) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb956b2d4)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f47c8e1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1448d8))) (.fork (.fork (leaf 0x10616d) (leaf 0xe55c3250)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x20238450861)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23a46c8c9)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xdb5af24a)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x11de34466))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc4581300)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10a20c02803)) (.fork (leaf 0x15229451885) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xf15db3b4)) (leaf 0x1f23846c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 2 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 15 2 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 12 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 18 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1f636c698cb)) (.fork (leaf 0xfa1d42a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x12223c0880f)) (.fork (leaf 0x1ca2b452885) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a25449885) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xca58d240)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1de3a4738e3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb255d2b8)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xde5b524c)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1151df)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1f23a43c869)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13225c4a819) (leaf 0x12d653278))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xd5da4246)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d638c658ab)) (.fork (leaf 0x1922a444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x5602c)) (.fork (leaf 0x1422744c891) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xea5cd252)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 13 2 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 16 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fa3746689d)) (.fork (leaf 0x105177) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x18a15422805) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x15229444829) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023e474879)) (.fork (leaf 0x13225c49887) (leaf 0x128649490))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd159b244)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb7d68236)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x13a2544681d) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0xe35bf24e)) (leaf 0x1ae34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x2023846c861)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x105603404))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xd9dac356)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc357f2fc)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1c62ac51883) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xe21a428831) (leaf 0xf05d93b0)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 14 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 11 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(prev h 18 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xf21dc33837) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2a453827) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2644a885) (leaf 0x124e42482))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xcdd94242)) (leaf 0x20230450841)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ce38c638a7)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb4d622c2)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe05b9370)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x2023846f861)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1b23244c889)) (.fork (leaf 0x1131ab) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1141fb)) (.fork (leaf 0x1b22844c895) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xda19431825) (leaf 0xd7da834e)) (leaf 0x3a06c0d019231862088)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15a2744888d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf216424819) (leaf 0xc057923a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x73)) (.fork (leaf 0x1c629c528a3) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xe21bc34831) (leaf 0xed5d3254)) (leaf 0x1b235c64899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 1 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(up h 112 [111, 128, 48] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 11 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 17 4 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xf21d434859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xe21b42884d)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ae2644b817) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xc21742c851) (leaf 0x123896)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1f23a4648a9)) (.fork (leaf 0x13222442809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x11c888)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023f4708c1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14585a))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xe6dc6250)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7c8f7)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x13a26c4981b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xdc5b124a)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a625c49883) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc6d8630a)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3a05406805)) (.fork (leaf 0x15a2a452885) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12c828)) (leaf 0x1b23244c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 15 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 6 4 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xda6076836986d62bba076c0ed06d30bc456d40ed86d203b617780ed86ca03b656280ed958e03b655e80ed957e03b655780ed953603b654a80ed93fa2a5a00dc01b01db0dac076c36f01db0104076c37101db0db4076cb8901db030c076cb6901db2e1c076cb7301db2dc4076caef01db2c04076cb1101db2c84076cb3701db2d44076cb3101db2ccc076cb2701db2ca4076cb1f01db2c3c076caff01db2bb4076cae501db2b9c076c0ed06e716644e640c38082030e1b480c385e2030e1b580c386de030e1b680c386e2030e01880c381860dce0e88373966a0dce5628373969e0dce56d837396d60dce577837396960dce580837396620dce5888b20808301041b9c37116450106020837386da2c4a020c36f00830104581436f86d60dbe1b98af286d70dac1b7c2f115b90dae1b4836b86de2b2a1b4c2ef06d30dac55842ef95520bbe1778aaa83a32d640e8401b80360da61b8836986da0da6020836986e60da6178836986de0da65b6836996de0da65ac836980620da65a7836981860da659a836996460da6589836996060da6579836995ba0da656481d1957a07465048abe81872d64061cb2701872874594403196b200c659e803194422cfa00dc01b00630dcc018c04100630dc4018c36d00630bc4018c36b00632d4c018cb5500632cf4018cb3f00630744018cadd00632bcc018cb0300632c4c018cb2300632cd4018cb3700632c9c018cb2100632c44018cb0100632bbc018cadb006300c4061cab101872b14061cabd018500c6554803180622aaa0e8c36f03a30dac0e8cac903a32b2c0e8cabf03a32ac40e8c1d11555006e1b4801b86e2006e1b6801b8082006e1b9801b85e2006e1b7801b86d6006e1b2801b9672006e59d801b964e006e591801b9626006e581801b95e2006e579801b95ca006e56e801b9592006e565801b957a006e559801b80360dd654a8a9a86e70bc41b9c37315bd0bc656982f185e22b521b4c37106d30da45924371962e0dc60018b1886d30db41b4c36916290db6583836d85e62c221b4c04106d30da4582404186ee01061b9804195ea010657b804195ca010656f804195a601060208ad486d30da41b6c37715f10da61b6836986d22b8a1b6c37106db0db4568437186ea0dc61b88aba86eb0de41bac375154d0de673883799cde2a4a1bbc36906ef0dcc570436986da0da61b48ace86db0dc41b6c36d15710dc61ba837186e22a921bace6f06eb39b4548437386d20dce1b78acc86d30db41b4c369156d0db61b8836d86da2a8a1b8ce6d06e339ac547436f86d20dbe1b58ab486d30db41b4c36915410db6735836d9cd22a321b5c36906d70d9454f43699cd20da67338a8a86cb399c1b2ce6515110d861b08e2c86c738ac1b0c9df1c51002e0058d1486bf002c689435d801634421adc00b1a1d0d660058d0c86af342c005c9d71a110026004800b949a002a1aac00906ab292c00540078012001e524800a800b0014003ca45000d0d4e00283539486001a19ec005067b2904003433b80120cee512800a80070014001ca1b000d00060008003942a000a197c001065f284c00142f580020bd6508800285e70004179ca0f00050bc600082f19416000a177c00105df281400142ed93c20bb64ec89f085d7277c175c9d713dd0ba64ec82e993c227b2173c9d705cf277c4f542e5919e002a161c8cd00150aee464800a8573231400542b7913e002a15ac89d00150ace44c800a8563225400542af9126002a156c89100150aae447800a8553222400542a580160a9643f80088547002c151c87d00110a8600582a190f6002214fc811000d0a7640780068537202c0034299900e001a14bc805000d0a56401800685271f4400342918f9a001a147c7c9000d0a163e2800684f71ecc0034279800e09e63d8800484eb001c13ac7af0009094e00382538f5a0012124c00704931eac0024247800e091e3d48004848b001c122c7a70009090e3388002847f17bc005423b8bda002a11bc5e9001508d62f3800a8467179400542318bc6002a117c5e1001508562ef800a83f7141c00341f989f6001a0fbc4f9000d079e27b800683c313d400341df8006077e277800083a7134c00141d18962000a0e7c3a3001107161d0800883730e7c00441ab873a00220d4c39b0011067e1b98008832b0dc4004418586da00220c0c36b001105fe1b4800882d30d7c004416386b200220b0c00902c30d54005415f85ea00120a8c2f3000905361788004827f0bbc002413d85da001209dc2eb000904b6174800482570b94002411385760012088c2b90009043e15a8004821b0acc002410b85620012084c2af0009041e1568004820b0aac002410385520012080c2a3000903c6150800481df0a7c00240e5853a001206bc29b0009031e00280c78532001a060c00501830a5c00340bf800a02fe14a8006817b001405ec293000d028e00280a3851e001a044c2790001020e0b080008103057c000407f8226002203ec10f001101ee086800880f304240044077820e000203ac105000101ce080800080e30204002406f80fe0012036c07d000901ae03d800480d301e4002406780ee0012030c0750009016e039800480ab01c4002405380da0002028c06b0001013e000804f80ce000a022c055000101060298000806b0144000403180620002017c02f0001) (ReplayFast.packedGroup 6 0x25e20c5c289069100661c680198ab200664f28019852200664a280198abe0066176801993a200662b180198cee006600c81368273279409cc99902730c7c09cc289069104de4f28137934604de4e88137920204de1748137826e04e64a08139855604e615781398aae266209bc9e5026f274409bc28f026f0a1409bc6c1026f0acc4cc40198ab200664f280198abe0066176801993a200664808019803204de30d86c08033274400cc9e500330a4400cc9450033156400cc55f00330bb400cc563003319e400cc67700330d5400cc9490033251c00cc9a30033240400cc6a90033006409bc8a9128102d60d480b5838a0fea00cc9e50033274400cc9010033291c00cc52900331f9c00cc7eb0033276c00cc0490033032c00cc0c90033015400cc377003302ec00cc0b50033062c00cc18f0033056400cc44f00330eec00cc4330033006409bc139026f04dc2b6c07d0adb075c2b6c13b0adb05341a6456393ca158e4e885639202158e30d86c68abf27942afc9d10abf240425a42918ab20a464f2829193460a464e8829192020a464ce8291933e0a46148855f93ba157e2af8563896a0bb22afc8d70abf23842afc38d0abb0fec2aeca3f07ed0a464d1829193a20a464808291852226122adc1e10d410a464e88291852a0a4641482918aae0a46159829185da0a4633a8291842a0a4636282918d420a46148855b83c20ba22acc9e50ab3268c2acc9d10ab324042acc9430ab326742acc99f0ab3234c2acc2bb0ab323742acc38d0ab30fec2acc3f70ab328fc2acc9dd0ab326042acc4790ab3273c2acc9850ab30a542acc8290ab320bc2acc9cd0ab3155c2acc6250ab319942acc0650ab3139c2acc0f30ab3027c4e4455793a2155e36385578d82155e33b855785220ba22a6c1670a9915464a1855191a6267a2a6c9e50a9b268c2a6c9d10a9b24042a6c4b50a9b15342a8c52f0aa30bb42a8c61b0aa1154e02a83768aa3273c2a8c5fd0c7915364f2854d928615362a6899e8a672794299c9a30a672744299c9010a6724f4299c5330aa3267c2a8c52f0a9b0aec2a6c9cf0a9b17f43354549906e0ba229fc8d30a7f237429cc28907ed14ce4e88533920214ce4d18533927a14ce4a1852f896a14be45482ec8a532744294c7ef0a531f84294c2e90a5319dc294c5310d89148625a851f8c360bb228dc1e10d41142e04889cc8a0f1504362450585d2141641b8505928a2672281c8a90a0722d4176450183c614060fe83ac89ff192427fc65305d913f64ea84fd82ce082a215c90b0857240c215c9d1085710ac4f244fb8122064227cc38d09f30e3c27bc4c90c6913d618784f5861213d64e684f189d62772277c60d09df17e417644ed807213a604b80c889bf100c4c044db8c02136e2f982ec89b3132426cc63709b318d426cc21509b3180417644d786160d2a26ac5d509ab273426ac06309ab023c079445788ae13564ab89e489a72794269c94309a726a44c044d193a613464a784d18b161b92263c7f7098f1fd4263c7f1098f0324263c04913b5126e24d89e4897f0b2c25fc2bf05cd12e624c89e4896b274425ac613096b19d436344b38e422752258c9e3096324ec258ca7b1271095612a89da895b398c73940018002362a254c0011b11124e0008d8688c700046c240c38186315a22fc0c318a911360618c528877030c62844398186313a216c0c31899006e00d8be486df0dbc5e8442986de2f3a213c36f179910561b78bca88270dbc5e442f585ea2ec2208c2f5175d102617a8bac87ff0bd45d543f185ea2ea2020c041173d0f8e0208b9c86d70dac5c043e186d62dfa1b4c36916910f6e1b48b468137026c59643d581362caa1b8c37116390f4e1b88b1a86db0db458643d186da2c2a076c0ed15f90dd61ba8aea879f0dd457442f185e22b621e3c2f115ad0bbe1778aae878b0bbc556436586ca2a721e1c36515350efe7328a86877b27844ad43bb93be10b21dbc9c9076f008c1dbc9f300490ed61eb83b5890e0d3a1d6c72913a900b601689c8837f06fc4e843a583c606fa1d1c9e30747240449b43a1842227521cfc347073f040c1a5439d8c2a0e7630f82ec8737276c1cdc21d073709fc1254399843a092a1cbc82712f10e260588389806e03521bcc3bf06f30f1c175432f8122065a000cd81000300046c140c39892030e1978c4a80830dac020cb8500830104061437781720dde05d837793a20dde17383778a8e0dde19e82e886d70da41b5c36b06ed01061b5804180822d421b4c09b06d30da4597436b86d20dae1b58b3281372c9c04dcb29012b025404dc9cd013714a404dc09b13910dde5a6837796ca0dde5b3837780622d1a1b4c36906ef0dc458f436986d20dde1b68b0e86d303b41b4c36915fd03b61ba80ed81da2bb21bacae506eb2b9c032c06506eb27341bac4ed139d0196032837593920dd627489ce80370dbc00dc01b17a50dbe5e2836f86762f1a00dc01b06df2ed45e1401b85ea006e00d8bb285eb2e9417ac2f5174d006e00d836f86d60dbe020836f97420dbe5d1836f97160dbe5c6836f86de0dd6598837596a20dd6061837597060dce5b8837394462dca061c0c316d10dbe5c6836f97160dbe593836f943e2ca2020c36b0083010459b436b86d60dbe1b88b2086d70dac1b7c36d16210dae1b4836b86de2c0200dc0ed0035)) (q (ReplayFast.packedGroup 6 0x17c44e846ab81320b9a232c94908cb11944f246a993c61aa645d86a9885624f234ec69d0d5327ec01646a588461a9620d869f927a278a211c42b0847108c4f1469d93921a7602d869d80da009207ec0fd13991a66080869982761a6602d82e68d2f17544e6469593c61a563fe86288d2724d44f1468f81961a3e4fc80ce837b06f44e8468d888e278a345c5fd139d1a1e4e7867b8bfa198a33ac1db13a519c64ee8671845209b232bc0650bdd194e25d86348c932794324c9af0c932404324c6fb133d19164ee864584fe190610e826c8c77279431dc1ed0c77106c25c46398fca18e63eb82e88c672734319c5bb0c6729642dc462993c618a645c89348c4f03cc4e6424b8496276a312c9cd0c4b16ec312ca630b79188646b862191a60bb20ddc1bb13a1147e309851e8c3f273c30fc4eb0cc518564ea8615938e1c82306c1e9042117de14083f48be319cc4e945ef8cc6273a2f6c1170bdb04841e0452193a2148629086c68bd7278c2f5c9b7126917a63fe85e985c6276a2f3c9ad0bcf27042f3c9e50bcf0f041fe40279392009e5008027804e27222f2c82f12f117362e68dae8b8f171c6fe45e38b9a36c22f0c5cd1b65177e2e38dfe8bbb27342eec8170baf160c2dc45cd9b5617361a98dac8b8f37e42e3c3551bf517164e785c5875e171617585c58cca17161aa830d8c9e0c322e1c31d0b870be41a645c183da17064e885c183da17060f485c183ea17064e985c18ce61b12297c52f1b8516b62978dc48b4314bc6e343299ba60ca61948dd4879b385c1e6c3cd1c3116764f1859d937224d21b3c00706cd0f061e0859d87720baa2cdc6f30e51166637289d28b2b14442cac52b05d107060e089d08b1f0cf42c7c401054d162e33189ce8b0f100c0c844d393ca134e24a84d389a6161e1e082ea8aff16142bfc0eb13a515c645f8571918615c62b889da8af327542bcc5d10e4115de1fe857794520fe22bac283069515ce4ea85738baa15ce4e287208ae30a04128c25113b515be33189ce849f22fc127c8c3049f093c4ed456d85a215b616282e68ad71bb4394456385ae276a258c4b10ac724d42b1c2ad0ac722b4176455f859a157e16082e68ab727542adc9af0ab31bec394455793ca155e0818557820e12622a9c9e30aa726e449a454d8cce273a099c61d026704cc4e8453f8ba21c8229cc8150a73207c174453382da066a297cdbf0a5f00146e045298bb61c8228dc1ed042d141610589d489a71254269c1ab0931130e49d89e2896b0ecc1364433904625e21cac81b072b20ac1744377933a2792186c64705d90a6e3fa8290852b24e414aca7f12690a463fd829190020a464ed813985120d1a02ec05d0273015c4f3413780aa04de0f2813782020d1a00cc1e90033078c00cc1eb0033006409bc139026f22d409b419f833e0baa09bc9e5026f274409bc901026f268c09bc93d026f250409bca47026f0a6c09bc607026f04dc148c28505230a54148c52905230a44186c03d0c690a46303829181920a461488634856713943ba429b84160a6e4f2829b93460a6e4e8829b92020a6e4a0829b85360ace438872c8537181c14d42ab8fd60aae3ee82e88537279414dc9d10537240414dc9a3053724f414dc941053704dc14d429593ca0a564a28295933a0a5614a898485370a6c155ca4705572794155c9a305570acc155c34d05570a2415542b3800e0ace51e82b393ba0ace44682b38e620ace14489da8537291c14dc9e50537268c14dc34905370d1c14dc29b0557276c155c7eb05571f74155c2e905572514155c84713390a6e003829b872a0a6e446829b8ea60a6e003829b911a0a6e14d82ab93ba0aae3a182ab8e8a0aae4e482ab807e092a14dc30d05370c244bc413982ce04e64f2813993a204e64808139934604e645a8139927a04e64a08139948e04e6303813982720a6e142829b8c0e0a6e31a829b807a0a6e2b5829b8522032201ec03d0537130c4e44291812e0a460438291813a0a464e4829189820a464ed829185120a46261829183ca032a142c7d9052107961a481e5868e079608781e582560b9a09cc9d1027319dc09cc51b0d8904de4e881378cee04de2ad86c4803307ac00cc1e3003307a400cc9e50033268c00cc9d10033240400cc1e5003314cc00cc54d0033006409bc1370273293c09cc8bf027314bc09cc9db0273250c09cc53f133d04de4f2813793a204de4808137896a04de4d18137928204de09b813985da04e64f28139934604e64e88139920204e64a18139933e04e6469813991ba04e64ce8139850a04e6523813990b604e614d813993b604e63f581398ff604e6105813989a604e64c28139862204e614a8139868e04e61748139850604e633b813993ba04e63628139905e04e62a08139939a04e604880ce826f279409bc9a3026f274409bc901026f250409bc61b026f1b1c09bc677026f04e409bc8d7026f238409bc29b026f276c09bc2ab026f1fac09b42ab93ca0aae4a282ab933a0aae14a898485370e2c29c429193ca0a464d182918fce141209cc9d10273279409cc9010273186c09cc6c7027319dc09cc6c10273268c09cc9410273291c09cc9990273267c09cc29b0273155c09cc52902731f9c09cc7eb0273276c09cc139052318dc148c04d05230324148c55301950a3e144828f87ea0a3e1a3828f88f2) (ReplayFast.packedGroup 6 0x278c19fc289067f276c19fc283067f277419fc28d067f1d7419fc2bb067f0b9419fc2c3067f0cfc3b6c7cb0edb1d9c3b6c76d0fa327343e8c3130fa30d343e8c7910fa305343e8c7d10fa727243e9c09f0fa703cc3e9c9cf0fa701943e9c64f0fa71dec3e9c9d30fa71cd43e9c7d30faf1cbc3ebc7ab0faf27443ebc7130faf0b9c3ebc3230ec91f4e04f87d382da065a3e8c9db0fa30b943e8c7c1139d1db63e8876785061d9e4ee8767851a1d9e172876785861d9e3af87678ece1db64be876d80ca1db64e4876d939e1db6275876d89ea1db63b689cc8fa30a0c3e8c82f13b91f2e14187cb93ba1f2e3e587d1905e1f3e4e687cf86261f3e3e687cf93a61f3e32789ce8f9b031c3e6c0c10f9b02f43c447cb85061f2e4ee87cb851a1f2e17287cb85861f2e3af87cb8ece1f2e4be87cb80ca1f2e4e487cb811a1f2e4e787cb89d61f2e27a87cb81e627320dbc9d1036f043c0dbc10d036d1f164e787c58bfa198a19fc2c3067f0a0c19fc9dd067f261419fc82f067f20c419fc7c5067f189c19fc065067f0cfc4e747c585ca1f1614687c585061f1614487c593b61f164e687c5939e1f163e087c5813e272204cc0990f891f262fe84f88d8b1b144e847c78cf6273a3e2c2c313011f064ee87c18e661f06273877a8f630b9c3d8c10d089d0cfe2fe8662841f083c4ea409985ca0266146809985060266144809993b602663d88099939a026618780998f22026619f80998eba02661a6809993ba026615d8099858602664e780998c9e02663df809993a602663bd809981ba026639980998e6a02664e4809981321f0638087c18e261f0619187c1821e1f0608687c193ca1f063b087c18eb61f0653787c193a21f060fe87c182da06f23dfc9cd0f7f01943dfc4e70f7f189c3dfc08f1391026618280998132163a3d8c2e50f611eee4ee87bb89ca1eee399877a8f630a0c3d8c28d0f6327743d8c9cf0f6313ac3d8c82f0ebd19e64ea867982ce1ec20bec67902fb05f44e8433f85960cfe19f87bb857e1eee14487bb93b61eee14187bb851a1eee17287bb8f761efe4e687bf939e1efe32787bf93a61efe38087908f7b38dc3dec41d1c711eee14187bb93ba1eee3dd87bd89d6273a3ddc2830f7727743ddc28d0f770b943ddc82f0ebd1e464e6879193ba1e4607b879181f21e46032879193fe1e423dcce5b1cb91ede71b87b7885638e23dac82f12f907760ee89d28f6701bc17347a181221e823d8c20b13a90b663a382d985b21a4a3d6c31f0f5b1ebc3d6c0a50f591ebe0c887af83361ebe20787af82e20b9a3d6c08b0f5b1dcc3d6c2e70f5b0c7c3ad41938116064e07c819380de064a3cec79d13c905fe1fc817f82fe0fd23d5c0a7054d18665f386198c3a2fa21c9c61913d10e3e1c7839387261eae4f187ab9182276a3d4c9ff01ed1de64ee87798ef21ea653a87768f4f0bec3d3c30705cd1e9619187868f470b5c3d0c0490191129625289c88f3f07a43cfc1e30f3f07ac3cfc9e50f3f27443cec9010f25095616a89e2849b093412ac9fb04a91e6617883748f27267c4f2474785aa0d1a120cd1704831d1c68c42399a5208e669582398472090612089e68f231dec3c8c73313911e3e4e6878f93a61e3e380878f8f121e3e22e81d68f1b05b40cd4789939a1e2638087888f1727343c5c2c90f171dac3c4c2e70f13022c07c4787857a0d223c2c34b0f0b0d1c3c2c2c90e251d9e3b3875e8f0704240de478185121e063b583468eff274c3bfc7010eff0b9c3bfc17703ad1dce0458773814a1c4a3b8c9cd0ee3189c3b8c0f70ee3029438045318a621dc629d82e88ebb0b0c3aec8770ebb21a43aec75d12f91dbe031876d813e189a3b5c2bd0ed70b243804761934227923aec9cf0ebb0b943aec8690ebb21d43aec7610ebb1d7c3aec3090ebb1d743b5c4d50ed727243b5c5ff0cc51d7615d875d90ee1d76161875d90c21d764e7875d8c9e1d764e9875d93aa1d763ae82108ec31d844e7476793ba1d9e52e877c8ec301943b0c4f50ec31d843b3c9cd0ecf189c048476593ca1d9648089a08ec317543b0c9d50ec321843b0c8770ec30aec3b0c2c30ec3273c3b0c64f0ec3274c3b0c75d0ec308444ea475f8ef227723aec1e90ebb07ac3adc99b13c91d4e3138745813e272237bc9cd0def022c37bc0df01f11bd637a86f68e8717fc3a1c4c10c6909de4ee827784e209de50082768e831bcc3a0c6fb0e83274c392c16d13a11c7e1d9871f89e2198a389c31d0e270c84173470b8d8e2742378c2170e511aae37886ab8abe1aae355870b816e032a384c087032d1c1e2648707917e18d227cc38b09f313e44ed4703861e03e2380c0dd0e03038c17346ff93c61bfe3fa86ff885624ea37ec7970dfb228c472412f825e1bf609482ea8d571a3c355c0c90d57285c35544478836111a37cc16d03311bd60fe86f58dea274a101c5d104070c3c31341f583ea080e10186f993aa1bde37e89d08de302ac378c08501a51bbe4ea86ef83da0832375c7df0dd71fb417446e58416275236dc9bd12f11b2e17b86cb863a0d3a35ec0e90d7b15fc17344a79392129e25784a794ae129a211c4230d7b244c4e846b9939a1ae603180f48d6f09b44ee46b385b6278a09ac13505d516f62de89cc8d5f0b4c17346ad93c61ab605b86ad81561ab617386ad88021ab616984488be3))) (q (q (ReplayFast.packedGroup 6 0x2752225c44b13c50a5614a89e28cdb24e44f1420b84162752108c21113a916e633689ce8b6b16e44e644f38b6a2732257c4af139112ae25589c881ef03dc4e640f981f22732138c27113b90a9e19e82a681eb03d44e6402b80562722011c02313910bce17984f28eaf1d5c4ed47558eaa276a479c9cd11e7209c479c5d50b751a160b986858d0a2742478c30908f523be4ea88ef8baa1c9a476c28307e923ae456869e91d302b4474c087019d1dd63ba89dc88af025c143c03b019109be232826f88ae274a136c9b712f1095e4ee825784de095e1368257850e095a473c8b711cf22ac17648e18156238605b82e68f870cf43e148df93b6237e16f839985020e6601d839891b3078c46cc1ed11b3274c46cc94713c904f6095813d827a09da46bc9e311af279446bc41b11af126c46bc3df089523564f188d588361122211c51f0c79107620e842291a326dc1cb48cf86122336141834685df0bbc56148cb98b2316a464cc5918b9231e62c8c5e918b32ac65748c3995632c2460ccab195922be6698cd69147334c66c489f99a633520f5c1eb19cd22760f58ce8913707ac67247cf8f9e36923e5c7cb1b991f163e28df48f7b1ef470247bb8f76383244cce311c651e463c88e3a8f6b1ed4726489798b2318244acc5918c5224e6558cb2912332ac65a488f995632da445ccd319b522266698cdc910f334c66f488583d633aa441c1eb19d922063e78da690ff1f3c6d4487d8f96373a43dc7cb1ba121e63e28df690d71ef470348698f76383a432cc5918c9218e0f58cee90c31ed4727404180822f8a42fce311c6921763c88e3c8037006c5fe464b8caa192e32582ec90b7045442dc11d05d5216614183508857044c215c107019d107620e842b8856278a42bc9e310af1fd449d485593a6215605b8855835e076e38081da90a7100c49a484f939a213e180884f81c603e2426c5871269212e0528196908b18144e444498892278a420c4c11083133c420c9c9106f023c06448358c6e20d610a8634903f11144f14471917618d2171c2e308e32734238c9cf08e311ac238c471103f024440fc627103f1f4c40fc0650e1920264e788098e1a20263338809845e20223a9c9cd0ea701943a9c4e70ea5204e04a881290372074298481592022792409c69b1027049c0c84811813a0b9a1d2c3a513a10b8e14482e2900b22ec402c8c307e90b8e40282e385c620462388811868e2046413881194a220464db8984901f18d4407c63f101f22a411ac23505d9203628f863e9017160c2cc480985760bb2403c9e5100f11544e9480588d620164f1880585c220161c58444900707e42cc47ff939e1ffe2ff87ff89c61c323fec09101911fe62c387f980f6065a3f6c0650e191fa604582e68fcb08744ee457d8afa1f962c182e88fbf19cc35047db80ca1f6e27187db89d61f6e32289c88faf07bc3ebc70f13a11f4e30187d38bfa064212fc9dd04bf0bfc12fc27704af095c12fc25f13cd03ee09680fb82be03ea3e8c12b0fa3053407d449988a61262014c9c90053008c014c9f500511c3633189ce8def273c37bc6470cd50f8e28c8530878727341e1c6f7078703e41bac0e705cd0dbe0b6836f82f20dbe4e8836f92020d9628f86c685eb064417ac19905eb021c17ac74105e31c4c4f241d183a22d8200dc01b00830dbc020c04105e32ed45e041d183a20bc601882f187b62d8a0e8c1d105e30bbc178cac305e30bc417ac37505eb03b417ac36d05eb0dc417ac09b05eb00c45a142ef85de0bd61b282f5877e0bd654282f595060bd61e182f5952a0bd64fb8a9680830bd4020c04107c70f841f1cb7307c72dc41f1c3e30e1b2e2c386ca23171907ae38681eb93a607ae3e981eb93aa07ae67181eb83d63382386c7d10e1b2794386cce30e1b1c3467047d399c61f4e37a8ce08fa3338c3e8c1f519c11f3e6d087cf867a368a3e5c7cb0f9f27343e7cdcb0f9f0c4c6e447cb9b961f2e4198dc88f8b37c43e2c0071be51ef670187bd871e38023ddce090f77002470547b59c921ed672587b58f6a1ede4a889d28f6b392c3dac4651c911e4671b87919c721e463c88423884627923c8c7b70f231ef44f1476582da065a1bfc8bf0e850c46175831187820c461bf83f681e70f0424d40ef939a03be07b80ef81e603be50c80ef868e03be1a580ef873e03be0778311829a0b9a04cc09906230c443b2c9e30ecb0a243b2c9db0ecb1ff43b2c8bf12691d76215875d920212e219fcd17067f1cd468c4311939e0c461728311851a0c46141831185120c464ed83118eca0c463dd831193920c4619f831185860c464ee83118f6a0c4604c83118eba0c46327831189d60c464e983118ebe0c46188879190361e461a687918f221f1620787c593c61f1645f87c5926a1f1634f87c585561f1600187c5812e1f1638987c593ca1f1648087c593a21f160b687c583361f1609386628f231d943c8c2830f2327743c8c4eb0f891db62fe86348ecf24242614765939a1d9619f876581321d964f1876585121d964ed876585061d9614687658eba1d9615d876585ca1d9616187658ece1d964c087658f9e1d9618987658f221d962078765869a1d960a687658e261d96173876586461d960878765821a1d963ad87658eca1db64e7876d93a21db6327876d93a61db60b6876d83fa06f219fc099067f) (ReplayFast.packedGroup 6 0x201a158c2b111ed116e228845b88b61fde4f287f78de6274a3bdc3f90ef712041a54747850603ba14bc2890e8d06560ca82ea84f71dd413dc77b04f709ec14bc29705d11f3e01f89c88f971e5c3aa47c5884211223ddc7130f7712fc1a642e185c21eee3fb89e28f6f35146af47999a8a356a1f8cd1d1a590d6e68e8d3286af0fc41ad41eb83d60d5a3c8c3f106ad1c5e63e885c87ab31f41ea43c5878a31b2381cc0318390dc65ed8bec86db2f6c5f942ef85de0dc21acc36d06e103b63e780ed81da0d661ac81eb83d60f1e3e583c78f8a0f1e3dd83c7878e1c0e3db87038f3210563c884158e2e1056177841487ff174438142918fea0a42177c36907fd026e177809a91170bbc46441d185de0742428c2ef12191f3e177888a81db0bbc076435985de0d620f5c2ef03d51f2e17787ce8f8b0bbc3e547bb85de1f121e3c2ef078d1ede17787ba8f330bbc3db479185de1e6238bc2ef0f211056177841487ff0bbc1ff45cd85de17322efc2ef0bbd0da617783688cbf0bbc46543db85de0f6a2c8c71712c510c64288590885f238c32f436b886210ba0e8c1d106d524360e88b7a9197074448643db87b6232a464c3db119117362e68b768bbf177c5bb409b81362dda486c5cd16f9232e2ef8b7c9193026c5be436981360da2430c8611cad231e4308e5486c3387c1b048a39c3a0d8244dce1d113516b62d68e149133226470a452f8a5e228a44bc897114523162978ddc800335ac00048959ad62252461cd691129230669f8d52915f34f46a948899a7e3552005c00b1a4d21e64448d26887721e421d488190f22202435c86b1101227663b8c8c8bc731dc64740c3985e030a00dc01b1829104600d8c1287c30f84208436b86d6178a2e6c5cd16b9026e04d8b5c8bbf026c2ef43bf952e0efa2e3ca970b8d16862d08e1288bf117c44e48a388be377a44fc45f1bb111362268dd6913b11346ed409b81362d0a0e8c09b03a1173604d85cc90c3391443047b59c861ed21b0ce2706c1226e712836086c7388c1b145ad9bd616b244ccde90b5914be6cc852e912f365c29740019afe000244acd7d000112a66bd84a8912735e425444939aee124a448cd750925118e6b98462911f35c4231488b911634ba076c0ed1a3d222e0768d1a8017341c00548899a0a002a1afcd0306bd221e680835e86bb33fc1ae488599fa0d721adccfb06b5220e67c835a86b3220c1ac435799ea0d62076c0ed06ad220e0768cf68877334421d4881999e10ea21ccccd087121fe6658438885b3324216487d998e10b2209ccc5082521ee661841283d721ec0f543f1997e07aa076c0ed07e121ee0768cc090f332a4447486b994e223a434cca511212196651889090c73284449485f993e224a42ecc9d1185215664d88c28f9f1f3c46243d5992e2312076c0ed07a91f3e64c80ed81da31ea3e5cc7f01db03b463547c581da31ba061cc4701850f4e62283d28f7b310c1e943d1987e0f421e7cc3b079d0f1e3de83c6878b30dc1e340ed81da0f123decc3901db03b460d47bb983e03b60768c008f6f3014076c0ed17d51e665f780ed81da2f623c8c0ed17b910a65df8428884f2ef421344158f2210521b8cbb9082903b607683708f2303b45dd4411973610422f1cb99082110265cb84088bc32e5420443ff8bc20ffa1b6cb9107fd03b61b680ec8bc32e4c1b6c36d16e90da61b68b7883a30da40e843db87b607421b6c36d16b5177e5af836d86da2d022e6c36d16890bbe1778798895b398425643bf95060efa2e3ca85077d0d861b0885c86c70d8c3c8436186c2217a1b1c363113116b62d688688b4316843dd45ad8b5a21aa2d0c5a10f7916b62d685de8b4316842e345ad9bde21e22d0cded0f8914be297887a88bf117c43e444d889a1f2a297c5cd0b41117e22f85ac889b113429745cd8b9a36f222fc45f1b7511362268db88b9b1edc2f0445f88be178a226c44d0b991ede6cf887e88bf3674440444d9b361f3a1abccf306ad10ee443886288732224441442d91162212209c8a3113907ae45781ea87e3226c1f8ccbd113d0f5664a88c08187030c43243d388be22521e8c44d112d0f3e21d88c6878f10e446443c591960f1661a842c86e32edc20940ed971e0fc204dc0ed01350db61b683d481db03b41b8436d878a0f4a076c0ed06d90f161e883c595f60f161e783c595820f1a1dfc3c5077f0efc54c47ad88ca1eda191c3230f591bc637882128f170af43c545c5875217120d3c1a710a91c0e38189cc896312c44f148f1876623c23dfc4eb0f7d1eae19e87aa8ea713ac3a9490b8bfa273a420c4c9108115ae2b589d48a5314a44ea47d18fa2273207dc0fb13991ca639489d4920718344ea4027804e00b21d3c009074d07660ec89d2892b12544f246e98dd2274a393c72713a919ae33589ce8cd319a44e746658cca273a333c667139d1cae39589d48e471c8c4ea46e18dc2274a371c6e313a509ce13989dc888b11144f148fb9332279247cc99713c916ee2dd89cc804b00944e446c18d82274247bc93713c523d649f89e28dcf1b9c4e946bf8d7e2742364c6c913a11b1e36389d08d871b0c4e845b78b6e27321ddc41d07751dde3bb89dc8fab0d4c3ea47598eb2276a24bc49713c9075e0eb89d2893b12744f2477b8ef627723bec77d13b92236003888c841b08344ea42138426)) (q (ReplayFast.packedGroup 6 0x273c0c9c603014b1e5c4e74099813202963d480a58bb602962e880a5939a029618780a593c602964e180a5925a02964e780a58562029608f80a5814a064e2068193881e064e314819393b6064e4728193832606de4f281b7836e08c6469823184620c8e4e48323813e0c8e313832380ca0c8e3338323845e0c8e14d84b0836f27940dbc9cd036f0c3c0dbc26f036f19240dbc9d1036f06dc191c3230eb506de4e881b7827e06de22d81b78de606de3a081b7825e06de4e981b78f1206de28081b6832727340c9c30f03271c4c0c9c773032703e40c9c06f033502963d480a5925a029615880a5823e029604c80a5939e02964f180a5938602962ed80a58ba202964e680a5861e029613780a5832602960c880a5813e029605283ff93920ffe2fd83ff8c1e0ffe1ff862193ca188631086f98c921be64e886f98df21dae4e9876b83321dae379876b8d0a1dae3c9876b8dce1dae47e890c87ff278c1ffc71307ff23941ffc7cb12650ac604c82b1939e0ac649682b193c60ac64e182b18f520ac62ed82b18ba20ac64e682b1861e0ac645d82b18bfe0ac630082b18be60ac630182b193920ac61ff82b1813e0ac631382b180ca0ac603182b193ba0ac63b582b193a60ac645c82b189b60ac6158893593b624d649a893790a624de34f89378aca24de15a8636926b064c0d549338aea2772118c5fb0463183c31042158462085610a86c6925b273c3cbc5db0f2f17443cbc9cd0f2f0c3c3cbc797125b2774496c70d125b0194496c28301dd1e5e3a985ee846f08dc360477b92021b1204cc5d10133273404cc0990ef7278c3bdc7a90ef7100c3bdc7970ef7273c3bdc5ff0ef7180c3bdc9c90ef7027c0c841938326273204cc5d10133273404cc0990ef7100c3bdc7970ef7273c3bdc5ff0ef727243bdc09f126911be146846f850611be49689dc813311bc04c417f8a6205fe48486c48133174404cc9330133273404cc30f01330a6c04cc17f013302643bdc77b126f26e442948b9939e22e632786668ef717443bdc5db0ef724cc3bdc77b117322fc4ed40998bb602662e88099939a026618780998f520266141809993ba02664e780998ea6026614680998ef602664ed80998f2e026608f8099853602664dc8099832202663338099813e02661178099813222e64e488b9874624b20bfc93302ff176c0bfc7a902ff17440bfc9cd02ff0c3c0bfc34702ff0d2c0bfc39f02ff15dc0bfc13f02ff12040bfc9e502ff26bc0bfc17f1173059c45cc3ad117322e449bc741126f274c49bc789126f0394425477b939a1dee187877b91ca1dee09f877a92671744499c9cd12670c3c499c29b12671e5c499c933126f276c49bc4c9126f22fc49bc93712730a3449cc28312731d5449cc9dd12731ccc49cc9c91273027c49cc935127326e442949378bb624de2e88937939a24de1878937853624de499893793b624de45f8937899224de31b89378f2e24de1378937869624de1cf8937827e24de4e7893786fe24de4e48937813e24de49a8937881e24de42989378cda24de3c48937878624de38c8937856a24de4e989378dc624de32784da926b1f4c4e749338f2e24ce2ed89338f5224ce2e88933939a24ce1878933835624ce045893381f224ce0378933939e24ce301819a925b276c496c4bd125b1ccc3aa491b868e246e1a5891b827e12fa3cbc5d10f2f27343cbc92d0f2f27243cbc30f0f2f027c3cbc6270f2f019438643a3914e0e8a3c5c16f03351dee472877b85121dee1a3877b8aee1dee3c5891a874722cc17641ab91ca06ae14481ab827e06ae1a381ab873e1e5a0bfc29b02ff15dc0bfc3f502ff05fc0d5c77b035706ac1d1c38f07470e1c1d1c85b07470bac1d1c9e50747214c1d1c3a312672744499c16f033124b62e8892d939a24b6187892d926624b6144892d93b624b6141892d93ba24b649689358c4e24d6032858a9267176c499c5d112672734499c30f126703bc499c0650e191e2e1c8878b8f1624ce1fa893393a624ce0b388b8926308fc176492d8e6624b625e892d812a24b604f892d894a24b627389ce9257201c1d647b1814a1ec2494c7311119245648a89e2924f1d4c4ee492586f624961c182ea8f53176c3d4c5d10f5327343d4c30f0f531ea4492c925124f2724493c09f124f189c493c0650e19211e6e98847908e3752492c9cf124b2734492c30f124b198c492c9dd124b0a0c492c0ef124b0194386466389ce198a156c693055b0ab4261491b89022792424c2ed10931884424462993c618a63fd862892330a244ed484991fa1e4a423c849108d1ea62fe89ce8f2f0b2417342b18562278a3b5c30f0ed711543b5c9e50ed718843b5c7970ed71dac3d449178c52276a110c221054d23961a688e5946a0d2a3d4c289068d0896112836687ff17441ffc9cd07ff0c3c1ffc7a907fd22e637986fd935e0eb2158c8b905631fec158c2b10df91e5e4ed879791721e5e3cb88e48f97276c3e5c7fb0f97276c3e5c7330f9722e43e5c4bd0f95245647e8915914e23da489c8a7121f241c336490d8c9e0bb2423c84705d1238e09f82e690bb34ec42ecd3710bb230c42e48cb8e260d32464c28911930e441fa48c591fa250242ecd4f10bb352c42ecd6510bb358442ec89310bb224442ecd9510bb364c42ec8c510bb227c42ecde51131201e37688078df6) (q (ReplayFast.packedGroup 6 0x27be2ff89c893db0c6c4ee47cb83ea1f2a340c51f0d031a04363421f843e276a4f5c30113d70c6447049e189c62786305870c93b305d44ef48d793ca235e20d88d78936235e46b89d9880a27664ec89e18782277e08c819a92e725cc31e49d993ca276620d89d982de03ca4ebc49b13af0f7c34649cb89e6272e0f385b4938b19cc29043818702270620b868c83c31074346405183c2014616d8050936302a4173405180a226c64e689b192f226c641789b193ba26c6141898c93430e3c4d0c8bf103d267e6c7899f851a363209bc1370195237e4ed88df8716237a3cbc3030f2d0cc64178331866227724cecd2b133b28cc694499b9a2e266e1168d189333021c4ccc19b133301ac06749978afa16da30bc03d0c2f130430bc6170191264e4ea899183da084237cc1e3042116165b985858b0a2dc2131c87b04c73084131c85504c71be4640425984c6096612c89e6931f09741d3433184fe2632196cdd3065b3754196c331065b0cb4173496b832225ae222896b80ea25aa4c6c831131b209c1a34989967a262605c8b3e894f3564253ca3b1aad08fe253823f847e19923cac9dd0f2b139c3ca48b19a2e22c639e8d1884cf1cec446425b9ab2096e6ab825b84ce096e12d89e6914b2294458c8b105d90e765f4839d873a2f9a11ecd2b047b08f46944051812201460288989939e26262fe89898e1a26264bc898980ca26264188974930f115c4ed44238846261e28f897394c218fa028c051042125ae1c7863491971c044b74603939e180e49986038e1a180e30f860381fa180e4b5875280eb180c4e74051841601460f0805192f2014616d80519062014604080518122014606780518192014603a805180a2232e01788cb92e6232e4ee88cb9302232e465898793ca261e4a3898793a6261e4e7898792ee261e30189878bfe261e0cd89879392261e0e3898780c603fa465c83111970244465c9cf119725dc465c603119717fc465c9351197066c465c9c91197101c465c06b1197018c465c62711970e5c4654977926625de38689758b66189a4b9c83112e720bc4b9c82312e703e44b9c62712e70d344b9c34712e700d44b9c08913cd25c63138971944603fa4b7c0fd12df283407c47ed8fda189a4b6c54105d125ae09d87b292d313044b4c03d12d3276c4b4c2df01910bfe17f8969862e0b9a3b4c94d0ed3250c3b441ef91b207be0f78172808f181c023c5f505d900de0238036908b00f4422c03b108b211431a42659ab209961328d5692cb24d44e7496391c2033a4aec0950b6d256e59e895b8a822cfa419c0f10e011e264e687898f1218ca0f0c1e1106720c44bc479785ee0b9a3cac9dd0f2b1e543cb4831906620c6418895b939a256618589dc92af05c43844951928e25464a1895186de274a283c50713a1252e480869e826b0e7409ac009026925262f489498fce2526067894985d2252600288e0927f24cc49fc063127f182c4e4493d823e24f608d893d91a61c32450c8a11277241c34f45f7872217da39cc7390f8524e64a38980926f15b43d049358bfe24d630b87d292670194386492d91b22602486c0bb05cd236e4e688db812a236e04b88db89e6234e27189c8907f17a441fc2d7107f20ec47b41e1939e078610881e183c220fe4f1883f907e234e45f88d393b6234e1cb88d383f2234e16b8346907f278c41fc693107f17a441fc397107f25e441fc347107f20bc3ebc28313b907864ea81e193c607864e681e18122078631381e180ca07860f087d783da1f5e0fa87d783d21f5e4e887d793a61f5e45c87d793021f5e33387d78e1a1f5e36c87d78c021f5e26d82858a3e0a1648386c683c301940f0c09103c3278c0f0c9e503c31f5c0f0c83f03c327440f0c90103c31a7c0f0c4c303c322fc0f0c5e903c3276c0f0c0cf03c303240f0c45703c304e40f0c03d03c327240f0c28503c317fc0f0c1e111a71504469c4af11a707ec362483f91b2260241dc8bf13b51f2e3eb89e484c33564130c2611aad149e39e87548a1f143c293c52705d11ea608681bc89d31d6c274c63709d32724274c03d09d112c625882e88f2f1ccc3ba479385ae1e82258c4b10f2723fc1bb47898fb21e263f3857c82e705cc3c4c16d0b311dae29289c88d132734344c2e90d1315f4344c50f0b79141e34485068ed327943b4c1e913a51d8e0678763940e034a3b0c0b70ec30b140674037806e279a3adc63d0eb7295431b46f9879e31c232dc9e50cb720fc32dc8db0ec1196668b8659843e3462324c1f5042107e645f891883c307e40f04617812e27221c9c617072507860f086c48c832734320c70101f1188637986218e8218864e9862183fa06fa10dc21b06cd15260b38216854f196c153c65905d9086610c82a6849b09344ed44ff939a13fe27184ff8a2a13ca082c251020b041412544dd83ea2792205c9db08170a0412543799c320de61bc8e16832735640c9cd570327064c205c76313d104c65f4813182622f9a110c40b044112c641d8548826b04cc09a446f851211ba1ffc8bf07ff246440243238cd60c8e37b890c8563278c158c8b50d2508c64f18231915208c647b8231856a18f20dbc4dd036f13fc33441939ab2064e3b48d56814b19044ee4099832602660528099939e02663d48099813206de2e881b7939a06de2ff81b7939206de04f85868327) (ReplayFast.packedGroup 6 0x230c297cd650a5f224c297cd950a5f3584297c8910a5f364c297c52f159f3574567c88f159f3644567c0ed159f16b4566cde7159b0ca42264acb880e2b2e1658acb860608a611487aa95932dcc564cb7115931614564c6bd13a52b1e1758ac786f62b1e20b844a942f21ec50bc413142f32ec50bc3d5142f2b0450b457f96e615fe2bf8b7085ef0bdc563c31d10b12b166f18ac38b42386a00ac9c9002b0efc00ac0150b8d29be59e8a6f815a2cfa213c42714dd27061bd89c0940328041fe463b825a18ee095863a953700f4064436795362732115c22b06cd07163aa81c5838a08b611689c894730e2c51c4ac198322b063288c169133365444cc52f1133227c44c47518ea234aa55fc4bb157f132455ec8df13912a2e28c82e8942b2a2c50aca15157b157c54f4abb856a136a55cc13701912ade1a48ab7891e08323a8c7511a512a2e17b8a8b863a0d2a50ac2e7142b157c50ac303068d04f64ee813d827a2a2a4cdc11b1429265e4e689978a1e265a128c99b04a309444e44ab5811a0b9a44ccde5113120de01c883695673064559cc1702bb19440aec15d13a52ac61c68444955f3884557c3cd11352ab645b888c8e9b34ac3a6c74d1a5108d631a82358cd608d645b8235915608d616182349557059c31a4aa983c6085a553c0650e192a964e68aa586262a964e68aa5868e2a961a58aa581de2a961658aa58ee62a963898aa580ca2a9607c8aa580de2a960cd8aa580ea1c32551c06f01f12a4654880fc95430afc54fc32106912a764f18a9d857e2a7620c868c95370c2c0774a998e260d2254bc4f50ea52a56325877e95270c2c3134a91860e1c02547c40312f12a3604a8a8d80ea2a3634d819095170bdc1a54a8993c62a2645f8a898ff61a4a543c095150f145c0cb4a858dda2a163798a8593a22a1620d89e4950713ac4e74a7d8b0e29f6417897894e31a6c0cd407993a201e60b78079833601e603c81be91170fdc445c3f511170ec41e048218e5a1a263e58216833f0e542da407d80fa067a2eec5dd0d132734344c50f0d131a24410c82109e521761d988ec88830e3c220c4410d25196604b80d4899f07d4267c1ed0e4d117e18e834c882b384420ac65910b903b632c845e809b133c026c04d01d90f1e26783c7809a0f1a061c4cf0187013420a401b8036030a04dc04d0135177e026888a8b9b01342e64429809a177a1b4c04d06d10f6e02683da86db133c1b642ef809a0bba0e8c1d1085121460268850912f196444b452f8cb214ba2d6ce110b590dc626783709133384444c45a19c22168244fc659113d113632c844c83d701340f5c4cf03d529be2678bde94db133c5f0404180822fea533c01904212986021863486270c4c530c30f12f1297e302847094bb1dcc4f24a5982f229660b68a598e8229664e88a599202295e29886c482471844091c123139129560fa8a5593ca295637d8a558de629564e88a558a02274a529c30d13a529461c5881e949f00f4527c0390c6d29364e68a4d8afa16ea208c283082119363268a4d8c8627a2525c06314970c6c3134a4980ca29262738a4993da189a523c41d148f240424d48fb88a611ea293c9e50a4f240447d41c593b607162608526833f07140cf4a458a4a291630286a08dc3274c370c6e30dc329b43704a4389d6273a3cac7951391290639b888c947b14c451ec2e9147b24242e04a3b881a08961c28224944f1cbc3e14799911e1e66231868591621e62208c38d07e90f8640e8373929e25f20bcc17906e71a144e9401b8082006e208801b97fe006e00d837397ce0dce5138be883a301340e8c1d106e72e341b9cb8b06e70dcc1f048b19ada22c62538d6e8cb336d432cc2dd1b6d010602084cf97aa133e03a8bd6809b2afc026c04d099f276c267c4cf1579013655f804d809a2af200dcbf900350f8642883e084a31964128c8b113b5086e10d8251880a09424bac06512e928e616f868c946f12ec519c5ff0c6928c616d8a068b13039c2c4c58914630b9c518c3530a7128ae379872c9453240442b4a2182e22882512ca0d13b5086e4ee821b89f2086e128821b92e6086e31f821b93b6086e25d821b843627223a2c2810e8b28944ee465f8bfe197e3a287d28997345c265c2271a310d9e092836684a32774128c4f904a325cc128c63f04a3276c128c4cb04a312ec128c28104a32724128c3fd04a3018c128c21d04a309cc128c65f04a30944514c1b9032b04640ca440b93b6102e265840b8976102e2058a29843a27220edc1db13a51aee35d8a29826a06fa512c063014900d63138035806a03e2511c07514471a2c0cd4a21815606f2241c7cb0907120c3ce4a1f8dda1cb250ec065143b189c50ec0a511a5286e0648a1b81a6286e0848a1980d60b9a079c0f313c9285e38183c4942b027c0c8425d93ba0976173825d85fe097612e82708cbf132432fc9db0cbf12ec50a43db87b6197e018865e942b272450ac09f142b132c50ac4bb14272724508c21d0045283e2558a0f83ee1292506c27f141b0c2c1a34a0b85ba281a504c30f0521281e18588cc940b0a241fa4a0189121a321fcc3f9140328dc1fd48499092279210dc125043527fe19d83c093fb1a144fec673033527d64fa89d293ef278c4fbc42b13ef0b1c34649f5861a1b9a4f9c5e9019127c634f89f194ee130a3c5c1150f15))))) (q (q (q (ReplayFast.packedGroup 6 0xf431a483d91ae278a3d8c83112ed168604587b085b328d416c43618b420d82020c041182120e60208c0e83a3074453646119072184641e89e8824f1844093c12713911aee3ec89488b13107435d40df81be1622524ca491399188637d862086470c8c4e741b7836e273a53aca751399183630689d495b72b6c4f147218e422752525ca4b1399102e264840a94770ebc51d46178992185a46dc09111b52116024884492d312ec4b449e193c2273a1c0c38113c52bd627189ce8cc7198c4e74aa58c0e2a924b7c96f13992bce0be81dc95e31cfc4464aef93a62bbe0f48aef88aa0772252c9c9094b13942524aed928e16622c8cd470b2335242c8c5911a852ba616d8ae985ba0a5256ec6f30eb127164e289d0955b10d424e4aa58e622ab253ecd3514fb34c453ecd4b14fb351c53ecd6709dd0cfe128833f867e277253ac5d114eb145c2794a5788d6295e3d6898094532734514c5d309e5267e4cf8a29936e28a64f182da933f0b744cfc2db133f0b5c4cfc80313b5232e20e849c9007278c401c8bf0d25200620e88018f5a20064c5875993ca1d660fa84b88e8f28a44f1473b85aa276a38ac43313b912d64ee84b5862a12d2388c167096510f6633843d82f231a21b9c8cb13990af606482bd8212034a091c81912f103be20e80ef887a130a03ac0ef00eb279403ac2bd00eb176c03ac5d100eb048c03ac07506e50e1e3998a0e82c305841c3c387111515de1dc85768b9304742e4c1150b930f042e4c3110aef0eac2bb43738e0e0dce4e6837393720dce1d6837382ce0dce28d83738de20dce0f4837393a60dce1b985c993ba1726185874686e727441b9c73b06e725e41b9c98106e719ac1b9c82906e70c341b9c90706e516466a08591933a0fc2277cd6309df12a4277cae5100508064f28201864e080610084b880eb176c03ac0ef00eb279403ac2bd00eb174403ac9cd00eb26e403ac4ef00eb0a0c03ac9dd00eb164403ac0750b9317fc2e4c5fd0b93197c2e4c9c90b93110c2e4c09f0b930c4c2e4c45f14f9164615e859193722a22277c9e509df26e4277ca8909df17f455244d9864a279a091ca57024703bc091c2bd0247176c091c5d102471724091cae902450f2e55083cb8f4e0f2e1a383cb86960f2e18e84be87470f2c4f342438eb2090e53a8756824726e4091c981024726e4091c9cd02470c4c091c12304871b4c121c243074727241d1ca5b0ccd048e4dc8123939a048e189812393a6048e3e6812382460e8e12183a393920e8e52d866684872004121cadd13b9048e3d681239372048e189812393ca048e0fa81238ff6048e11781238486048e16181238746048e1de81238d26048e4a081238b22048e20e81238e2a048e25c81238e22048e18e81238ee6048e4838123933e048e277812389b2048e4ee8123824629f2575c6d30cd52ba64e68ae993722ba61898ae98e8e2ba64ee8ae98ea61c323a3cae30e8d1cee459873b911a1cee398873b8e762ba64ee8ae990022722571c0650e19295e4dc8a579302295e4dc8a57853225e24cfc4bf140d231628f863690072abc401c99f1007364c44c4801939a2006185876e88230eac208423793a208de4808237846e1dea077c9b901df2604077c94301df176c077c5d101df2734077c31301df200c077c9d301df0af4077c0ef10032774400c801118b231452bc3a314af08bc56e4801937220062e88801939a200618988018ea61c32077c80101df2734077c9b901df0c4c077c28301dd20064dc8801930220064a18801939a200618988018ff620064008a578ede2722462c943118b1fec462c9b9118b2504462c8fd118b2404462c98b118b1364462c9d1118b0eb4462c167155120062fd88018c1e200640089c2900726e4401c947130120061d188c483cf079c40142bd8ba20af64ed82bd94ae0af640082bd85aa0af615e8ae385922b8e5718ae993ca2ba21bac0df06e92ba64dc8ae993022ba62618ae995a62ba63d68ae992022ba64e88ae9939a2ba64e98ae98e022ba62808ae982da19d2571c9db15c7176c571ca5715c7174457140ef954e03ba573c4a915cf2264573cd9315cb2244572c49315cb22c46ae4ae3946a2b8e16a8ae390022b8e4e68ae393722b8e1898ae393022b8e1568ae38d262b8e45a8ae38f0a2b8e5718ae58f9a274a571c94d15c70c34571c4db0cd52b7e118832294af276c52bc5db14af174456f437393a20dce1b98a578db2295a08fc11b023f047c571c66313912b86144834886e720641b94adf939a2b7e4dc8adf86262b7e144834695bb1d4c3334adb91fe2b6e3f084c28ef71dec4e84ad993a62b664a386e695af2514174476f8ede27323d4c10f0f51270e17689c392862602390c9c30e412b564f18ad585b61112159c9dd05671ccc1594ab19562278a551c06705cd29461448a5185ae0d1a51cca3913c526ae4f189ab85be2942424c9e5109326ac4244a7d832229f62038a7d8b0e29f60cd8a7d886629f653e8aa395461eea569c9a912712b460328ad180c62b463868ad18c1e2722361c9cd0d87189c361c0fd0d870c64380425f807a032a083c445020f041c2254235899206b611a897281631074058c1ad0d8502be05880af816e02be05580af815e097e4ee825f85fe097e12f8ad180c62b4633888e0959f209c4e648c38502230e1c583fc8a5f) (ReplayFast.packedGroup 6 0x1ce2078073808a01ce03982038106080e0c3820384060b8617083c381920f0e0c582d993c60b664e782d98c960b6645a88448407100c101c18f04070114101c18704070ac4101c9cf0407192c0c5c9cf03172c4433540e9939e03a6588866a80e7278c039c5db00e70a24039c30f00e72824039c0f900e71e04039c39f00e70f0c039c2ad00e70ac4039c9d300e719cc039c2a70dd1011601b804588d60116201804593c601160c38045881e01160c78045881a0116022807380e603a64e680e981d2062e2ed818b8406062e032818b8512062e187818b9412062e07c818b8f02062e1cf818b8f1e062e1e1818b8d26062e094818b8ce6062e376818b8dd2062e2cc818b93ca062e161818b8562062e281818b93fe062e19d818b8bea1712074cb17139d02d64e680b5851202d618780b586a202d655180f881070a24041c2d701070c3c1a340738ba201ce2ea80738ec601ce144807385ae01ce1a4807388ae01ce5518073939201ce0eb80738ce62912022c037008b100c022c9e3008b063c022c04500e71744039c2d7081501164e68045806e01162018045808a01ce03980838bb6020e187813880e700dc039c40300e70114039c5d100e7176c039c9cd00e70c3c039c9e300e722ec16c404593c601160c78072806f11ac01bc187006f12cc01bc037008b0114041c7cb0e5901ce387840a808b0774022c6ed0e5900de3968037896600de3e580378df600de4f2803788d600de3768037830e00de33a8037808a00de4e98037963600de0418037880600de4f18037831e00de0748037806e01ce42b80738eba01ce19b80b4806f1d8c01bc2d7006f01cc01bc0c9006f0f2401b40e9881e03a60c780e981d2062e3b1818b85ae062e551818a81d32794074c0e911cb239457bcaf714e903a620780e9864203a638980e98e0203a60748b1d939a2c7628b8b1d8b762c7641880b4963712cc58dc46b1637100c58dc9e31637061c58dc40f1637063c58dc72d16371f2c58dc6fb16371bb458dcb1b163b19d458ec9e5163b274c58eca47163b126c58ec497163b130c58ec10d163b2a8c58ec713163b0b7458ec701163b1d8c58ec0e9163b273458ec517163b189458ec5bb163b277458ec83103f92c6e4f18b1b8f962c6e37d8b1b8dda2c6e33a8b1b948e2c6e24b8b1b90ae2c6e551876294eb20c453ac30f14e92a8e0a68aa3821e2a8a58cc69f16331ac431e4a5f8cfa1a82387c9e30e1f17a4387c8bb0d25102e064840b88ae102e024840b807a102e52f89c883fb09fc1a340b5880602d64f180b5852202d634580b481770c841a640ad91c202b605680ba8253278c094c901025326bc26140c583fa03160fa80c593a2031638789e4816b061c05ac40d016b130c05ac41d016b1cb405ac0b5018b1bec062c6ed018b201c062c9d3018b0774062c0f3018b056c33540b5856202d626180b5881a02d60c380b58e5a02d658c80b593c602d634980b5917602d625980b5883a02d622080b593a202d60df80b5939e02d606280b58c7e02d60b380b5825202d609780b5816a102e22d840b83ba102e37980f2818b1a4c062c187018b130c062c41d018b278c062c40f018b063c062c441018b2c6c062c1bd018b2744062c0c508172384205c40b163b162c58ec9dd163b13ac58ec753163b0c044e64b1b917e2c6e4ed8b1b807a2c6e16b80c89633162458cc6b113a12c5e58b8b1980762c664e48b1994921f1a58bc2d701912c562fe883a962720c4589c30f12f12b460328ad195a22c4e186866693ff0e3c4ffc50313ff27fc1fe496d917e25b64b689da9623049c588c5fd033529ce45f8a7393b629ce5118a738e1a25b638f87da8fc7273c3f1c4f50add1e8610487a194aa0eb226ec20909bb12cc26ec72b09bb29cc26e42938fba0a4e3f182938fc20a4e3d089da817302e4149c29312db25b44e84b0f8486276a1d1c3c907452a7e5878a9f8f4e2a7e1608a9e961f0d2c587c347161f0b343894b0d8dbe199a51fc5e9019d212e4e7884b8bfe198a3cac0390f2b01243ca47e989d613ca3cac79513b50eee2e8872c86d70f041b5c0f306d7043424b420790961fa2102c48b040b01dc102c3bb040b0814103c36b040d222e4458a3f878228fe51f83fa91c704344714b0b937e12ca584c4f516130c3c2794b079a862c1e4ce8d408fef1fdc4e94b059356276a4fac9d313eb0a944fac94d13e90dce4e683738ee20dce17f8373862e0dce045837296071cec2224b018e362bfe3e582109017274c405c94f10152bf61c78afd871a2bf61c58afd8c6a2bf64ed8afd85b6185a3fbc9470fef1bcc2cc40d78276035e4a480d78fee035e06b80c88f8b278c3e2c2bf0f892be620c89e492d325a431a4055807a015612f805595f2015602a80c8956b029c55a4afb939e2bee54b870c95f300f457cc25f15f3032457cc11310211fde4a489768ef710ac3bdc2c708911486483852086ef0ddc4e840cb8ef6032e04e80cb810e032e47080cb8abe032a22ec45308bb11743fb477b81921dee069877b8156157a1bbc5470d890ae615c837681770b9c05dc8e1017702ec3bd4af789ea273a138c15104e12bbe1688aef813a2bbe18a82189493138c5244a6d82ce082a51ac2c3146b2bbc3ce49e98c962bba056c0ad0ef525de0698977857a2a8a41dc03b107720ec4a4c03911af)) (q (ReplayFast.packedGroup 6 0x114407940238806008e4f180239372008a075c2d708ad02d6415857c80fb2a0c4ee4045805a01164fd8024806f13d44b640238806008e4f18023830e008e0c68023831e008e2068023806e008e4e88023808a008e34980238986008e20e80239006008e45a802393b6008e03e8023939e008e58880238e3e008e1ff80238f42008e0df80238b12008e2c580238286008e01180b5807a18fa03ec40300fb278c03ec04500fb1a4c03ec8b500fb0ab403ec03700fb274403ec18700fb063c03ec9cf00fb01f405ac501016b294c0c5407d831e01f60c3807d939e01f6588807d939a01f6201807d808a01f6261807d883a01f601b807d93a201f6207807d837a01f62c5807d80ca01f6313807d86022382011c06500472924011c4eb00472724011c7e50045011605a8045880601164f1804580fa01160c7804581d601163f88045808a276a075c0b501d7100c075c9e301d717a4075c07d01d700dc075c9d101d7061c075c40f01d7063c075c40d01d71aa4075c8bb01d71a7c075c0cf01d70324075c03d01d7056c075c8bb01d72744075c1bf01d70514075c47101d718dc075c6070b1102d620180b593c602d603e80b58c5202d64ed80b58fea02d614480b585ba02d61a380b5919e02d650480b594ea02d64ee80b59486273203ec07d016b100c05ac9e3016b063c05ac5e9016b033c05ac0d5016b1fec05ac7f5016b276c05ac03b016b020c05ac29b016b272405ac9cd016b2bd453a407d80fa02d64f280b5806e02d64e880b5880602d64f180b5830e02d620780b5831e02d607580b5835e02d60d880b58c4202d605a81a791c2069e0d3815b91c2056e002815b93c6056e2f4815b81d2056e0da815b93b6056e3ee815b8556056e2ca815b83ea056e33e815b82b61a820fac50113a5069e2f481a793a2069e20581a793a6069e1d281a791de213a05ac403016b278c05ac40f016b063c05ac7fb016b0b7405ac7f5016b276c05ac0b5034f0a6c0d3c8cf034f29d40d3ca4313b903ae01b80eb88d603ae20180eb830e03ae20780eb831e03ae0d380eb883a03ae17080eb93b603ae4e880eb93c603ae47080eb81d607d63fa81b481d72744075c9e301d72384075c5e901d706d4075c40b01d506d617c8a5081d70014075c9d301d719d4075caa301d703ac0dac0e3036b0f240dac9cd036b1f640fa41a7830e069e01b81a7837e069e4e881a788d6069e20181a793c6069e20781a7831e069e0da81a793a6069e33a81a79546069e2f481a791c2069e0d381fb800a07ee07581fb827607ee4e681fb869a07ee3ec81f58b2a23ca0dac9d1036b278c0dac1fb036b23840dac005036b02ac0dac9e3036b17a40dac40b036b03a40dac1e5036b0a240dac9db036b1f740dac2ab036b16540dac67d036b1a840adc5fd139d01f601b807d93a201f6235807d880601f64f1807d830e01f6207807d831e01f6206807d82b601f60da807d83ea01f60d7807d80fa0f0e1e184878bd2121e47084878b86102e3f8840b8d76102e4ed840b8cfa102e22b840b9392102e302840b8a261a821e1c1af03f501f60ee807d8cea01f603e83c39546127a0fdc7fb03f7276c0fdc7f503f70a240fdc7ef03f70b740fdc7e103f728240fdc29103f703a40fdc1e503f720c40fdc5d103f7145c0fdc06703f7293433a41f593a207d60de81f5899e07d62b48a3e836b056c0dac037036b27440dac403036b278c0dac18f036b10740dac1b503eb1a940fac2e103eb0e3c0fac9db03eb0f0c3b1415b806e056e4e8815b8806056e4f1815b830e056e207815b831e056e0ad81f593b607d60fa81fb945a07ee35281fb838207ee1c781fb878607ee2f481fb91c207ee2e181fb88ae07ee06481fb8d7607ee4e481fb807a07ee30281fb8a2607ee35081fb83f6102e257840b9492273a1e4c28907930be41a743c385120f0e3fa83c385ba0f0e14883c386920f0e23982d9890e0ff20fac9d103eb06fc0fac1f505b307b41d6415b93a2056e4f1815b85c2056e16e815b8fe2056e20e815b8376056e2e188e0806f11ac01bc403006f278c01bc187006f103c01bc18f006f00dc0adc9db02b70b840adc41d02b724040adc15b05b30b641e1c80307871fec1e1c2dd019d056e201815b806e056e4ed815b82b60f0e16e880282b7100c0adc03702b7276c0adc2e102b72a240ad42e193e2278a0adc40302b7278c0adc90102b710740adc18f02b7033c0adc46b02b7061c0adc40f02b70b840adc3c302b7056c25c43c388060f0e4f183c385c20f0e4e983c392020f0e4f283c383d21ca2170c67305c3100c170c9e305c3063c170c0cf05c30324170c03705c3276c170c40f05c322fc170c69305c31fc4170c0e905c30b841e1c9c907872c544e742e18a4a0b8635082e18c16273a16cc9e505b31bb416cc1f505b31d640adcaa30ce903a64e680e9861e01ce07c807395460d32022c5e9081500de0228037806e01ce2018073830e01ce0c7807380e603a64e680e98ba203a616b80e9819203a610180e985b203a2039c04500e711ac039c18700e7103c039c18f00e71034039c07302b71bec0adc6ed02b729540adc9e502b7274c0adc67502b71c040adc36b02b7056c170c9cf05c32c443354073880601ce1018073806e01ce03982e18baa020a101c9e3040722a449d4073806e01ce2018073831e) (ReplayFast.packedGroup 6 0x278c265c9b511d507465da81d084830904265c4cb139118961a9857c8c2318443ea4621861e03fa303caaf118d181641786058fae26322fac9d30beb1c145764017877e005e00b85c68bd334ec2f4cd4f0bd335442f4cd410bd3267469a4565913e159622685659bca2b12285c0e30a171c4c285c2e70a03106425c44f7917a13de2fe84f688cb0254232422d8e7a08b224fc73105d90ebe389849c87130ea41c4c3af05d50cde27183378c1e1c3218bc9cd062f20bc3f442d18e1a0b4611786668563363c158c28d1b1901a603481e484431f2c10642018416080610b82018f961cb20c3c065030f13ac0c3c4e7030f13d40c3c49f1391055e280815782ae061e16b818793b6061e4f1818790da061e4398187917e1a4a0abc9cf02af21d40abc87302af08040abc22102af274c0abc157030f1f2c1c4415790e6055e280815793c6055e4368157830e055e110815793a6055e0bc815782ae0ac634982b191520ac645a82b193ea0ac626d856482af219c0abc87502af21cc0abc2d102af0c5c0abc50102af142c0abc20102af21b40abc5e902af061c0abc17902af055c158c0c905630354158c53d05631b24158c62b0d25055e0b3815782ae0ac63ca82b190ba25e2110c50104430c5c110c86d04431834110c59d04430c5c110c1e9044321cc110c87504431834110c72d0443061c110c177044305d4110c867044321b4110c2d104431404110c2010443278c110c8bf0443276c110c6fb0443130c110c97904432614110c41d0443201c110c801044303cc110c33704430884389418790ce061e439818790da061e1688187862e061e28081879446061e156818792f2061e15881868bd307b42f4c5e90beb0e244e945e9890e17a639685e98d6a130a1c4c21107131bb43964201862e08064e8820183da0806108820185a2080618b820193a208060f682018a020806436820190e6080643a820190ce0806401820193b608061c48201842e08064f182018e5a08063498201898608064e7820182d608060b2820183da080620e8201932a08064c2820192f208063d682019002080610085e9893617a619b85e9864a17a64f385e987b217a601a85e988f617a653985e9881a17a60b783c08b8318d42e0cabb0c6d142e280850b93c6142e439850b90da142e45d86928a03273c280c8730a0321d4280c5010a17085c285c20b0a171f2c396450185a21406439850190ce14060b385018a16140649a85019266140628085c1939a17063138b128a031ffc280c5011391142e20189788a030b6c280c9350a03142c280c9dd0a03237c280c9a10a03185c31a431790e60c5e18b850190ce261218bc9e5062f251c18b44658a2e064218bc9d3062f119418bc501062f0c5c2e0c4030b830b442e0c5c10bd323c44ee45c582320baa2e0c4030b832bec2e0c7d3139d1406439850190ce25e218bc501062f0c5c2e0c9d10b8321cc2e0c8670b8317042e2c2110b8b23644be45c18a0217064f285c190da170643985c190ea170643385c1898617064c185c193161cb2280c3170a030b44280c86d0a0321cc280c5c10a0314042e2c9db100514064e8850182da1406511850183c6140628085c593ba17164e785c5952e15ba280c2d70a03273c280c9d10a0305b4280c3090a030ecc280c5010b8b21642e2c7a90b8b19042e2c7db0e1917064e985c18b82171643685c590e61a4a2e0c9e50b8317042e2c6f30b8b21cc2e2c8750e59170618b85c193a217064f185c1916a170610885c185a2170643685c190e6170653685c1939e170645f85c193b6170616b85c18aca170658885c18bfe17060d085c1939215a601d80d48acb2b7c4e7431793c60c5e4f2831792020c5e436831790e6130a168c87505a3219c168c8db139d08661688219862e0862093c127139d02d64e680b589e602d605a86248a431814290c51314bd142e49a861e8a03103c57744cf80ca133e27184cf8a16189a257cd31095f2244257cd4d1ac1127e4e6849f811e189a243c6f913a911c64df897881cf2dcc073cb7101cf039c4bb426393a6098e65c82639582098a205c9cd081720943f442bd83da0af651e89d083eb27440fac2a50a4106d614080a4830f273c0c3c323030f27a433540238046061e0c381b5831e06d64e781b5962206d64e681b5861e06d649986268047100c011c18f004707d4011c023036b278c0dac9dd036b00dc0dac5e9036b03240dac9cf036b2c540dac7ff139100de3fa803785ba00de3fd803793b600de18481fc8047273c011c1f500472774011c023006f100c01bc187006f063401bc40f006f063c01bcb11006f06d401bc6a1006f102c01bc03713c906d64ea81b593c606d628b81b58a4a06d64e481b5907606d615e81b581a606d601381b580d206d617381b5800a06d62ca81b5836a11c64f28471932211c6108847193a211c648484718a8e17020dac9e3036b0a540dac8ff036b22fc0dac4c3036b276c0dac9ad036900de14a803793c600de01b870c88172754205c60d081726442f843ff80ca0ffe27183c98f9e284a1e1c1e3078707a41e1c81513a10e963fa869283f713ac4e741f58d1607d64e781f589d61c320e0c565038300f44f941bb872a289a0d7c9d1035f07040d7ca2d0375069e48989e283170b0405d40e981d2033a0adc0670ce905160f6872a8287))) (q (q (ReplayFast.packedGroup 6 0xb64e4802d805a1d164ee874580c61d1628b8745812a1d123becaf313a51d1618586268e431c844ea473587560ff2398c5db0b21185630a89d48e3b1d144ee46158bb61852216c42d099912fe25f89d48dd72754375c9a90b3519d6186866a8b2326cc515407f83b201fe03f8674877f220c1dfc7d5077f34dc303411793a6045e38085908023052c008c117062100364e4800d8b8e00361df800d801a004600889e68c0f0d6c303cd4d0c0f09042f6cd670bd9005e00b89c882ff27440bfc17f05d117b6000867c8b23076c2c8c07f03b110f621e89d08a470e2c4f1402d805a148e187882a8a1b223c3e745018c0e1ee226cc87d099b22143c342a798320a9e1538c16897f176c585437596e60dd61ba8b70876f0c9c26c42bd92ce0af636983ac84db2754136c9b904db01d4259420f879e1f5a0c6c09b06b103664d480d9928e2602016c517005b148c016c50d005b0254016c02d01b303640c6c9e3031b0634107c26d041f2794107c3b7041f083c15ec2bd097f006425fc59113a509b64f1826d934620520c6c9e3031b1a2c0c6c167031b1c1c0c6c7b1031b24cc0c6c9db031b0634136c97904db09b425fc0fd097f189c25fc289097f279425fc9b9097f0c1c25fc365097f1c0425fc9d3097f164425fc2bd04210ede06c83b793c60ede4dc83b7862620aa0c6c9e3031b268c0c6c1230e39036606c818d8f92273a06cc02d01b3147406cc51701b3148c06cc50d01b3025406cc0d9031b1a2c0c6c167031b24cc0c6c0fd031b189c0c6c307031b24cc0c6c7b1031b27240c6c979031b25ec0c6c243031b1eb40c6c235031b27940c6c9db031b0edc0c6c4bf031b274c0c6c591031b0ba40c6c353031b08440c6c7a7031b0af40c644bf93ca12fe0f4850a876f25ec1dbc7ad076f090c1dbc9c9076f08241dbc9b9076f14040c6c18d0b1d036606c820a848720c4121c31304872a044bd40d9805a036629180d98a1a036606c824393ca090e28d824393a2090e12183b793a60ede2c883b78dda0ede33983b785d20ede29883b78d8a0ede48483b78a360ede4e883b78dda0ede33983b78d8a0ede20e83b78d1a0b6a121c9e5048700b4121c1e9042d03664d480d9962620aa016c02d01b3278c06cc9d501b326e406cc31301b3145c06cc09501b31cc4313402d8a4600b6286802d81b200b64e7802d93aa00b6427802d937200b628b802d8a3a00b604a802d876e00b6398802d8b2200b6174802d86a600b63e4802d939200b6313802d906200b63d3802d92f600b6036802d929a00b60c6802d8b1e00b6016824393b6090e26682438dd6090e2fe82438dee090a0c6c97b031b049c0c6c11b031b063425fc23516050ede28b83b7812a0ede39880fc853b053414ec15f0eb1090e4ed8243954a090a13ec8830fa9090e473824384860bb20ffca2f0939036628b80d99072036628680d98a4603664ea80d9909e03664d480d9937e036628e80d9812a03664e780d98e6203664e980d981fa036607180d981ba036625f80d981b207fe07081ff939207fe31381ff879607fe50381ff906207fe3d381ff851a07fe14481ff851607fe13e81ff866a07fe4bd81ff86a607fe20c81ff93b607fe3d681ff85d207fe28081ff893a07fe14e81ff83fe0ede3be83b793ce0ede39a83b78bfa0ede1db85ed8bda08d2427cb13105520e64ea883993ca20e64d48839862620ae28b882b812a20ae39886268b8b04942e2481595b6205656b89808e97036407e45f191b217c60f485f08cf71c0c1e24045808a27222c8c94f0b2320644bd42438e96090a1b0c3610b230f34561443d85d210f6298843c8a5f19ec4e7443d92221b12131c43d04c509061208590884f2ed421342b1856214ba408c43d142d10561588414809b10f4026cbb5009b090402643c7887a0f1e5da83c681872ed406142ef976a0bba1accbb506b1002e120800a87e309041f847e98562225a1adc24106b507ae21e81eb976a07aa3f2c24110f10f1621e83c48037006c3f2c43d1139178e21e85e38036178a3ebc43d18e11f561208d208f9f0ac46c84041808230a20e8c1d117ed1ea60208c2a8f3310f4639478f887a31d23c3c2411a451e161208d248e9f0ac46c9473d8562365235ac1d117e90b3e6a582cf9a620b3e6b386b484470b3c111450193ca140618385018a021e9a34ec0130089163e4e4858f80da1a72111c2230b1d1c8603a87208e6301943e3450b93ca142e06e850a8a031c4c28047299522189a38ecadb05d11c3e49589d48c1f021c40845fb8c1e17ee2fd82ec895f0ac4257cd3b095f34dc257cd51095f3594257c893095f0004257c899095f1054257cd93095f2c1c2574577850615da0dfc41b037d1be60b686f98122066a374c8030dd31fc44f14207840e065a364c6f50e451aee0b6832e8d6b351c33ec2b10cf91aa62ea86a9938e1cb2352c7b70f3119f66b18ae68c57274c315c1770c5519364e7864d864619364a684da8c57274c315c0dd0ce918a64e6862989d616da1b9c36506e71e9c3c2436586421e1a19fc065067f139c19fc37313b909461b289d084430c34110c74f0c9904c638e82208037010400dcc31003501060e88041808204c65fa813184a204c64e88131907204c60988bfe84a30744128c04104a318645fa4241867e09064ed824184a2090612089dc8997) (ReplayFast.packedGroup 6 0xb3e4e882cf82520b3e22082cf89860b3e4f282cf883a0b3e22a82cf8b5a0b3e1e082cf81e60b3e37a82cf8f420b3e0e382cf8e4e0b3e1fd82cf8baa0b3e23980f881bf037c10c41ef8e92273a06fc09101bf131c06fc09101bf1cf406fc2cf01bf273c06fc0df03df27440f7c1ef0677049c19dc11b0677272419dca490e1907be37681ef939e07be04881ef8e7a07be2c381ef89f607be4fe81ef8b3a07be20681ef88ea07be23b81ef888207be15681ef825207be4f281ef83de0cee0b3833b87f60cee3d4833b87820cee2c7833b8676140a0f7c6a903df22b40f7c62703df0c340f7c0650ccd037e4e780df8122037e39e80df81be07be09381ef823607be4e481ef94921c3206fc2cf01bf024406fc73d01bf13ec06fc19b01bf103c06fc47701bf152406fc8d901bf07bc06fc98501bf209c06fc0df01f10b3e4e782cf81220b3e39e82cf859e1bae1d686eb8dd61e2e4e8878b8dea1e2e3c58815902a20ce4cd883389f620ce4e48833824e20ce524870c902b1cf440ac403102b103440ac46b102b130c40ac41d01e50d6e4e8835b81562052120c35b04811d2638687498cce1d26154830c844308843a4c74906191ae604f86b88a0314044f247e989761fa626487e993921fa638e89da895f031c257c171040d0de61bc84af85d612be257889a8fab035c3eac8e713b51e0e54e87838e0203f2364c1c712dd1a161c78685917611121d2c3a513c514360f186c889a72744269c9e309a71084269c7830d1907fe4f281ff878207fe0ff84d2884f1434213c685084d1f3e4f187cf916a1a4a3dec4050f7b10dc07947a983d2085a3ccc8310f33208c3ccc4d513b91e3e3d889788e7b273c39ec4330e7b277439ec0910e7b25e439ec3970e7b1ec439ec8310e791e1e1c78787917e1e1e1fe87878512276a196c0fd065b20cc313426185ce098619682608d5f1abc227478580c61e16568878593921e1645487858bfe25a23b7c37f13b51d3e48889c88e7b1dbc4f745ad93c616b645d886688c71fa42d6442788c61f3a1e9c7a907a5010602084268d6b1ea421341d183a230321b8c1d118150db635a8c0a86b30d641b642ef85de0dc21abc3570fa912a6254873c8927124c3a7435f86be1e121aec35d0f0d0f4e1e9878e884f1ef43c743d187a21e62204c409084d21b6535886c90eb209c43a45898e5a0842090c1e30b11004609080108d4b269c35241bb848a06ea102c10d04090dae1b589e4859f0b3c4ea47d78fea1f5a3a5c74b139927d654989cc84870c3c121433f89c60cfa0fac2a103e927ce4c889d48b1f0a8c4fa421994da275201fc03f14c1016e02d858e8127024c10c49f194da27524e0c9c113c527a60928a3a859f1bb41d6423d93b608f66a1823d847a0b3a4a2c6ed075924ee640893b980e24ea2f4c9450bd1206637983ac8bd320644c145279a9e149e2f48d428573279415cc90105730ae429349c782f2271e0d282509127224c39e4887910e1e1211bc945046f250c11b45ed9a8e17b2257c265095d26763b789c88d4b176c4ce456595ca1596352856493670a3412542378a6208de11b82ec933b1bec39649958bb608422e6c09f0b9b046c3c644298e8a1c0a018c5cd006300c4214496d82da25b64e7896d8cd625b6191896c8a87150c3c248b18a7222721e4c9c90793018c1e44115822a22c60ba819a912b175444ac7610c81000644a8001800222c64588d6484c32774130cd6f04c1261e16182ec92b7256c4c3c2e912eb2cf44bac547167d25b632581dc9277308410748e581562392447c35b111f0904447cd4d111f358c447cd5d111f2b94447c88f0acb1d3c2b2c7cf0ac924ae093892b94921c322acc55913a9239637a88e585ce239622e81da910b273c442c667110b296c335488385aa115a2dfc4e30b7d1f5e16e87d78fe2261a2c4c16d0b1117863868545906225d22a1c87f110d0f3e02083cf8f7a0f3e3c783cf99120f3e00d83cf90ca0f3e21d83cf8fca0f3e35a83cf90a20f3e2f083cf884e0f3e5f883cf981a0f3e61283cf87a20f3e3cc83cf990a0f3e42f83cf90fa0f3e44283cf8f0e0f3e69d83cf91120f3e60383cf98420f3e1e785438fae150e640854390aa150e43d85439106150e3ea85439a6e150e25785439aa2150e30385438f22150e1ea8543878a150e381854386e2150e1ac85438136150e59e8543967e150e2a185458a8a064a33dc09b0cf5028e05188e4922710340c846098c1227223adc63d0eb71d6c489c6371227049c489c9c9122700f4489c06314251f4643a897881f71f4407dc0fb0971244601d8a1091e723bc479c4b911e7057c479c12d01f123be09588ef829a03e2475ca2113a123961638962913b251c4c2489993ba22666b7889984b612ba44bc5e1084d098613084ae84cf22cc133485d90ba278a0c6c18d06e1224643d8891980e224642a8891984222461078c8090f328640ed4875906221d6571862690db278c436c7f110db22fc349441591821052289c5131391219e263869290bb240417048578c4e215e320885795a2274a427c823130920e6163883985a61c0233dc3590cf520ae0a687b2902b05c40d747c985f6117a33dc7910cf70dc433dc67b07a91e9e21387a78bc21e9e20487a7971a1e9e2c2809a8ceb19d44e7474586b20dc228ec9e30a3b0e3456a402d8a3a)) (q (ReplayFast.packedGroup 6 0x2b41a2c9d5068b1cf41a2c9cf068b037c1a2c0af068b02441a2c3a1068b22d41a2c403068b0d14234c46909ab135432ac9d30cab121c32ac9d10cab240432ac4c30cab0b7432ac7d70cab1ff432ac9c90cab00f432ac5ff0cab292432ac63f0cab19a432ac51f0cab0b0c32ac2bb0f3d135645f84d593b6135645a84d591521e12234c8bf08d3276c234c8b508d322a4234c9e508d31834234c78513a50d16187873c84632744118c68105d902b60568231815e08c645f823193b608c604882318e7a08c64e78231861e08c632f82318d5208c649982318e1a08c64e482318c4e08c63a982318e3e1c720eec10f093902b605780ad917e02b64ed80ad812202b639e80ad881e02b60ee80ad815a08c63a082318de608c637d823193a208c63b0823191ca1d8a056c1dd015b273c056c73d015b103c056c0df015b02bc056c8bf015b276c056c8b5015b22a4056c091015b0eb4056c0ad04631354118c9d3046308c41a2c34508d32744234c12908d30b74234c7d708d31ff4234c9c908d300f4234c5ff08d32924234c63f08d319a4234c51f08d30aec234c2c30f390d1644a872c84630244118c9cf0463103c118c74904632744118c12904631f5c118c9c9046317fc08a40ad812202b63b180ad939e02b620780ad860202b611880ad868a02b6056846993a211a60bc8469825211a6588846985ba11a63eb84698ffa11a64e48469807a11a652484698c7e11a633484698a3e11a632a8469857628d20eec9cf03bb1cf40eec40f03bb02bc0eec8bf03bb276c0eec8b503bb22a40eec09103bb27940eec6bb03bb1bd40eec1dd08d31d8c234c4690f171e143c5c9d30f1711543c5c8150f171c043c5c0ff0f1707643c5c0650f17192c3334785939e1e16267878583de1e16191878580ca1e163a98785824e0b163a789dc83bb1aec0eec6f503bb27940eec9cf03bb1cf40eec40f03bb10340eec0af03bb22fc0eec9db03bb22d40eec8a903bb02440eec57303bb11dc0eec62703bb01940eec78503bb274c0eec45503bb19040eec2c503bb20540eec36b03bb03440eec17503bb00ec0eec1dd0f1727243c5c64b0f1717fc33447858c4e1e160328785915207ba35dc9e50d771cf435dc40f0d7702bc35dc8bf0d77276c35dc8b50d7722a435dc0910d770eb435dc7630d7711a435dc4d50d77274c35dc1e90d77115435dc6bb0f0b19043c2c5d50e591d264e9874981221d263b187498ec21d260f6874991c21d26229874982da076a26ac9cf09ab133c26ac30d09ab272426ac72d09ab199c26ac4d5124d11a63b1846993ca11a6180846988d21d261a2874993a61d260f4874990f21aee21586bb821e12e21a2c9cf068b0c341a2c66b068b22141a2cb11068b27241a2c03b14350cbe59e832f967e0cbe537890c84630244118c9eb0ec502be11880af81be02be39e80af815e0cbe1d0832f939e0cbe197834585ba0d163eb83458d761ff2197c9cf065f0244197c853065f0cbc1a2c65f068b07241a2c3b3068b27741a2c7bf0add07260cb81c982f207263e581c988f6072613781c983920d162cc8345926625c2057c0df015f02bc1a2c2dd068b1f5c1a2c7fd068b27241a2c03d068b18d41a2c5ff139d02be057834593a20d16048834581be0d1639e834590a60d164268345824e0d161978345939e0d161a2874987661d264ee87498f7e15ba1a2c73d068b11ec1a2c807068b1c341a2c72d068b01941a2c5d50c4d0cbe048832f86020cbe18c875a815f037c057c0af065f0b74197c7d7065f1ff4197c9c9065f00f4197c635065f17fc4e740af8e9202be11880af812202be06f80af8e7a02be42980af909a02be19780af824e02be31a80af807a02be3fe80af81a602be0d080af842e02be4e780af82d602be0b280af8e1a02be08a80af926602be3a980af939202be31380af8e3e02be1a280ae8e9302443a4c0df0e931cf43a4c3010e930c643a4c7850e930b743ad42318e7a08c64e7823184621d264ee87498f161d263df874981221d2606f874990661d263a488529067197c3864815821e205608987588f170c3c39e478581221e164f580ce8eb7214c3adc84d0eb7065c3adca1b0eb7049c46b42318e7a08c6048823181be08c6118875b93a21d6e3c2875b88061d6e374875b8d3e1d6e4ed875b8eb61e2e35883ac8f0b27543c2c6c90f0b201c1d64231939e08c6048823181be08c6118874985ba1d263eb874981921aee4e486bb807a28ca118c73d04630c6c118c0910463037c118c8530463197c118c6bb046315cc118c9d30463189c118cad104631e1411844cf939e133e2ff84cf899e1c32375c9cf0dd71c34375c3230dd71d4c375ca1d0dd72234375c6b70dd708b44ed46c986361b261d9847a8d5324ac0c845ad8d92065a239c93d139d11366f1844d884e113219dc8bf07490b3e25982cf8e5a0b3e3e58216822b273c08aca490e19037e10c80df8122037e26380df81be045639e8115822a0b3e167833b824e0cee08d833b93920cee4e7833b94921c32094c40302510b3e4e982cf81220b3e2c382cf8f1a0b3e4e882cf82520b3e4f282cf82ce1ea208ac115059f1cf4167c9cf059f0244167c11b059f2724167ca49059f049c38641158122045626381158e7a045606f811593a6045608a82cf8b0e0b3e27d82cf83360b3e3c682cf881a) (q (ReplayFast.packedGroup 6 0x18c0dec1c504ad058e0108163936e058e4cf868c82430084090c9bf024326dc090c9e302432754090c9a702432794090c60d0243274c090c9cf024329e4090c97b0243253c090c94d024326ec090c3a102431f2c090c20b0243059c090c99302430244090c9f7024304840b1c41d02c710dc0b1c48902c71ff40b1ca0102c700f40b1c28d02c7058c0dec8c3037b00ec0dec9dd037b04a44e441638122058e067816393a2058e4ed81638172058e08881638c72058e30081638d06058e2a081638a3e1afa090c021024326dc090c99f0d1902e604880b9819e02e64e880b993b602e608880b9824e02e630080b98be602e64fe80b9933202e628f80b991ce02e617f80b98d7e02e63ab80b98eaa02e64ee80b98e5e02e2088c63502231bdc4734021812200864e780218222008639e8021804204864f181218806048609081638cbe13e2088c0210223278c088c2db02230484088c73d02230084088c9e30223100c088c1910223058c088c7f9022306f4088c9cf02230e3c088c111039311240e4c18103930bac0e4c3890393100c0e4c65f039311ec0e4c4590393015431a41bd861e1cf20dbc9dd036f0ecc38e41218e7a0486010812193c604862018ad482230244088c73d02230084088c9e30223100c088c9cf0223266c088c6a91391042654283ac81bf1dec4f140c5818a037e3a08210815b1d4c056c31901bd00864e78021804202b632f80ac81bf13ac06fc06501bf1d4c06fc0fd01bf0c043d940ad8e7a02b605680df8766037e4ee80df939e037e54b870c815b037c056c091015b0084056c73d015b273c056c65f015b02b4084c21102130c3c0e440ad804202b6056810981220426088810993a604263b2810993a20426352810882230084088c9cf0223197c088c111024322d4090c8a90645044605681118fea04460488111821204460108111832e0446088812193a604860b6812193a204864808940822302b4088c02102231cf4088c9cf0223037c088c65f02230244088c10902231cc4088c21102230c3c0e440df81be0446048811182120446010811193aa044639181118e82065a06fc10901bf008406fc0df022302b4088c73d0223176c088c5d90223172c088c9d502230484088c8a9022322ec088c8b5022322fc088c9db0223273c088c111036f248c0dbc995036f2c040dbc65f036f06f40dbc1e9036f121c0dbc9d1036f093c0dbc1b70677274419dc0210677212c19dc9c90677027c19dc197067705e419dc36f0677254419dc70b0677196c1c9424f93ba093e10d824f8d92093e461824f8a3e093e137824f91ba120a0dec65f037b0c8c4e94111815a04462ed8111822206f624381bd93a206f608487468223273c088c121022302b4088c5d3022104a62ff812989ce1c32088c8b5022322a4088c9d302230c34088c73d02230444094c9dd02532214094c31b1339048639e8121815a04862e9812181be04864e78121946e04864e48121813e0486525812193ba04860108121824204a63a981298cbe1c32090c30f0e7904264f281098042042639e81098212048622a8121861e11ea084c73d0213274c084c9cf02130424090c8b5024322a4090c30d024322fc090c9db02430244090c129024304840dec9c9037b044438e4129861e1cf2088c9d3022322a4088c8b50221042606f8109815a04264e781098042042639e81098cbe042631a81098e1a04261878108824317fc090ca490cdd00864e780218042048605681218e7a048620181218fea04864298121855a048609081298e8e04a64e88129890e04a64e98129825206f60de824f8766093e4ee824f8ea607ba0dec129037b02b40dec7f5037b1cf40dec403037b0ab40dec853037b04840dec747037b27440dec021037b121c0dec9d3037b0cec0dec9db037b02440dec1bd049f189c127c06503dd06f64e781bd8ffe06f60f781bd939206f6275871c82530c3c39e4121804204864f28121824204a648189d282431cf4090c475024302b4090c73d0243100c090c33b02431fd4090c2ad0243214c090c8b5024304a4090c12113b504a6187873c8243273c090c30d02430444090c71d024322144e441118c9a213a057c99113a9008639e8021815a00863fa8021868a0086094802193a20086057802181be00862ed8021812200862018021867600864ed802190a6008645a80218dfe00862618021881e00862068021939e0086398802193a60086286802182da00862338021824200860cd8021962200860de80218c7e008625d80219392008602180218042044638f81118e1a04263a987e88043189c010c64100430084084c1090223044412744678a5202b21a2c9e5068b02b41a2c73d068b100c1a2c6ff068b103c1a2c34508cf274c233c45508cf119c234c1e908d318ac234c7130971119e29480ac868b1cf41a2c0ad068b27941a2c7f5068b176c1a2c091068b214c1a2c8bb068b100c1a2c6ff068b10341a2c529068b287c1a2c9d1068b07b41a2c079068b0f041a2c0f3068b119c3c340af861e1cf2056c0af015b22fc056c9db015b0244056c73d015b02b41a2c9d5068b0e841a2c9cf068b0d14234c65f08d311a426ac1c909ab0ecc26ac9dd09ab1efc3864469812211a63b18469832e11a60358469939e11a618084698ada11a622b8469939211a6524870c868b) (ReplayFast.packedGroup 6 0xd0e26d83438a06243a118c91d046322a4118c8b50461071656389e28173008405cc9bf01731b9405cc021017321bc05c41bd837a037e4a6897a817302e406fc1c501bf272406fc02101bf273c06fc9b701bf26fc06fc9d501bf269c06fc9e501bf29e406fc0df068718341a1c3a10687264c1a1c9d306871f2c1a1c9d1068725ec1a1c94d0687072419d434193a20d0609383418c020d064fe82508677276c19dc9d10677273c19dc9e3067700ec19dc2df067728e419dc6590677107419dc53d06771b0419dc6c50677186c19dc6d90677136c33540b9838a02e64e480b9804202e64db80b993c602e605c833b85be115a05cc021017326fc05cc9d50173269c05cc9e501730e8405cc1e90173274c05cca790173020405cc9b7017325ec05cc94d0173093c05cc3e90173071405cc9c90173027c05cc9f70171081630f8205926603f20dec1bd139d02e64ed80b9804202e64df80b993aa02e64d380b993ca02e61d080b983d202e64e980b9936e02e64f180b9810202e64e780b983da02e63e580b982ca02e61f580b987d202e606f80b990e602e616d80b9938202e634680b9908202e610280b9883a02e605c8350865735b4195c9dd065730c4195c9cf06572b04195c04106573224195c865065721fc195c8870657187c195c70d065719ac195cb8d06571384195c643079d093e4a7897a838b1ffc0e2c9cf038b17fc0e2c933038b212c0e2c9dd038b02444fa40df8042037e4df80df93aa037e0b386e481030084040c08101bf269c4f240818102037e01080df937e082a040c1c50103037c040c081135507164db802081bf020406fc24f01bf0cec06fc9cf01bf197c06fc32b01bf276c06fc0df038b13240e2c635038b273c0e2c65f038b22dc0e2c8ab038b0c8c0e2c60d13a5037e4ea80df93c6037e06f81c58742071622581c5888a071608381c583d207160e289d2867726fc010432b936e0082127c081049f0084127c9b7049f26fc127c9bb049f278c127c9d5049f0e34127c167049f093c225408181020cae010832b88060cae4db89e2850b2744142c2a505090c064548301916a19d212ec9cf04bb0974180ca230603136c180c0ad11710976494867481030cac040c30101030084040c9b70103278c040c08104bb0e2c12ec9db04bb0e3412ec38f04bb273c12ec65f04bb037c12ec4c90c69037e4f180df939e037e32f80df87de037e1c580df93b6037e1c680df871e037e04880df8322037e0cb80df81be097603d825d92660976492825d8c6a097601e825d90820976069825d85a60976035825d8c060972195c021065726fc105430180420c064db830181020c064df8301934e0c0653c83018416095e4f18257886a095e21f8257880e095e1c5825793b6095e1c68257871e095e4ea825793ca095e1ef825784ae0c0630689d284af273c12bc16504af279412bc97b04af1eb412bc94d04af275c12bc49d04af07cc12bc1ed04af274412bc84104af072412bc63504af1ff412bc12704af17fc12bc09104af266412bc9c904af033c12bc03304af043c12bcaa304af0b9c12bc12b04af0cac12bc05d01fd02060108081936e02064df8081934e02064f280819376020604082578896095e12782578042095e4d3825793ca095e4df825784ae0c0630689d284af008412bc9bf04af26dc12bc9e304af269c12bc9e504af020412bc44b04af111412bc10704af071412bc2d513b507164ea81c5939e071632f81c58cd6071632781c58ca207160b381c5883607164e881c5882e07160e481c58222071601e81c58982071604881c58742071616981c5939207160c881c5832e071624481c588fe071609281c58232071650d81c58c06071617581c5931e2772040c021010326fc040c20b01030714040c08104af008412bc9cf04af26fc12bc9a704af279412bc25706030c0419dc60d13a50c060108301936e0c064f18301934e0c064f2830188360c064e88301937e0c064ea830193760c060b3830194f20c064bd8301929a0c060e4830193b60c06180833b813e0cee4e4833b90960cee4ee833b87420cee24488c286030084180c9bf06032754180c9bb0603059c180c9b70603278c180c9a706032794180c41b06032744180c94d06030724180c9db06031074180c30106771f2c19dc4890677230c19dc9dd06771d4c19dc70d0677180419dc9c714450c060108301937e0e8208bc0f3022f155c08b42578042095e4db8257933e1a32127c213049f12241fd41c5804207164df81c5936e07164f181c5934e07164f281c5838a093e4dd824f886e093e1d0824f868628020e4c4c90379071601081c5936e07161a0868c80ff01fc07941bd8222058e30081638be6048628f812191ce18da040c021010326fc040c9d5010326dc040c9e30103273c040c407010326ec040c9a701032794040ca7901030244040c20b01030e84040c9f701031834040c9930103059c040c08102431f2c090c1f30243274c090c9d1024325ec090c94d0243253c090c12102c7133c0b1c9c902c7058c0dec41d037b10dc0dec7fd037b28040dec0cf037b115c0dec03d037b00cc0dec28d037b276c0dec111037b049c0dec601037b17cc0dec9fd037b26640dec51f037b239c0dec2e7037b1afc0dec547037b15040dec639037b0ba40dec755037b1cbc0dec9dd037b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c60458071813e01c61b980718ede2722022c9d1008b274c022c9cf008b0084022c9a3008b2794022c04500e3049c038c7b100e324cc038c70700e319ac038c97b00e3093c038c9db00e30b0c038c6d900e30dcc038c23100e3000c038ca3700e32aac038c63d00e305fc038c9c900e3010c038c51f00e32234038caf100e3089c038c9dd00e300ac038c30b00e301b407f404593a201164e98045939e01164d1804593ca01160108045833601164fe80458b1e011611880458392011651b804593b601161b9804580e201160228299954e0a663008299850a136a094c9d502530e84094c7cb025324b4094c9d1025304a414cc2030533279414cc60d0533274c14cc3130533260414cc29105331f3c32640c1895a030600780c18042030611b80c18dca030661880c1939e03064ea80c18742030606c80c197fe03061f680c187d6030667880c19c7e030672880c19bc2030663c80c1803603065ac80c180a203064d180c193ca030628080c18652030630680c1953e03060f680c193a6030665c80c1817a0306060829994de0a664e8829999220a66560829986ea0a662ef829981360a6630c829990d60a6602082998f4e0a661b6829997e20a663f2829999120a666128299980e0a66432829987a20a66131829990fe0a66642829984fa0a66443829990be0a6643e8299899a0a6669d82999a6e0a6644482999aa20a6630382998f220a661ea8299878a0a6638182998e8a0a661778299971a0a663ff801481e71074079c98b01e508de0488237846e0a664dc829986260a664bc829993020a6614882998a8a0a663498299855a0a663338299916a0a661688986846f26e411bc021046f024411bc9cf046f0c4c11bc979046f260411bca51046f151411bc9db046f08dc14cc2e1053322fc14cc8030533199c14cc2dd05330b0c14cc8410b8108de0488237804208de4e78237937208de189823792f208de528823793b608de2a28237930208de14c823786de08de40182378e1a08de4ee823785ba08de15582378c5e08de276838682d300840b4c09102d31d8c0b4c28902d329440b4c2d702d301ac0b44123941e09ea073c1270335036e1dd80db8d1214fa02bc07901e5003e010800f81ce003e091800f9372003e06c800f939e003e0078057813e015e4e480578bfe015e51b80579096015e3ff80579266015e0fc805786ce2772007c4ad001f048c007c9b9001f33c4007c9a3001f2794007c021001f2754007c60d001f32e4007c3a1001f07b4007cc91001f31e4007c6e5001f30c4007c9cf001f274c007cac1001f0104007cc89001f2194007c87f001f221c007c01b001f21ac007c7e5001f0364007cbff001f2744007c619001f0db4007cc25001f0f44007cc85001f217c007c87d001f1334007cd3b001f2224007c1f3001f039c007c165001f05ac007c329001f38fc007ce51001f26d4007c501001f3784007c237001f212c007c9c9001f0d14007c9db001f350c007c289001f0d94007c373001f353c007c0bd001f0054007c001001f0dd4007c3db001f00c4007c409001f2fc4007cc07001f098c007c27d001f34dc007cd4b001f359c007c67d001f351c007cd31001f08e4007c0db001f003c02bc057079f08141e7c12700890d164e7834589920d160e48345837a0d162a288b8846f27741d4412993a204a61018129920204a626181298d3e04a63f78129852204a645a8129906204a611b89828247039c091c9cf02472c4c091c97902472604091c29102470ab4091c09102471ec4091c5450247136c091c2c30ccd039e25680e79c7e039e72880e78122039e09180e7936a039e4d180e79372039e4f280e78a02039e4ea80e799e2039e1d080e781b2039e19480e78c1a039e32480e783da039e4e780e793a6039e65c80e793a2039e64880e78752039e4ee80e781ce04a63a98129917204a63868129868204a648f834481cf0084073c9cf01cf2774073c12901cf2724073c0eb01cf276c073c61901cf2ffc073c09101cf2d64073cde101cf31e4073c83101cf0bec073c30701cf06f4073c03d01cf286c073c0e7079f2c4419543a9939e0ea601083a981220ea618583a985060ea650583a994a20ea626783a9942a0ea64ed83a993920ea645f83a9834e0ea603183a981fe0ea637583a980de2c42091c02102470dbc091c9dd0247273c091cb1302472604091c123075329441d4c7530753276c1d4c8bf0753200c1d4c2e107530aac1d4c2dd075321041d4c387075320dc1d4c66707530b0c2e0438793920e1e2ff8386872722fc1c9c85d07272ba41c9c9d1072721041c9c6f90727049c31a436f80420dbe185836f94160dbe52881c59006276a0b4c30703c903664ea80d982ce1b92040c0d9010317a4040ca5913a500860108081810205a64d389e4820730941e940b997e20742040c36f010302e4040c08102070244081c1910207065c081c169020701ec081c103038b0ea40e241038042040e05c810386de040e0488103832e040e0c8810380f6040e040810382d2040e4e78103926a040e4d681038766040e1c481038782040e4ee81038252040e38681039392040e05681038ea6040e41d8103884a040e2368103893a040e0878103820619621b7c0b906df11d404043438be60d0e1a189e2868b278c1a2c9d1068b08c41a2c90f09b5) (ReplayFast.packedGroup 6 0xaee32f82bb917e0aee31a82bb8eb60aee16688408197003c065c45301970624065c021019708c4065c30f01970644065c1270197032c15dc34705770d2c15dc48105770a6415dc38f057722ec15dc26d07f90a6616d869281970a24065c1f90197276c065c63501971c1c065c03d019503d64e780f5846203d600780f5861e03d623d80f58cbe09b202dc2e700b708dc02dc62b00b7019402dc4e700b713ac02dc67500b703d402dc12700b508c64dc823084db0ecc136cafb13b908c60078231880608c60108231900608c604189da83130624118c23104db046c136c9c904db273c136c00f04db1aa40484267801e099e04886a88313003c0c4c9cf031308c40c4c18904cf046c133c9c904cf2924133c1270e1908c627d8231846227c2103c6f5040d08c60488231937208c211fc753046f199c11bc70d046f180411bc30d152908c64e78231801e08c62018231861e08c64298231900608c645d82318c6208c64ed82318f2608c611882378ba208de38f82378e222322118c6270463019438642078dda18aa0b4c19b02d303e40b4c8ef0f6505860108161861e05863b981618b86058605d87ae82830b6c420412f8aee04be063812f93a204be1ad812f819604be0978141828205820a3c501095904763dc84ac808b0084022c1f9008b22fc02240638042018e4ee80638616018e42b80638ffe018e4e4806380c6047607f811d80b604763c0811d824e047619189d2817b22a4487408b8f6e022e249808b913e022e6f2808b889a0d82040c02101030c1c040c2c9068d01ee4ee807b905e0aca03ac2930ecd01161b989da801f0084007c00f008b011403ac9cf00eb01ec03ac65f00eb1c1c03ac9db00eb0a2403ac0750103268c040c9e501030dcc040c3650103031c040c08b010302041034075804201d603a80bd808a02f603d80bd801e02f64e780bd8cbe02f638380bd93b602f614480bd93aa02f61d080bd8f9602f605e811d8116047604f811d86e604764e4811d946e047625d811d9152047645a811d8c7e0476191811d93a60476243811d93a2047628f811d8ed2047615c811d8f3e04763d2811d8576047619f8668817b003c05ec9cf017b197c05ec7b112f10206010808186e602061b280819266020605e808180de0206301808192b203fa03dc0d900eb024403ac00f00eb011403ac9cf00eb01d403dc14700f7049c03dc9b900f7008403dc19700f701ec040c707010309b4040c9db01030804040c72d01030a24040c209010319ac040c74101031ec4040c9e5010325f4040c37301031eb4040c6d30c5501ee007807b808a01ee4e7807b80ea01ee0a3807b832e01ee03d8081824e02064dc80819336020608e80818e2202060b4808184620206040823793b608de1c8823787ee08de1e0823793ca08de3a0823784021c9a040c00f0103051c040c1270103266c040c9c90103020411bc66313b9020602280818ff602064e780819372020603a80818e2202061188081801e02060a38081824e02064cd808182d202060cb808182f2020618580818b9202064f280818e8202062c48081846e02060328081847e020613380818b5a0202133cad313a508fe1aa823f922a08fe208885a846f25c411bc0ff046f071c3fb423180ea08c64dc823190421c820b4c9c902d30a340b4c28902d30a0c0b4c9db02d327740b4c7fb02d312f40b4c73302d3139c0b4c46f02d31f040b4c66502d312ac0b4c8a702d322cc0b4c2e51261051e0c8809081831c4c4654045939e01160078045812201160c88045824e01160cb804582d201164ed8045808a03064ee80c1917e030633180c18e1a030630f80c19392030603280c18ea6030606b80fc808b003c022c091008b0644022c127008b065c022cae3008902064e4808184ce02064bc8081938602062d8823e808b0084022c091008b0c2c022c283008b135c022c347008b0e7c022c0ff008b0b34415400f801e0116040804593aa01163728045874201163e58045818201164e78045828e01164d18045925e01164f280458cf201164c980458c1a011651b804593a201164e980459392011604f8045808a08c61a28918828f03040a3c081028f27540a3c021028f273c0a3c3a1028f003c0a3c443028f19e40a3c14704632c4c1a341478512051e0fc814793b6051e3fd81478992051e4a081478b82051e3b4898081830204060c6e50183003c060c44301831ff4060c03d018303040a3c127028f051c118c051046324bc31a40c1810203064ea80c1801e030622180c18042030604880c1819e03061d080c18f96030620380c1933203060cd80c182f203060d080c180a203064d180c1924203064f280c18d8a03063e4890c81030304040c9b90103003c040c4430103101c040c0210103281c040c9dd01031794040cb13010325e4040c34d010320a4040c0910103189c040c0f901030204118c19b0463049c499408193720206040823180de0bc2094c7fb13b503064dc80c1801e030622180c1880e030601080c18122030606780c1946203064ee8073804201ce2f28073862601ca038c40700e30084038c31300e3137c038c34d00e3251c178400f8042003e0078071846e01c64ea80718dca01c606c807187d601c61d08071939e01c63e58071818201c60948071934601c64f280718c1a01c60f68071808a)) (q (ReplayFast.packedGroup 6 0xd61a38035811200d60258035813200d65058035827200d65048035851600d64ee803593b600d62828035874200d60b2803587d600d63fe8035819e00d64208035939e00d603b8035821e00d6017803593ce00d601a805d80ba01ee09f807b80f6031620780c58cbe187a03dc2e700f7266403dc1270c690176187805d85160176044805d93ce017601a805d851a017623d805d80f60176207805d93920176551805d80ba188204cc04b13e1020e4cc82e680970084025c04500970b74025c00f00970c3c025c34700970a34025c34d0097012c041ca0b010704e4041ca0901072774041c9db010713a4041c841010718d4041c8350107049c041c1910107161c041c9990107066c041c40f010705e4041c0e901071c4c041c1fb01072794041c9af01071d04041c2e101070e4c041c2b50107274c041c9dd01071cb4041c5ab0107165c041c59901071dd4041c953093d012e031804b8042012e022804b85ba012e007804b861e012e1a6804b868e012e146804b8526012e505804b8272012e504804b8a92012e4ee804b93b6012e3fe804b89da012e067804b8096020e4e480838e66020e4e780838ea6020e13d80838246020e0018083824e020e27d80838b0e020e0cd8083881e020e0d080838e26020e4e8808393ca02064d7885c80c70244031c9d500c7003c031c08100c72744031c063010726e43874063939e018e0108063801e018e022806385ba018e187806380c6020e040808393a2020e2ad808393ca020e05d8083869a020e18e80839416020e504808393ba020e3a9808395f6020e27480838c36020e32f8083881e08da040c06301030084040c04501030b74040c00f01030204041c127010718d4041cafb01072104041ca2513b902064ea808180420206022808185ba02060078081861e02061a6808182c202060cd808193ca02063a086fc80c70244031c02100c70114031c2dd00c7003c031c30f00c70d34031c9cf00c7018c040c9d10103156c040c9e5010302ec040c0810107274c041c4550107020c04cc40f013311ec04cc26d0133049c27d4083861e020e38980838c82020e0bb8083927a066a040c9d50103156c040c9e50103273c040c02101030114040c2dd0103003c040c30f01030d34040c34701031bb4040c72b0103282c040ca0901030a24040c9dd0103276c040c1c1010313b4040c9c90103099c040c7330103103c040c713010303a4040c99901031694040c1270949018e4e78063801e018e031808193a602063c680818b9a0206093808193920206524870c80c72754031c02100c70114031c2dd00c7003c031c30f00c70d34031c05b00c70584031c9e500c726bc2cd405b824e016e23987ec808b0244022c9cf008b016c022c65f008b0624022c00f008b273c022c04500c70084031c30f00c7020c031c8a900c722fc031c8b500c707e4031c9db00c70e7c031c08100c706ac031cafb00c5020e010808384da020e18780838c6a020e386808395f6020e07a808380ca020e4ee808381fe020e5038083859a020e01e808382be25da02dc00f00b711ac022c00f008b0c3c022c04500b711ec02dc9cf00b7197c136404581220116007804588060116041804593a2011605e8045881e01160108045939e011618780458196011604c8045916a01160fc8045923a01161a58045873e0116022805b8766016e136805b93ba016e1a1805b8ea6016e333805b83de016e404805b846e016e325805b8586016e4e9805b863a016e0a6805b863e016e4f2805b83ae016e06288f8808b0084022c00f008b0264022c8bf008b276c022c30f008b07e4022c39f008b0d2c022c8b5008b032c022ca7b008b0e3c022c403008b020c022c9d1008b02f4022c40f008b273c022c3fd008b268c022c9e5008b011402dc31d00b7123c02dc05b00c503d618780f58c6a03d657d87e88133003c04cc4030133020c04cc9d101330a5404cc9e5013302f404cc0210133026407ac30f01eb294407ac18b01eb276c07ac90301eb274c07ac25d01eb277407ac3b30751032e00780cb8806032e04180cb93a2032e05e80cb881e032e01080cb939e032e18780cb90a6032e26180cb917e032e0fc80cb9202032e4ed80cb8696032e1cf80cb93ca032e18e80cb819603d62ff80f5939203d611f81b68197020c065c9d10197003c065c4030197130c065c90101972794065c853019722ec065c44101970084065c1f901970c3c065c34b01970d1c065c41d0197103c065c40d019709b4065c30101970ff4065c48f022d020e00780838042020e04180cb801e032e04c80cb815e032e4f280cb8806032e4ed80cb917e0a5204cc9b901330264065c9d1019702440654099813203d64f280f5831203d64e780f5804203d611880f5801e03d618780f5920203d652880f593b603d632f80f5917e03d631a80f5828223da065c0cb01eb008407ac23101eb003c07ac30f01eb064407ac12701eb03d414cc8bf053307e414cc9db05330e7c14cc4af035503d60c480f58c6a03d601080f5801e03d618780f594a203d64ed80f585322102065c9cf019708c4065c00f01970c3c065c47b0197197c13640998122026607a8099801e026622a809993a602662298099831202664e78099804202661188099861e0266065809993a2026650f809981320aee52882bb93b6) (ReplayFast.packedGroup 6 0xd4004c9a900132794004c05700131064004c37500132144004c41b00132744004c61900133244004c417001310d4004c43700131074004c0090017049c005c9bd00173904005c40300173944005c14700171014005c02100170ca4005cde1001731e4005c01b0017281c005c7c900172774005cd6d00170b9c005c207001701cc005c2eb0017019c005c9cf001730c4005c6630017047c005cab300170054005c61f001719ac005c70d00172ffc005c041001700c4005cb8d00170574005c06500171514005c4e100170db4005cc8900171024005c74500170d64005c77f00171e0c005c97b00173094005c86500171c0c005cc0700170d14005c643001732e4005c26300171b64005c3d1001710ec005c3c50017350c005c87f00171b14005cc8500170f54005c00b00ef14d403bc53700ef217c03bc35700ef064c03bc87d00ef0d7c03bc35d0829019e01a80678012019e0108067801e019e4f1806780ae019e21b8067940e019e4ee80679352019e4f28067880e019e20c80678f92019e1738067819e019e033807680e7049c0394077824e081202bc00f00af278c02bc05700ef002403bc12700ef13e403bc9e300ef1a3416d4073823201c633189c880af002402bc12700af003c02bc9e300af0b6c02bc7fd00af1a3402bc14f00af00f402bc38f0c69002601a800993520026007800993c600260cd8009880e0026202800993ca0026010800980ae002620e8009886e002620d80098832002620b8009940e00263e4800993a20026173800993ba0026103800982f600261758009801201c60bb807193a601c64e780718682180a02bc03500af26a402bc05b00af003c02bc9e300af066c02bc40700af101402bc07100af0e3c02bc38d00af0e2c02bc43f00af276c02bc84100af018c02bc9d100af015c039c17700e7081c039c17b00e7274c039c92500e70024039c9cf00e71704039c34109f1015e4f28057801e015e4f180578042015e389805780ae0f2a031c9e500c705c4031c16f00c501c6007807193c601c634682da80c70f041d74035812200d601a8063801e018e4f180638322018e093806395fa018e01a8063801e018e4f18063888a0b6a01ac0350121011611a89da806b00d4022c00f008b278c022c403008b101c022c021008b018c022c9d3008b01cc022c04500e3273c038cb1300e3036c038c29700e31f34038c64100e3276c038c0bf00e30afc038c07100ef012c03bc4c900ef1eec03bc9d100ef0e3c03bc4f900ef20d403bc9e500ef18dc03bc60100ef186c4e1407380c601ce01a8073801e01ce4f18073880601ce0108073808a01ce4e78073962601ce3d08073852e01ce4ed8073899201ce0398077930201de4bc8077835a01de2a280778c0201de2f980778cce01de161812080e7274c039c00f00e7278c039c40700e72744039c53300e705b4039c12700e7076c039c4f909a501c64f180718a6601c62108071824e01c627c868c80c700d4031c00f00c7278c031c40300c70084031cb1300c70114031c29700c7276c031c07100c72794031c06300e7036c039c62700e70194039c97900e72604039c34500e7199c039c9d100e7146c15e4063806a018e022806380e2018e007806393c6018e01080639626018e14b806393b6018e20180638f42018e0318073909601ce1a28073939201ce41e89d080e3003c038c9e300e3100c5694063801e018e4f180638042018e4ee8063940e018e21b8063939e018e58980638506018e1cf8063806a018e02280638f42018e203806393ca018e3de80638936018e1e5806382f6018e03c806387ca018e1ec80639622018e37680638436018e1dd80638c36215a02dc9e500b7003c02dc9e300b7008402dc2db00b7033c02dc40700b7266402dc05d00b7079402dc71300b727dc02dc42b00af0f7424e404b80e2278a022c00f008b278c022c403008b101c022c021008b0b6c022ca31008b033c022c07313b900d60488035801e00d64f18035871a00d65898035806a01164e980458096011602b8045880601162038045808a016e0b3805b842e016e06d805b92f2016e07c805b8a8a016e0e3805b81ce1c3202bc00f00af278c02bc38d00af00d402bc9d300af101c02bc9d100af01dc02bc16d00af0eb402bc6f500af134c0ed404b801e012e4f1804b8806012e010804b80c6012e518804b8bca277201ac00f006b278c01acb13006b100c01ac0350097012c02bc94500af059c02bc0db00af24e402bc09100af003c02bc9e300af008402bc38d00af279402bca9d00af101c02bc05b00af05a402bc34d05b5012e007804b93c6012e202804b93a2012e03b804b9032012e1d6804b8212012e37a804b8096015a03bc00f00ef278c03bc40300ef059c03bc92d042d00d6589803480e30afc038c68d00e304341a64063801e018e4f18063880e018e048806393ee190202ec00f00bb278c02ec40700bb008402ec2db00bb1f24041404b801e012e4f1804b875a012e40c804b950a012e52e8adc808b003c022c9e3008b15e4022c3ad008b03e4022c6f5008b1bec2854035801e00d64f18035812200d616d803580b600d64cc8070801f0084007c00f006b0c3c01ac045006b0b7401ac035009729dc025c13913b500d6048803580c600d60108035808a00d616e8035801e00d61878035869a))) (q (q (ReplayFast.packedGroup 6 0x374039c55f00e70d1c039c28300e7187c4ee407180ca1c32036c09100db26f4036c31300db24cc313405d80ca1c32021c5570085015e29c8a8e806b002401ac03500af024402bc07100af017402bc5fd00af0b6c02bc9bd00af032402bc03d00af1db402bc05700db1a14036c9db00db0084036c03b00db2724036c06d00e7189c039c97100e71754039c82700e714942df406d80ca1c3201ac071006b002401ac05d006b17f401ac2db006b26f401ac615006b176c01ac201006b24cc01ac06d006b01cc01ac627006b0e5c01ac827006b100c01ac3ed006901ce0048073813e01ce0c78073939201ce342865280e30174038c2db00e301cc038c09100e30324038c00900e30b6c038c05d00e317f4038c03d00e3015c038c9db00e32834038c03b00e301c44ee4073801201ce4de8073862601ce1a3807389ee01ce14489da80bb0b6c02ec05d00e720dc039c00900e72724039c60b00e70244039c9bd00e70c4c039c93300e72784313405d937a017602e80738c2a01ce2ed80738e5a01ce37a807382ce085a036c83100db0c3c36d405d8012017616d805d937a0176189805d869a01761c6805d80ba01b62fe806d801201b6016806d8d4201b6039806d80da01e61dd80798d9a19aa039c0650e1901b6004806d8c4e01b607b806d831e01b60a685a080bb002402ec5fd00bb274c02ec06d00bb26f402ec2db00bb0c4c02ec38d00bb0d3402ec65700bb0174039c16701b501b64e9806d937a01b616d806d862601b61c6806d869a01b629f806d80ba01b6032870c80bb002402ec62700bb0174036c18f0b41017617d805d81c603da02dc9c900b703f402dc0d70c4d012e0be89d2806b25e401ac0351309010e40a80d0806b09bc23d40219062008623b8978801f1124007c8e306990026048800980420026007800993c600260258009801200d614b89da8013003c004c9e300130b6c004c00f0013002401ac03500870644021c20b00871114021c1490085012e007804b93c6012e004804b806a012e0c8804b832e012e093804b8416012e183804b8616012e4ee804b8096016e222805b8292016e021805b8716276a025c2bf0c05010e0078043806a010e420896a806b024401ac00f006b278c01ac2db006b010c01ac0350097003c025c9e30097100c025c00900972754025c0210097273c025c40700970e84025c7cb0097082c025c34d00970d1c025ca0700970fbc025c9dd0097012c02dc68d00b71d4c02dc41d00b7016c02ec9d100bb1c3402ec12700bb2c4402ec60100bb05a402ec9c700bb20bc02ec94312f5016e0d1805b96221c32021c243006b024401ac009006b008401ac00f006b278c01ac9e5006b183401ac9d3006b273c01ac073006b010c01ac03500b7049c02dc70d00b719ac02dc75300b7193c02dc9dd00b7016c02ec11100bb0a5c4ed405b801e016e4f1805b8042016e16d805b9082289201ac009006b275401ac021006b003c01ac9e3006b264c01ac9d1006b183401ac9d3006b273c01ac073006b0e8401ac7cb006b27f401ac58f006b016c01ac2970069016e010805b801e016e4f1805b80ba016e16d80ba808701cc021c00900872754021c0210087003c021c9e300872794021c99300872744021c61900873244021c60d008732e4021c9d30087100c021c32900872ffc021ce5100870e84021c7cb008733c4021ce4100873784021cc79008720c4021c30b008725ec021c9dd00872534021c05b0087049c021c66b0087198c021c6df00872724021cb730087010c036c14700db0cac036cb5900db08d419d404380b6010e007804393c6010e004804393aa010e10580438806010e185804393ba010e093804393ca010e33180439392010e418804392f6010e306804393a6010e33580438db2010e37b8043840a010e4998043929a010e3d68043849e010e4c9804393a2010e0398043880e010e1d080438f96010e45280438c6a010e16d80439082010e4ed804388ae010e021806d8c7a01b628f806d911a01b639f806d844e01b6298806d87ca01b6015806d8d8a01b603680c080b7003c02dc9e300b7100c02dc00900b7275402dc9e500b7183402dc9d300b7273c02dc83100b725ec02dc94d00b70c2c02dc9dd00b7264c02dc9d100b701cc02dc40700b70e8402dc7cb00b7082c02dc19b00b7016c03cc25700f3072403cca9d00f3276c03cc60300f30b5403cc1e1068101de2e0834080b7003c02dc9e300b7100c02dc83100b725ec02dc7ad00b501ce00480d880df1bb439540678c6e019e31a80678c0204d2004c09100130024033c06700df049c037c06f00e7003c56a406f801e01be57e89e280cf00240c840358392276a004c009006b003c01ac9e3006b100c01ac7ad006b00d4033c12700cf17844bd4035833600d60bc8035801200d6007803593c600d620180358f5a00d62038035804200d60338035935200d601a89e480cf295c0044057917a18d201ac97b006b20c401ac03500af05dc02bc06f00af05c402bc9d300af03e402bc9d100af1bb402bc5a30b3100d64188035923600d63dd8035850600d60af803593ba00d641780f880171114005c181089100260488009801600260938009801e00264f1800995fa0026007800993c6002616d8009801e0026004844480170644004c00f0013278c004c4070013) (ReplayFast.packedGroup 6 0x364049c9cf01270eb4049c72d01271754049c6f10127189c049c0fd0127024c051c9d301470064051c83901470324051c03d0147028c05bc38d016f2ac405bc9f70659028e3b680a3871e028e0108444812704ec049c83101270024049c5fd01270244049c67301270734049c58f012725e4049ca8f01270c6c049c31901272774049c977012700f4049c79501271db4049c80d01272a94049c8b5160901b603680938012024e4e780938bfa2b8a036c9d100db020c036c9bf00db0024036c02f00db0244036c0d900db01b4049c72d01270eb4049c5d50127059c049c68b0127189c049c0fd012702dc049c7630127033c049c0d30127276c049c839012700f4049c9730127274c049c63501270abc049c8b7064501b64e8806d810601b64df806d805e01b6048806d875a01b6396806d8baa01b6378806d8c4e01b646c806d906201b6427806d93da260a029c2df050d00be004802f805e014e03287c6806b1eb401ac80712fd00be049802f8df600be4f2802f8dda00be4e9802f801200be048802f81b200be041802f937e00be4e7802f8bfa00be017803585b600d60648035819e00d601e803582a600d63b680358c7e00d61c780358d4600d6350803590ea00d60368035951e00d62388035902a00d622280358d8600d658a876a805f273c017c009005f035c017c02f006b0e3c01ac38b006b0e3401ac9db006b21043b6402f81ae00be4e7802f801200be2fe802f812600be37d802f93ca00be376802f93a600be048802f81b200be041802f937e00be01a802f819200be067802f814600be01780538c4e014e07e80538e96014e070805381b6014e1fa805387f6014e02983a281b711e43e840d78126035e37680d793a6035e04880d79072035e07e80a38106028e4df80a38baa0b3a049c0090127024c051c0650f8d024e4e780938012024e04980a3871e028e1c580a3871a028e3b680a393b6028e16d88408127020c049c9bf0127273c049c009012717f4049c9d101270244049c0d90127035c049c0a30127274c049c0db01271084049c2db01270324049c0cf012700f4049c153012702dc049c76d0127189c049c0ff0127187c049c70101272774049c09301bb10041cb4093812603764d089da81b7020c06dc9bf01b7274406dc09101b7036406dc2db01b7033c06dc44f01b702dc06dc62701b7209c54740a393a2028e37a80a38122028e06c80a3950a028e06d80a38146037606e80e785a6039e203844e81b71bcc06dca8501b71bd406dc08301b726fc06dc29d01b703ec06dc5d501b712cc06dc63b01fd035e04180d7937e035e4e880d78122035e06b80db93a6036e55480db8966036e2ea80db9626189a05bc0b701b702ac06dc9eb01b70bfc38a40d78106035e4df80d7939e035e00480d78bfa035e4e880d78122035e06c80d7950a035e06d80d793ba035e16d80d78192035e06780d78d1a035e05b80d78156035e58a80d785fe035e4e480d78c4e035e06b8a4481bb23ac17340db95d6213a06cc08301b326fc06cc00901b3036406dc2dd01b71fd406dc7f301b7276c06dc38b01b71a2c06dc81f01b7063c06dc4030f1d036604180d98bb6036600480d9805a03664df80d981b2036e3d080db8e22036e39680db8d16036e35080db8122036e0bc80db8cd6036e3d880db8476036e23880db951e036e4c280db822a036e0ce80db8f5a036e11a80db8586036e4e480db8232036e09280db93b6036e07980db9356036e281894081b3020c06cc5db01b326fc06cc2010a51035e366866a81a3089c4ed40cb9062032e41180cb904e032e35c89dc818b0e5c3e840c18aa6030615680c185520bb2041c08301830e3c060c0090183273c060c0c1018b278c062c553018b26e4062c2dd018b2c4c062ca07018b2774062c7bf0f8d03064e780c18012030604180c1871e03061c580c1871a03064ed80c18eda030616d88408133215404cc7170133324c04cc3c5013318642144089825e2852041c0090107273c041c5fd01070224041c9b9010726a4041c9e301072b54041c9e501070b6c041c4070107111c041ca9d01071f24041c68d01072744041c2e701071074041c08301332a1404cc67301331b1404cc6a1013300b447440838106274a044c9cf01130024044c08901332c4c04cca510133276c04cc8bf01330264060ca0701832774060c7bf0f8d02ee4e480bb89ce0e1a04cc2dd01330b6c2a94089939e0226004808993c60226518808993ba022658980898f7e1f1a041c009010717f4041ca0701072774041c6630107187c041c7c701072724041c06501071d4c041c09f0107090c041caf90e5101ee16c834880f339040a3407384fa01ce5f88890806b00d44e7407187020baa036c7ad00db11544c04035801200d62fe803480bb22844f1403580ba00d63868035806a01b64f1806d80da01c62718071939201c63eb80719176154a02ec9bd00bb024402ec05d00e32c4c313406d801201b64de806d862601b60368071812201c632b80718c4e01c603880738e5a01ce03980798cde01e62d780798a8a01e635080798d9e2612039c00900e71b34039c6d300e71a84039c5b1130901c600480718b5201c62d280718b5601c633780718d4201c636c898480db26f4036c31300db274c036c09100db01b4038c07100e703fc039c0e300e7)) (q (ReplayFast.packedGroup 6 0x486283812186ee0486128812185d2048639f8774822f03e408bc9a9022f279408bc9b9022f0b6c08bc68d022f106c08bc9d1022f274c08bca85022f107408bc115022f042408bc02f022f273408bc121022f045c091c82d024713cc091c095024727f4091c9cf02471c34091c58f0681045e4e9811793a2045e0178117939a045e07d8117939e045e2da811791b6045e2be811793fa045a090c0f9024326a4090c9e5024326e4090c68d0243106c090c9d102432a14090c41d02430454090c02f02432734090c11f024314c4090c0fb02431b14090c4f3024302544fe411f939a047e416811f8a3213ca07bc9d301ef03dc08fc115023f03e408fc9b9023f26a408fc9e5023f2a7408fc3eb023f273c08fc70d023f199c08fc2d1023f194408fc0dd023f100c08fc0f9023f26fc08fc9a9023f279408fc02f023f273408fc407023f25ec08fc7ad023f1b7c08fc0e3023f16dc08fc5d1023f1a6c08fc2db023f266454c4115824e1c32084c4030213274c084c02f02132734084c81d0213253c4bd40f793a603de08480f7939e03de08a80f7880603de07c80f7935203de4f280f7937203de16d80f78d1a03de01780f7939a03de4df80f7937a03de08f80f7950a03de06f80f792f603de07b81218c021c3208fc831023f20bc08fc9dd023f157408fc3b511d9045e1bb80ce822b049c386410f939a043e40e85d6821303e4084c9bd021326fc084c9a902132794084c9b9021300bc084c9cd0213101c084c40502130194084c109021f273c087c4eb021f138c087c9dd021f1574087c88b021f0b6c087c9c9021f0464087c283021f2a74087c6cb021f1a34087c2e7021f2ad4087c3b5021f004c087c26b0049042647681099486277207dc83101f7209c07dc82f01f723344ee40f9880603e606e897881ef107407bc41b01ef094407bc9d101ef1b7407bc95d13f903d655683fa81bb00bc06ec9cd01bb20bc06ec0dd13b903ce3d180f3809204da06ec28301b903a606c80e9845e187a073c9cd01cf0924073c27501cf142452640e38586038e4e680e39396038e2da80e3853e038e36f80e383a6038e4e980e3877a038e35e80e392be038e4b080e3885e038e21880e38cba038e0ef858c81c320b440d40279392009e01c80278026009a06ec02f01bb273406ec2db1319036e16d898c81b3273c06cc4eb0ccd035e41780d793ba035e141898c81a310fc068c40301a30e34068c38b01a3276c068c6170379031669d852680df00bc037c9cd00df174403740c1837e274205bc2dd016f0b6c05bc2d7038902b63808620814300f4050c5670191024e08d815881071bd40a24075831a1c0a036cc2100db1d1460440438142088a01ac6f5006b07a4395402f810600be4df802f801200be017803593c600d604980358f4200d60368035812200d605b803582ce00d638880358ab200d625f8035875a00d62b980358ad600d6263803580ea00d62618035883a00d6353803591e600d602180358d4200d60568035806a030631580c1926e030643689da815b1e64056c5130a71010e0048043805e010e4f180438106010e4df80438126010e4e780438122010e05b8043898e010e036804382ce010e2b98043875a010e25f80438ab2010e38880438f42010e09380438c16010e2fc8043818a010e06080439392010e01180438e1e010e01c80439496010e3cc8043930a010e0ce8043808602b64ee80ad858602b6056854c818b02dc062c9cf018b0024062c60b018b049c062c093018b00bc062c083018b26fc062c711018b0244062c433018b2774062c3c9018b21b44ed40b7801202de01780b793c602de4e780b7812202de03680b7810602de4df80b7812602de3d080b78dd202de10180b78bfa02de4ed80b7816e031645a80c5818a03464e980d1801203462fe80d18122034643a80d1930a034633580d18f5a034616180d1901e034632580d18efa034631580d183b2034601e80d18d42034607180d1805a03462b687fc818b00bc062c9e3018b0024062c083018b01b4062c9cf018b17f4062c091018b26fc062c0b7018b22d4062c203064501b6068806d93b601b64e8806d818a01b6004806d805e01b64f1806d939e01b6048806d810601b64df806d812601b63d0806d80da035e45a80d79152035e06b80d981b2036e4ee80db8502036e1d980db8636036e50e87c681b3213c06cc67501b31eb406cc96d13a5035e06280d78122035e04180d78f6211c2068c02f01a3020c068c9bf0dd1031600480c58bfa273a05bc9e3016f26fc05bc5eb016f2c6405bc635016f070439640a38ef2028e068877681270024049c02f0127278c049c083012726fc049c6e901270244049c9db0127273c049c5fd0127024c051c9dd01470a04051c06d01472014051c3b3018901b62f5806d874a01b2049c0090127020c049c9bf0127273c049c7c701272c4c3df406d908a01b616e80c8805f020c017c9bf005f0024017c0d9005f00bc036c06d01271cb4049c3ad01271a2c049c93301270024049c68b0127059c049c08301271754049c091012726fc049c627012703f4049c831012704ec049c97901272614049c11501270c64049c9c9012725dc049c883012700f4049c1ad13b501b6004806d80da024e03287c680db01b4049c083012726fc049c009012700bc049c0910127) (q (ReplayFast.packedGroup 6 0x83c03acc8700eb217c03ac86300eb324403acc8300eb0f1403ac98900e9028614480a185ae03ca043c0870141037617380dd956a037206fc8b901bf273c06fc4db0add03760bd89de81af278c06bc90901af1f7433640d18562051a066c83f13c503061418a1481571e44055c413077d02862af8a9881071424545407780ee273203dc5df00f7225c03dc37100f7309403dc3d100f7321403dc85f00f721f403dc4cd00f72fc403dcc0700f7308403dc20f00f7320403dc85500f721ec03dc27d00f734dc03dc04100f7322403dc86500f721fc03dc88700f7006c03dc88100f71f9403dcd3b00f7222403dc0c500f7000403dc23d00f7181c03dcac90cf501de2be819e803f1804462401d803e007600e86b680df280c0cb40638506277201ac337139d009600980258e820672009c2db0027004c012c02515f9004e012801380261c32012c025006b03e401ac9bf006b26a401ac9e5006b26e401ac02f006b273401ac407006b049c01ac03500c71744031c71900c70374031c2db00c7018c037c32100df0c74037c71300df183c037c96300df2664037c8e900df0284037c69100df1b14037c41d00df1a34037c38f00df0e34037c76d139d018e16d8063939a018e2038063880a018e1a48063851a018e14180638512018e4ed806380c601be0378077812e01de15989c880df2c444e7406393ba018e14680638306018e0bc806382da018e0ba806382ee018e067806383fe018e0898063883a018e17380638a0e018e1bb8063800a018e17480638e5e018e3ba8063939e018e33080d8806b009401ac0f9006b26fc01ac9a9006b279401ac9b9006b00bc01ac407006b101401ac2db006b270401ac063006b1c4c01ac06f006b05d401ac3c1006b0bac01ac461006b00d424b406f8e2601be16d806f80ce01be4e7806f862e01be4ee806f850601be1a7806f906201be46d8b1080cf049c033c09514e1018e0128063824e018e0bb8063810e018e0cd80638bfa273a012c02500c70e3c031c38d00c70e2c031c9db00c7018c033c9cf00cf1d0c033c9c900cf019c037cb11012d019e57e802480c7273c031c17900c7060c031c02500c7018c033c9d100cf274c033c6ed00cf10fc033c58f00cf0e2c033c9db00cf0e34033c38f00cf185c033c07715f9018e0128063886a018e21f80638806018e07c80639352018e0178063939a018e2038063880a018e033806380c601be3d6806f81ae25ea033c06700df01ec037c40300df03e4037c02500df0e34037c43500df10fc037c38f00df274c037c9a900df2794037c02f00df2734037c40700df020c037c28300df0f74037c9dd00df20bc037c0df00df01bc055c0ab01830304066c4e9019b147c066cafd019b1a3c30440c193ca03060d980c191c2030618e84948157020c055c0f9015726f4055c02501570f74055c3e70157019c055c07b015710fc055c9bf015726a4055c9e50157101c055c35b015706bc055c71301572384055c0f5015704b422f408380ce020e0128083887e020e07c80839352020e4f28083937e020e2038083810602ae1ad80ab83ca06ba041c0f9010726a4041c9e5010726fc041c9d3010701ec041c067010701bc041c025010710d4041c43f0107101c041c083015706cc055c34901572a84055c0cf01570c7430740838386020e05581e480df00bc037c9cd00df1744037c08300df0304037c21700dd019e07c8067804a019e1c680678716019e4ed8067887e019e1c780679352019e4df806793ca019e2038067880a019e068806793ba019e14180678d96019e4e7806791c2019e3a1806780ce03364e480cd8992033601e80cd812e0332068c40301a3034407bc02f01ef273407bc82f01ef1eb44bd40d1805e03464e680d181f2034601280d1886a03464d480d193ca034607b80d18ba2034606881098106126a07bc0f901ef009407bc43501ef10fc07bc9a901ef279407bc40701ef034407bc49d01ef0c8407bc31d01ef183c4b140d181f2034601280d1871603464ed80d1871a03461c780d1935203464f280d1880a03461e080d1826603464e780d18e86034631e80d19392034604b8b1080f703e403dc9a900f7279403dc02500f710d403dc3df00f701ec068c49501a3101c068c71301a323ac068c02501a310fc068c9d301a300bc068c9cd01a303ec068407b81f201ee4df807b87de01ee21f807b935201ee4f2807b871601ee4ed807b871a01ee1c7807b805e01ee4e6807b880e01ee26e807b8ba201ee1a4807b8c2e01ee57e807b8e2601ee093807b933201ee3b689ce804b0b6c012c0f7002703e4009c9b900271a34009c9bd002726a4009c9e500272704009c065002726fc009ca9d002700bc009c9cd0027101c009c4050027273c009c4eb0027138c009c9dd00272724009c28300272334009c6cb00272ad4009c07b002709ac009c2e700270eac009c2eb00270464009c013004903de07c80f7880603de4dc80f7935203de4f280f7937e03de4e980f7937a03de01780f7939a03de08480f7822a03de07b811785b6045e3468117883a045e20d8117950a045e08b81218ba2048606e812180f60486146812185060486144812193ba04864ed812181be04860908123954a2712090c9dd02430484091c84b139104864ee812193a2048604b81218d1e04864fe81218336) (ReplayFast.packedGroup 6 0x287438641898dd20626401818985ba233a052c167014b004c052c9e3014b02940c4c9db03130dfc0c4c0971391029603f80a5805e02964e680a58c3e02964ee80a5830e029623b80a582da029605281898baa236a0c3c167030f01fc0c3c013030f061c0c441ad93c606b64dc8978831300bc0c4c9cd0313187c0c4c9dd0313278c0c4c7070313276c0c4c9b9031305b44bc4187805e061e4e6818793c6061e0a08187830e062604b818993920626271870c830f278c0c3c9b9030f02dc064414190760506469870c8217233c085c18713b90096403802593a2009620f802588420096542802593a6009622a802593ca009622d802588ba009655a80258b8a0092052c2d703f901ae03582e680ff273c03fc07f014b004c49a407f841201fe0d6807f82ce01fe345807f93c601fe4dc807f80fe02960d780b680ff273c03fc5ff00ff272403fc60100ff17cc03fc12700ff278c03fc9b900ff00bc03fc9cd00ff273c03fc98500ff25e403fc07f014b0294085c69302171a7c085c7d70217233c085c9dd02170364085c2c302170bb4085c5c102170ad4085c189021713a4085c5d1062d02964f180a59372029601780a5939a02961c780a58a06029645f80a5858602964a180a593b6029606c80a58cce02964f280a593d2029622b80a593ba029603280a580fa02961dd80a5806e029614080a5843a0296052810b87fa042e261810b849a042e25a810b85fa042e1e0810b9002042e08580dc80ff09bc03fc9e300ff26e403fc02f00ff273403fc2dd00ff03bc03fc69300ff0ab403fc80300ff07e403fc50300ff193403fc9db00ff0b0c03fc94300ff274c03fc9e900ff036403fc66700ff279403fc49b00ff155c03fc07f028301940a0c07d028305040d9c699014906b60d681b393c606ce45d859c835f00bc0d7c9cd035f20bc0d7c98d035f0a0c4ee41ad93c606b64dc81ad939e06b616e81ad8bfe06b64e481ad8fae06b60d681af8fa6025a0d6c021035b0fcc1a340ff88860a52029c1ed00a707a402940fd80ca03f607f80fd81fa06b618d84f080870c640214111805a1a82029c9cf00a700bc029c20b00a706b4029c9d300a724cc029c66b00a7193c029c02f00a72754029c1ad00a7274c029c6f700a71c34029c16700a70024029c9d100a7016c029c9e300a719cc029c6a100a70254029c02d00a716bc029c1a300a7189c029c0fd00a71344029c05302232724088c4a102231484088c52d022304440d7c2e9035f276c0d7ca39035f1d8c0d7c41d06ed014e02987d480b700bc02dc9d500b706b402dc00900b7274402dc9d300b719cc02dc6a100b7025402dc02d00b7068c02dc1f500b70c8c02dc70d00b724cc02dc8b500b7223402dc4a300b716bc02d41ad801206b62fe89ce83570a840d5c2a50739048669b812083471bb457f41a183261f420cfc1c9139d021e04e80868327209c4bc418f9062063e1848978831b17f400441898ac2062616e8189812a2a6a043c5d5010d06164d388b0819b0b6c06640f981f2279205ec0bd13c5060e150828482fb09240dd40818102278a077c2dd01dd05660c18008829f242c00440db829e0d3a023c159008f011c06dc82f01b7277406dc9b501b70a0c06dc0db02fb05b448b4159808e0566417815993ba056616e815985062632023c9b5008f2734023c009008f05f4023c02f008f0604023c9d3008f0844023c7cb008f25e4023c985008f1da4023c947008f2364023c9e5008f17c4023c04702b31a840acc09502b305640c2c30f0c4d060e49f89ce830300bc0c0ca67001105f64e6817d801205f6297817d8a8a02420b6c27f02db0b5c4c64169939e05a627181698bf61c320b0c02f02c327340b0c5d102bf02dc064415d8a9e05762aa85ba82b70b8c23d415980ca14ba0a9c7cb02a707a4405402d8a2e00b2091c9cd0247209c514402d805a2732047c2dd0d2501b642f806d90c601b6649806d990201b630c806d80da083a027c041009f178c027c359009f0744027cc25009f0f44027cc8b009f2204027c7e5009f301c027cc21009f083c027cc87009f21a4027c87f009f221c027c8c1009f0264027cc81009f21ec027c863009f09f4027c87d009f1334027cd37009f2264027c121009f013c047c2390245014e047805281330d6404cc93b0131053e3d58712829b0a240a6c283029b276c0a6ca2713b90386070814d849e14c20a4c9cd029320bc0a4c97b029318a40a4c6df01b1051616a8ae080d701ac0ad404783ea011a0a0c19b028306440a0c175028310341e0413f8d2a158a09dc9b90a3904e60da89dc82071e44081c1eb0207161465d40739a8201ce00d807390d601ce3f2807386e201ce0818073991201ce432807390fe01ce4438073918201ce612807387a201ce642807390be01ce43e8073899a01ce0628073800201ce1768073873a01ce03980f2826f0c7409bc2f9069504d63ec81358fce265a099c4b113c901ee30c807b97fe01ea097c02318f104b63f58738824734e4091cd310247353c2f641219a9a04866a58121960e34c208bc9550b31045617e847a822700bc56740898506022203ec3b300f90426275877481f30c7424c40f7830a34a207ac179033103ce4ed80f39a8203ce3a88a7c80eb214403ac89700eb0dc403acc2500eb0f4403acbf100eb301c03acc2100eb))))) (q (q (q (ReplayFast.packedGroup 6 0x10e0d989e480330064021c0090087273c021c5fd0087010c022c985008b1ec4048404380860116017804593aa01164d3804593ca01160298210808700bc021c9d500870024021c9cf008717f4021c2110087014c021c70d00872794021c24300871d4c021c9dd0087281c16d4019805e00664ea8019801200664e780198bfa006601680198d4200660de801993a600660d7801980a6006600c804393ca010e4f180439502010e49980438e1a010e0218045862601163a9804593ba0116022804b867e012e3b8804b9392012e2d9804b813e012e565804b815a25e2022c313008b0a0c1cf4043939e010e00480438bfa010e01680438d42010e0de8043835e010e017804393aa010e4e980438032010e4f1804380a6010e4f280439502010e0f1804393a2010e33b80438086011657e80568087273c021c009008717f4021c10700871c34021c02d00871a84021c1bd008706bc021c02f00872754021c9d300870064021c9e30087014c021c9e500872a04021c04b00870cfc021c9c90087027c021c0cb00870684021c0fd00870674021c7010087052c021c0430089041e017820a81972a3c065c40701971c04065405793c6015e1a9805780ae041a0dec6d90cd506be017821082c300bc0b0c9d502c326dc02d413f934e28c2096c40300a1033616d80fa810303044ee4047805e011e4e68047808e02063ff89c8808f273c023c04701030094040c9e3010326e4040c081019b146c066c9d1019b1c6c066c0cd025b025c0b040cd93a603364f180cd907603364fc80cd824e03362f980cd8c0203364fe80cd840603362c782ec80bb273402ec50f00bb20bc02ec12d00b902060238081804a1ea2023c047139d01764e6805d905e01762728996808f278c023c04700bb26e402ec08100bb06bc02e408193c602064dc80b680bb261402ec8d90149011e4f2804793a2011e02e8047808e02060d7808193c602064808081804a02060178081939a02062ea80819372020604080cd8d3e03364ed80cd871e0a3a02ec9e300bb274402ec90100bb26e4066404793ca011e38d804793c6011e4dc8047808e01764e8805d920201762a8805d93ca01764f1805d805e01764e6805d8baa0176023805d93a20176480805d8996017638d805d9372017602e813f827e06f60de81c385da070e08581c3842a17ba023c9b9008f011c0e1c9850387236405241c19812070630c8744837f06fc0e0c9e5038307b410840c3939e030e2f986f681570104055c8510157225c055c09b01570d64055c1d101573094055c3d10157322c055c0c301573024055cc210157083c055cc87015721a4055c87f0157221c055c5e301572204055c7e501571c0c055c3c50157320c055c863015721f4055c4cd015734ec055c88901570314055c099015702ac0e0c0c303831c0c0e0c3c503830f540e0c3c703831864649408b8652022e6f0808a837f27940dfc1ed037f009410b41bd936a06f6023897882070da4081c74502071c0c081c3c502070f5408141bb83e602920a7c67301e9016e02d814e83032364108405b8012016e343805b8b66016a0a7c009029f25e40a7c985029f053c0c0c7ad030306040ddc9dd0377008c36441818c3e016e4e6805b8012016e343805b8302016e048805b80b606ee2a281bb837602960528216837723644c241b782ce17da0d9c053042106b6264876c8313085c052c025042101fe4188b08804b00944e7404b8cfe012a034c2c700d310642274025814a009603f8025804a01a64dc806993c601a657e8ad4804b01fc012c02f004b2734012c0a5004b059c012c02500d301a4089c4f90227187c089c9dd02272b54089c70702271c34089c8df11a501a6017806980d206ca06ac6170c6901a64e680698c3e01a64ee8069828201a603480d5822603560c480d585b60322034c2db00d30a0c55c4025804a01a603f8069805e01a64e680698c3e01a64ee806982ce01a64f18069836e01a61418069837601a64e4806981aa01a603481ad8e0e06b655c80b680d3059c034c02500d3278c034c20900d301fc034c069035b00bc0d6c9cd035b187c0d6c9dd035b06ec0d6c9c9035b03540d6c9db035b0fa40d6c39b05ad035603f883a80d300bc034c9cd00d306dc034c1bb00d32724034c9e300d31c34034c83b00d300bc034c9cd00d3278c034c61f00d32774034c28300d306ec034c9c900d304f4034c1bd00d31624034c1bf00d31c1c034c9db00d31f6c034c831035900ae4e4802b812e00ae16b802b805601a603480d4837f03ac0dfc6ab037f2ae40dfc9db037f27440dfc0cd037f1ac44b941bd837606f64e481bd812e06f60a081608377138c38641b7822611c20dac38504550626048818883672bf456a418794361c22012c07f004b061c012c02503670b6c0d9c10b0e19009603f8025804a1c320c4c69711b500964df8025830e0096052802580fe00961048025805e00964e680258c3e00962ea802589c600964ee80258b1200964e4802595fa00964788025816e0096012844e830f061c0c4c07f031309b40c4c02f031327340c4c61f031327740c4c18903670c240d9c9db03671f6c38641879372278a052c187014b01fc052c013014b278c052c02f014b11dc052c475014b26e4052c9cd014b187c052c9dd014b02940d9c1890367276c0d9c2810367) (ReplayFast.packedGroup 6 0x1bb4025c807009500963968025804a12ca025c0f900972794025c0130097278c025c1370097021c025c04b01df02dc1a3404b8146012e182804b809603be06780ef866603be077875881f3279407cc6f501f3028c07cc01301f3278c07cc28901f3276c07cc2e101f3107407cc75d01f3291c07cc0f902270cd4089c33902270c84089c3d70227183c089c0cf022711ec089c40f009501ae0e2806b83fe01ae012872c80971bd4025c8e100972744025c8070097012c035409d939e02762fe820080b707ac2b740138026016e16d805b8276016e04e805b939e016e49a805b8226016e02d8145807a032202dc9cf00b704ec02dc01300b724d402dc20100b7277402dc63500b71c3402dc05b028b075c55e405b871e016e45f805a813b02740a2c127028b025c0a2c9c9028b273c0a2c1d70e19027615a809d812e02764e4809d813a051609d814585b6051600981458576051615e8145856605160c481458dea05163968145838a051657e8145828a0b0e02d82c3889e0b0e08682c381aa0b0e30782c393b60b0e09582968567004c159c3ad056712cc159c2f5056707140a2c13b028b0b6c0a2cafd028b051415942bd82760af64dc82bd80b60af64e782bd871e0af61c582bd8e86276a15dc097057708bc4e442b5812e0ad64e482b58bfe273a159c9db0567035402d42af89ea0abe10489da8277004c09dc13b055f0b6c157c0a3055f13b4157c2151391035645f80d484af075c12bc9c904af025c12bc11b04ad045e4e981178296045a156c1ed01490aa60cc82a9832e0aa650182a9842a272214fc1d71391040e0c184da80df1984037c6df03f1015e07a805782f201ba029c05700a7040c02941138226014a091c60500a500260048122819b0334029429d819a014a055c057015501ee029807b80ae01ea0e0c05703810176004805c82830504029409980ae02620b4c16900a505b60b68052829300240a4415d8012057201ac03500a501b602b806c82a7054c029404f80ae013a0c9c19300a504d6004813481c3038402940838106014a03ec07d00a50a661f1805281cf0024073411f8012047a074c0e900a5036606c805281f703ec0294077801201da087c009021d038e00480e280eb015c03a4087810e014a149c47300a50a3e2b980528517015c3a2428780ae0d62142c057112d09ee1f0805284df1794029426b80120c5a133c0090c510976232805284af0ffc02942518012102a0bec17d00a502d600480b4849b002451442438afe014a11fca8700a508f65648052847700242ee42398012293211bc00909e508d6522805284631614029422f93c2014a115c7ff00a5089e1988052844700243c4421b801213fa026c0570099085e4688052842b1ffc02942098fb6014a103c57d00a50816004863284071c7c02942018c3e014a0ffc57300a507f62ca805283f70e5402941f9801216da0faca6300a507ae275805283cb20b402941e3902e014a0f0c82500a5077e40e805283b720bc02941d9904e014a0ebc4e300a5074e2e7805283a3146402941cd8a56014a0e4ca6900a5071e2e98052838b175402941c38b4e014a0dec5d100a506ce5328052835f144402941a18a12014a0cec51500a506362c0805282c315ec02941598b26014a0abc59f00a5052e2c18052827f00242de412d801216d2084c00909e5041e413805281ff1b5407fc6dd0d8903f602980fd925e03f606680fd92f603f654080fd93ca03f605280fd80a603f616d80fd871e03f606680fd8d1a03f624580fd81fe03f645580fd916e03f207fc05301ff0b6c07fc9db01ff0a2407fc14501ff055c07fc7ff01ff272407fc03b01ff237c07fc24b01ff277407fc227021103f602d80fd8c1a03f632689d281270e34049c0390127187404940cb80a6032e03280cb89d60b12049c1670125009601280cb8dda032e37d80cb93a6032e3d489e4815b05c40cb40a380a6028e2bc80a380a6028e05180ad8ba20802051c053014700942bc409f8732276a048c0090123014c048c0950123183c048c6250b6d016e0098ad480af00245c5405380122732028c87b00a31c0c028c85500a30f14641402f8ef200ba025c6fb102901160f180a480870b7407f402f8ebe00be05189b280331e6c00cc4e1003317641794009805e00264ea8009939e002602180098012006602d801993c6006616d8019831a006600c804582161c32004c0450013010c004c02f00132754004c9cf00130024025c1b300971a1c025c9e50097042c025c9a30d650116022804b92f6012e028804b93ca012e025805393c6014e09f805393ba014e4e78053831a014e38680539062014e3df89ce80a300bc028c9d500a3014c052404b805e012e4ea804b9346012e4f2804b80a60e82022c02f008b2754022ca81008b2794022c0530741010e017804393aa010e0218045934e01164f2804580a6029200cc019008b00bc0284043805e010e00c804393aa010e0b080438416010e10880438012010e02180458f5a011646c80458ed20116028804593a20116022804b8096015e0b380578d92015e4d5805793ba015e4ed8057954a108a025c1610097278c025c02f0097006409640458d160022021c84f00872614021c9dd008720c4021c82700870564021c0910c4d0066017801993aa006600c804393c6010e02d80439346)) (q (ReplayFast.packedGroup 6 0x6f60de820a84271fbc109c7e104270a44109c20704e507360108212835f274c0d7c64f035f2534370414183d605060ed812c813b050404ec021013b183404e4141828206be0108678828327940a0c081028305040d7c025035f2a040d7c12312f505064e781418bfa05063868141939e0506035814193b605064e781418bfa0506040814192e6050606581418c2e18d207ec9a50049035e065863e8193301c613403f93b600fe01f839a813b274c04ec081013b0274064c38f0193273c064c5fd0193032406bc02301af111406bc22301af22fc06bc8b501af276c06bc30d051d032604e80c9939e03262fe80c993a6032606480d79152035e45a832281930094064c9cf0193278c07e409d93a6027604e80c9810203264e780c98bfa032606b80c98282032611a80c98d4203264e480c9929203220a0c9cf028317f40a0c081028319ac0a0c6d9028303ec4bd40d7939e035e4f180d78102035e01180d7888a035e55880d78716035e4ed80d78c2e1db204ec9d3013b020404ec123013b035c04ec09d13c9035e4d1889c813b027406bc9d101af07b4052409d810202764e7809d8bfa02764e9809d8ce60276350809d82820322040c09d010302044e7409d85b6027616e809d855a027614a809d93ca0276010809d8c1a274a040c081013b19cc04ec9d1013b0b6c04ec2dd013b0ab404ec2b3013b0a5404ec9e5013b07b4052408185b6020616e8081855a020615980818bfa02063368081883a020614a808193ca02062f580818d4202060d78081839a020616b808193b6020615a808185d2020606b808193a202060f6808191d6020604e8080856b054c052404b8f6e012a159c02113a90ab616d82ad93c60ab645f82ad93b60b5a147c06b0b7109ce41881f881930254064c02d019109be444826f918209be5838d38846707b4052422d8a3e08b62648636826b04d4116c7d7139107f614f813e819b1a2c066c1fd0fbd009601280cd93c603360668978843f256c10fc98913a1069e04a81a78fa61c320c9c0670e19023e116821e804b09bc012c9dd004b0854012c9c9004b023c012c38f004b22fc012408f84de023e4ee808f8326023e141808f92f2023e418808f819a023e047834682d305a44e4407783d601da017c8bf005f276c017c2d7005f22fc017c9db005f08cc017c167005f273c017c1a7005f00bc127c03d049f00ec127c9ef0c7d092e4e7824b83d6037a017c38f005f22a4017c9cf005f0854017c9c9005f011c017c9dd005f0804017c0d9005f076c017c1eb005f00bc26d4047917e011a119c02113a907c60f8863e83c307ac0f0c1e1025908be16d80ce84470e3c111c8a9044722ac111c9db041b278c106c2d5088906e638681b9917e06e60eb81b9939206e60f581b993ba06e61c78024832b075c0cac9c9032b07ac0cac9dd032b01940cac8bf032b276c0cac097032b1d3c0cac125032b08740cac8bb032b0a040cac38f032b080c0cac3fd032b09cc0cac1b9032907fe0ed81ff841a09ba065c1a70197278c065c0cd0197069c065c9e3019707c4065c1ff01970e3c065cad5019703f45474071939201c64f18071819601c616f8071823201c210bc9c9042f046434e420d950225ea0ffc01313a907c60d381f193c607c620181f1834e07c64f181f1871e07c622282da805f0b9401741c593ca071616b81c58512071652881c586a207164d681c590860ae20d3c8bf034f188c0d3c38f034f276c0d3c2d7034f1c340d3c201034f05040d3c1d7034f27740d3c39b1391065645f819593b606560eb8195939206560f5819593ba065610e8195807606560658195832a15c20c7c9cf031f075c38641118ce604420bfc16502ff07c4106415f83be057e0a581f8828b077c127413b834204ee0e8817e8097124c025c427009502ce05989b082273754089c31f1ba503e619480f9908e2792068c0d113c903be0ec822281db2ad43d740a38c36028e52780a38192028e16d80a2816f32e405bcc31016f0e7405bc9d3016f08c405bc09b016f0a2c05bc9cf016f2b0405bc703016f0f1405bc3d5016f1e4405bc04d016f0fc405bc5c7016f1d4405bc2ed016f08cc2c5404b81da012a051c2dd01470b5c051c1a713b5021e032808783ae021e0f580879392021e4ee8087850619c2035c1eb00d72774035c4f500d70ecc104402593b6009610e80258076009613f802585ae092a010c9cf00430084012c22f004b2724012c013004b278c012c9b9004b025c012cb1500490086009802193c600864dc8021802600864f18021804201ae4e9806b80d6021e0e28087851e021e2c88087943e021e4f28087855a2742035c06b010f273c043c021010f274c043c0a3010f0854043c9c9010f025c043c013010f278c043c0eb010f276c043c8bf010f0094043c0b7010f0b84043c03d010f1704043c64f010f199c043c1eb010f2774043c283010f063c1a34021842a00864e48021812e0086009802193c600860108087824e021e41d80258146057a010c0970043004c010c9e300430644010c0250043085c010c26f00430084043c9dd010f02dc043c283068d009601280878e4a066a035c0a300d70854035c9c900d713b405b404b959a118a023c38f013d00960258025875a00960098025808e0092025c0250097004c025c9e3009701ac025c6fb0097) (q (ReplayFast.packedGroup 6 0xd64f88035805e00d62018035926a00d63e5803585b600d606a80358c6a00d6274803595fa00d64ed803584be00d6227803588ae00d60d8803580aa00d64e4803593a200d617c80358c2600d630d8035838a00d601a82ec807b004c01ec021007b007c01ec505007b27c401ec02f007b100c01ec935007b0b6c01ec26d007b18d401ecafd007b065401ec055089d007e009801f8806007e49a801f8026007e010801f803e00f64f8803d838e00f6383803d93b600f63f18296803f004c00fc403003f00f400fc19d003f272400fc01f007f2a3401fc707007f1cec01fc4f9007f1c1c01fc1b9007f080401fc03f13b900f600f803d802600f616d803d880600f607d803d821200f6035803d93b600f649a80d4803f00844f840138026007e00f803d93a600f60fd803d8c1a279200fc025003f26dc00fc01f007b00f4049c2db0127185c049c9db01270a24049cab901272afc049c12f13b9007e009801f93aa007e16d801f826e007e07b801f804a007e0fd801f9242007e4f2801f853a007e306801f92f6007e4e9801f929a007e00f809382ce024e09880938126050636381418d82050636e81418db205060ae81418cce0506276829e8127186c049c09302d1007e497801f803e18d209bc013026f275409bc1fb037d04be0ed812f81b204be100812f92f604be36f812f80de04be0d9814081ef008407bc9d501ef07ec07bc1bf13a103964e980e5929a03960d780e582ae25ea05ec1e5017b1cdc3e1400d8652003616e800d879a00360b9800d825e0036072800d803600360c3800d97fe0036040800d80420036201800d881a00364ea800d99e200364f1800d9c7e0036057800d82fe00364e8800d9922003630c800d817a00361b6800d833600360b5800d9862003635a800d99120036432800d887600363f2800d92060036052800d837600364e9800d99720036118800d95820036125800d90fe0036428800d984a00364ee800d9ade0036443800d850a00361e8800d86120036141800d87660036137800d97e20036642800d980e003642f800d84c6003643e800d84fa0036266800d8242003669b800d818a00366b3800d80020036449800d933e00366f0800d8316003609b800d8696003616b800d805e0036192800d891e0036248800d93b600366a0800d90a600363a1800d801a03de08e80f7936a03de4e480f7806203de71080f787fa03de06e80f7851603de38180f7878a03de1ea80f78f2203de12080f79ac603de27780f790c203de3da80f786c603de44780f78aca03de13280f787e203de07b82ea833700841054187804227c20b9c02102e727540b9c9f102e70b6c0b9c9e302e702740b9c20b02e724d40b9c26d02e705cc0c3c2cd030f0b040c3c02f030f2aac0c3c195030f00f40c3c55f030f183c0c3419585f223ea0b9c70702e7276c16b417187860292048c25301230914048c27501232794048c947026501de03b8091810602420a1c0210a09045e0eb823a816b07ac05ac25713b902460f580b480d30a3413b4043808601a601089d480870274021c04300d30084034c48700d3274c0a24045939e011604880668087273c021c0450087274c021c14b0087010c034c40300d30084034c9d500d30014034c1df00d3019c034c17100d305bc034c11700d32794034c14300d3106c034c0690d5d045e4e781178086045e2018117808a045e4e981178296045e010811793aa045e0ef811780ce045e0bc8117822e05ce3e580a482870e0c0a1c37b02870bac0a1c9e50287106c0a1c1ed028501160108045808a2752021c0210087010c0b9c29113a5057e2ff815f8ca6057e25d81f08087010c0a24067832e019e0cc8067812a019e5018067853e07e2021c28f00872794021c15f00872774021c0050087010c033c06702e7255c0b9c55f119d02464e78091832e02460cc8091824e02460fe809183861c32033c1e300cf0084033c9d500cf2554033c9cf00cf052c033c0670123065c048c17301231f2c0524067800a019e1238067812e019e14f80908087273c021c28f00872794021c9550087052c021c02100872754021c06700870114021cb0100871b8c021c64f0087191c021c15f00872774021c9e30087140c021c9e50087278c021c2950087010c0cac871119d019e123806784a6019e033819583be08e2033c14b00cf0654033c067033727240cdc1df04090656010819593aa0656147819593ca06564aa8195829606560b981958f960292033c067032b1c340cac095032b066c0cac11b032b019c0cac9cf032b278c0cac005032b0ab40cac6ab032b0654159c03d0c690ab64f182ad8e0e0ab603589da852301144ea41fd812a07f650181fc851f0084057422f936a00920fdc9a3004901e67288079937601e64db8079934e01e20afc02102bf273c0afc25302bf09e40afc1fb02bf0acc0afc15f045f0254117c291045f274c117c077045f2754117c9d3045f253c117c005045f0294117c9f3045f2794117c22f051f268c4c2422f93c608be156822e82bf273c0afc1eb02bf057c14742b380420ace4ea82b384a60ace13c82b383f60ace05282b391b225ea03bc14b00ed0ab60d886ac85230084243428f80420a3e24389d284e72ffc04c407783d601de129807784f201de0fd8077848e01de03b8273836607e211ac40313c5) (ReplayFast.packedGroup 6 0x2e011800b813a002e00f800b8436002e4e4800b81ce002e27a800b85f2002e182800b80fe002e096800b823e002e087800b8106002e368800b86a6002e021843c8013008c004c07d0013097c004c00d00132744004c4490013002c004c23b00131074004c00900930444024c06100930654024c04900c7086c031c01f00c72724031cab500c70644031c13100c70464031c2eb00c71144031c47b00c713d4031c07f00c7043c031c12d00c70a6409d4049801a0126418804988f601260ec804983b6012623e8049869e012614189dc8013008c004c00d00131124004c07d0013049c004c06100130974004c661001301fc004c237001311ec004c0090093076c024c47d0093018c1a74047939e011e0118047926624d2007c061001f029c007c08d001f074c007c161001f008c007c07d001f11ec007c00f008f0b74023c255008f0714023c9db008f2ad4023c4c9008f0884023c151008f2c3c023c0690ead010e55a8043815a0b9a01bc1c7006f041c11b4023846a008e023802393ca008e01180378ff600de45f82668047273c011c2350047276c011c06b0047008c01bc8a903dd008e023802393ca008e11a8023804600de4e88037934604da011c04700472794011c9cf004708d4011c023006f010c01bc049006f099c01bc7e1006f020c01bc037015f2774057c1eb042501264ed8049939e012603e8049871e012606580499176012645a8049915201261868049849601264ee8049850201260db804982be01264e48049843a0126057804981ae01260938049809203d607680f585fa03d609c80f580ca199a024c9db0093041402440af939e02be31680af80d616e2023c9cf008f0034023c0af008f273c023c235008f1fd4023c2bd008f057c023c9c9008f011c07ac9b70409011e45480478496011e4ee8046815f08d4057c477015f0a14057c02f015f0a6c057c8cf015f07f4057c0af13b9018633580618bfa01861388061846a018603080f5839603d60cb80f5833203d650180f5824e03d60c789c880c301f4030c06101eb049c3354061853e018611a8061832201860cc806181ea018603081018dce040656c81018f5a04064f2810188f604060068101832a0406080813f84760b9a081c6b3068d02c64e780b18cce02c60d3810280fb084403ec9cf00fb02c403ec9d100fb11d403ec07d027f199c09fc70d027f193c09fc09d027f049c09fc4db027f066409fc355027f05bc1c440b1816204fe1d989dc808b05e4022c6d70089040e15d81038da204fa058c9cf016311d4058c0b10207040c0a7c127029f17f411c41038406273a058c2110163273c058c1eb0163199c058c64f016311d4058c2030163049c058c5fd01631804058c14f01630664058c51f016302c4081c1a30207082c081c10304af0fa42254239833208e60d2827081631074058c0b104731c2c11cc53b04730aec03b42338fc208ce47f8238842308444e940af849602be48380af815e2742108c9cf02e305c4108c9db0423004c108c2350423095c108c93504231acc0bac61702eb268431a4171802605c611a81718a4608320a1c175028704640cc40d583d61c32009c14300270afc009c17100272794009c02f0027268c0094035806a03520b8c17101a9045611980d48043008437740f78042084204ec09d01a9034608a80d0816f03dc05b417f81aa05fe010817e814b029406a42c3814a0352029c0f700a5060606a818180420602160c0a501a902ae07b80aa80f703dc03d41b7836e0352027c0f7009d01ce07b8072857f008430641a383460352057c021015d051e08a814684fb03dc13e42198042086215ec02113e10aee58080d485732aac06a42b580421832159c021156d0ab60108504853f1f2c06a429d8042084214bc76901a90a5601085048523236406a404d81ee0132147c115118d0a3607b8790850b008428241e983d203520b5c16b01a905960b280d483e707cc06a41ed83da0352105c021041509c6010821082cf059c06a426d8be609b626d826d8a0609b648381fc81af035c31a426783fa099e53f885284bf003446a4257804213f2127c7e1049f24240fe4247920208e211dc1e30891004e009869e8473004c47b4229802623d2102c0130d2507f6009866c83e3101c4f141e7880a278a0f1c41913c5077e16389e2838b0afc4f141c38836278a0dfc37b13c506ee1c689e2836b0b2c4f141b185be278a071c7ad01c50126024824e829305244e741af876206d2084c3150211006626280188337076c133418b81ee062e21d87e4831303dc0c4c8810fc9061e07b818790d61f920b9c5df050905a6428828480ab03dc02a415d81ee150a0a9c0f70859050607b84d8810b26ec01240279392009e042802682771b4436241378026252a09ac1c9026b1f5c09ac29f026904c6092891281232794048c9ad0121045e4ee81178612191208ace3f022b004c7204109881e08a207dc0d501f7027463c40f7804233c206ac02113a9032608b89c8812707644bd406783ce08e202ac439110d00fe1b8803f8d6a00fe644803f90ca00fe434803f992600fe642803f8c3200fe1e8803f97e2032201ec9dd007b045401ec2fd04e100d63e5803583da00d60a9813a803f05e400fc6d700cd004e4e78013807a004e009801f8042007e4ea801f803e00d628280358312)))) (q (q (ReplayFast.packedGroup 6 0x35bc018c6cb00630b9c018c015006300c4023c1c1008f098c023c27d008f05b4023ce21008f0094023ce51008f25ec023ca81008f03fc023c11d008f04b4023c28f008f0194023c21706f10116012804583b601160f5804592f6010e0218666806b276401ac2eb006b0f0401ac3fd006b0eac01ac1a9006b277401ac1db006b036401ac0e9006b07fc01ac1eb006b038c4bd40238012008e0128023934e008e4f28023804600d615a89d280470024011c0190047148c011c68d00471074011c0250047269c011c9e50047070c011c9d10047273c011c09300470764011c19d00472724011c1d1004706cc011c0e100472534011c0ff004704b4011c1e100472774011c0b50047067c04f4019939e00660048019803e006601280198032008e4d3802393ca008e0ec8023849a008e0e380238a46008e12880238436008e0f3802393ba008e4e480238502008e04b802380e2008e1d5802387720ff200cc5230033002400cc01f0033009400cce510033378400cc0fb00330a2400cc0230033059400cc16b0033059c00cc22b0033273c00ccc3100332ffc00cc1f100331a3400cc03500330064022c227008b0d24022c97b008b04ac022c10d008b2a04022c2e7008b08f4022c9e5008b051c022c015008b05a4022c329008b070c022c2b5008b0c9c022c031008b2744022c9d3008b32e4022cac1008b0524022c94d008b013c022c19f1a8500d600f8035939e00d60f3803583e200d62918035801200d61448035845600d6135803593ba00d601a80458702011654e80458d960116022804785d6011e1e08734808b2724022c09d01b900d6012803593ca00d65408035844e25ea011c00900470094011c023006b279401aca81006b089c4bd40238512008e291802385660fda00fc01f0047148c106401f803e008e0048024803f007c011c9cf0047268c011c9e50047069c011c2bf0045007e4e7801f813a007e16b801f8012007e0eb801f83d6007e4e4801f93ba007e02b801f843a007e13f801f808a007e4db801f9346007e4f2801f835e007e00f8035804600d601a82c0803f279400fc09d003f050c00fc1e9003f0aa400fc177003f036c00fc797003f20c400fc01f06d5011600480248087259c021c6df0259008e00480239346008e4f28023939e008e4db80238512008e4e9802385ae008e1a38023844e008e0bf80238692008e1b2802392f6008e09580238c1e008e01b802393ba008e01e802383ae008e4e48023804615a201ecb0d03f100de4e7803783d600de586819a804700ec011ca1500470874011c303004702a4011c02b0047017c011c059076d007e3d6897a8033071c1a3400f8992003e06b89ce80130024007c9d3001f273c0b8400b8b8e02aa004c0090017002c007c9db001f1324007c023001f22fc007c2ad001f259415c400b801e002e011800b80fa002e00580199392006609282248017273c005c00f001701f4005c00b00330e1400cca050033059c0af400f801e00664e48019939e006615e815e80170274005400f801e006604e800b80fa002e011800b8012002e45d800b801600664e7801980d600664e780198e1a006633380198c9e006626d80198c0200660618019834e00660588019808a006600c8182801726d400540198c9e006607b801980de00660f68848801f003c00cc019003f277400fc30914a100664e780198046006649a80d4801f0024007c00f0033049c00cc019003f22d400fc8a90ce900664e78019838e006601b801983c200660c680198032007e03b801f83d6007e00f803d801e00f608d803d823200f6093803d801200f63fa803d80fa00f601e80438572010e335804381be010e31e8043896e010e2a580438c86010e4828043856e184201ec1cd007b0fe401ec29f007b0f040484037803e00de0e88037801e00de08c8037824e00de0e38037801200de4e78037804600de03e803793ba00de1408037820e00de01b803d80ca00f6096803d840e00f601e804387fa010e2f380438782010e0dc80438466279201ec9dd007b0a0401ec37d007b0bac01ec03d00870c2413b403d84d200f60e7847a806f01f408b401f939e007e0358036801f007c007c107001d007e011825c801f273c007c06b0499002e418800b82b60812004c00b00130024007c1bd001f008c007c07d001f0204007c445001f0e3c007c155001f273c007c5fd001f06b4007c2af0e19002e004800b8576002e0e3800b8046002e03e800b939e002e10a800b80c2002e154800b82e2002e4e4800b8c9e002e0bc800b8016003e23d800f8f5a003e2cc800f82b2003e386800f8c02003e26d800f8fa6003e111800e8017273c005c023001713d4005c70d126900264e780098012002e35981228013008c004cad500130024005c9e500170184005c00b003f193c00fc023003f027400fc01f007b01f401ec21b007b272401ec0e7007b011c01ec049007b08dc01ec26b007b082401ec9dd007b276c01ec1bb007b067c01ec9d1007b1f1401ec087007b0a0c01ec03d0085012603e80498046012623d8049813a012604a804983a2012612e8049847e012640980498262012608c804983aa01260318049809201a64e880698bea01a63828069829610f2024c09d00931f14024c0490085018e22c8063837e0baa024c1b500930424024c20113b9) (ReplayFast.packedGroup 6 0x8ac019c35500672724019c2eb00670374019c1df0067078c019c9f70067033c019c3df03b9005e024801798f2005e011801797fe005e007801796b2005e023801783e2005e197801782e6005e1b880179862005e35a80179912005e00d8017807e005e0c580178086005e4e780179582005e612801787a2005e642801790be005e02a801784de005e11880178136005e04c801782a6005e06280178002005e1438017980e005e11a80178062005e016801793ca005e012801792f6005e0f380178066005e0f58017894e005e01b80179aca005e04a8017856a005e06f80178326005e65c801784c6005e115801786aa005e0d580179436005e13e80179392005e17580178076005e090801782f6005e00b804b9a82012e6b0804b8182012e029804b809a012e254804b80f2012e120804a806731e4019c00f00672d64019c047006707c4019c32f006705cc019c02300672ffc019cc31006700fc019c04300670dc4019c9cf00672b04019cc2500670f44019cc850067217c019c055006708c4019c09b00670264019c15300670314019c6b500673224019c01b0067062c019c26f00670a1c019cc07006708d4019ce51006700c4019c02d00670474019c28f00672794019c3cd006725ec019cd6f006709c4019c20b00670604019c17f00670ad4019c1f3006705ac019c9d1006732e4019c263006708ac019c619006709f4019c9c900670a2c019c121006734dc019c09700671c0c019cd6700670f14019c89300670f54019c28d00670904019c033009f096c02840338066013e05980d28093082c024cc790093008c024cbff0093003c024cb590093011c024c1f100930cbc024c17300930dc4024cc3100931ad4024cc890093006c024c03f0093062c024c0430093273c024cac100933094024c3d100933214024c85f00930154024c26f009308c4024c09b00930264024c15300930314024c001009300c4024c235009325ec024c94d00933944024c02d00930474024c28f00931eb4024c9e500930094024c16b00930594024c22b00932724024c09700930124027c9d1009f1864027c28b009f1c0c027c811009f0f14027c27d009f0f54027c121009f34dc027cd67009f09c4027c1f3009f07a4027ccb9009f0a34027c241009f358c027c4a9009f013c02bc9dd00af080402bc1eb00af2c4402bc60100af286c02bc03b00af276c02bcd4100af02dc02bc04b00af01e4045404f9ace013e120804f9ac6013e254804f8456013e4e4804f93ca013e1dc804f9ca2013e08e804f851e013e1e6804f84ca013e1d5804f809e015e6b7805181a201461588051810a01464518051865201466f0888e809f273c027c201009f0364027cb11009f1944027ca1b009f0e9c027c03304b101263d68049852220f2023c09d008f0854023c9c9008f025c023c191008f049c023c0470093008c024c6b302e9011e4d589da8087010c023c9ab008f011c4ed4043808601264f280498062012611a802c808f324c023cc91008f0274023c0470093065c024c1a50149011e4e78047926a011e0118047812e011e4e480478982011e31a8047871e2b52021c115192100f645b803d8c02290201ac169006b2fc401acc07006b308401ac20f006b010401ac5e3006b0dc401acc25006b0f4401acc8b006b062401ac865006b057401ac26f006b031401ac001006b350401ac9db006b1d3401ac975006b29f401ac09b006b09f401ac28b00a100c6418803183b200c60ed8031820600c614189dc805b0094016ca8112f5003e007802d83b200b6418802d83b600b64ee802d8506040a007c271001f0024007c00f005b2744016c29112f5003e007802d8032276a007c009001f008c007c4c9001f003c016c9cf005b058c016c271005b00b4018400f8046003a018c29712f500b609186b280570064015c9db0057273c015c22d005722ac015c4db001d008e0b38284803f010c00fc1b30079006600480198032007e117801f810a007e12a801f81fa007e4f2801f8a46007e144801f8d1a007e1a4801f891609c200cc9cf0033002400cc019003f009400fc9b7003f007c011c83114a1007e004801f8032007e0fd801f93ca007e15a801f8012007e00f802392f6008e10a80239392008e011802b836600ae012802b803200ae4db802b851200ae4e9802b806e00ae01e802b93ba00ae032802b843a00aa011c0090047008c016c025005b0064016c9b7005b20c452840238012008e00f8023804a008e00c8023936e008e14480238436008e4bd80239392008e011802d808600b6022802d80ca00b64ee802d843a00ae4e4802b85ae00ae1a3802b807600ae078802a80470024011c019004707ec011c9e500470afc4e9401984aa00664e780198012006601280198032008e4f280239502008e113897a8033148c00cc0090033007c00cc02300330a2400ccde100330064016c02d00631a34018c41d006331e4018c01b0063079c018c1f100630684018c1d1006303e4018c19d00632724018c1b300630254018c3810063070c018c1e300632744018cc91006308f4018c619006305a4018c0b900632fc4018cc3100631ad4018cc8900632194018c18b006300d4018c9d3006332e4018cac100630384018c15d00633094018c26f00630f44018cc850063217c018c14100630114018c9dd0063)) (q (ReplayFast.packedGroup 6 0xe0a38003828a000e091800392f6000e00f800393b6000e3ee80038fd6000e30b80038556000e10f80038006002e060800b93ba002e05d800b80ba002e01b800b89da002a003c001000f0014003c9b7000f1f5c003c9c9000f001c008c9d3002303bc008c9cf002309ec09a4007856a003a000c00500030004003c9b7004900060028001801e000600080078032001e4ed8007917e001e0088007803a001e0fe8007883a001e4e78007828a001e097800793ba001e06080078006001e1748007849e001e4e8800783da23aa000c01100030014000c00f00030074000c013000332e4000c32900033784000c231000305a4000c09d000331e4000c01b00033944000cb590003007c000c9db00033504000c029000300ac000c9cf000330c4000cac100030104000cc8900030624000c0250003268c000c11d0003051c000c14500030a3c000c21f0003026c000c2870003001c000c1ab00031d44000c0b900030a2c000c8af00033094000cc0900030f44000cc85000321a4000c06d00030574000c14100030314000c001002b03cc00ac27d002b21ec00ac263002b09cc00acc91002b059c0104007801e001e1158007939e001e56080079862001e19480079bc2001e1188007813a001e63c800789b6001e02d80078646001e4ee8007800e005606080158506005600a80278156009e5ff802782ce009e14980278aee009e0138310805700141174029802200a600e8029802600a6014802b800a08ba014c2a300530a94014c2a700532534014cb59005332e4014c00f00530ca4014cde1005308c4014c09d005331e4014ce510053273c014cc3100530c34014c667005325ec014c145005307d4014c1d70053055c014c0e5005320c4014c21f00532774014c6e3005315d4014c0c100530224014c29f005323ac014c01500532ffc014c48d005302ac0a3401f81d6007e10a89c880230014008c00f00230074008c013002332e4008c32900233784008c09d002331e4008ce5100230cf4008c1fb00230794008c025002308bc008c1470023273c008cc31002325ec008cac100232534008c03100232744008cc910023004400fcb59003f007c014c9db00530b5c014c28900530284014c349005301ec014ca6f0e25007e4e7801f800a007e4e8801f84da007e45f801f807a007e0fe801f920e0c8a008c94d0023003c008c9cf00230794008c01900230744008c01f0023276c008c17d002302f4008c7c300230534008c0650023075c008c9dd002300ac008c08f00232724008c0c1002315dc008c011005300e40144031800a00c60f28031845e00c60078031939e00c64bd8031929a00c65608031986200c6728803183f600c608e8031851e00c61948031846200c60b48031813a00c663c8031804200c60b38031818600c6115803197fe00c62818031939200c604b8031806200ce4ed8033807a00ce326803380e600ce6498033845a028a018c01901d500764e98013856a003a005c1f700172ffc005400f801e004e4f28013802600764a389d2802f042c00bc4e9002f186c06f401393ca004e4e78013800a004e0b881fa801f0014007c9e5001f008c007c00f00272774009c9a30027076c4c2400f93ca003e002800f9346003e002800f93ca003e0fd800f801e004e4e780138026005e1418017813a005e4e9801793ca005e1d980178612005e467801785ba005e00b801d93a20076018801d8496007600e8033939200ce0eb80338bfe162a00ec39f003b002400ec13d003b03b400ec01d0d5500c60078031800a00c6467803185ba00c64f2803191fa08a2017c0190251003e4f2800f800a003e4d6800f801e00be13a802f848a00be129802f826600be14f829c801f004c007c00f005f274c017c9e50309003e007802f839200be4f2802f800a00be4d68984801f004c007c249001f09e4007c005001f0764007c00f005f0a7c161402d800a00b63fa802d8fe200b64ed802d8fb200b6438802d81d60322011c005004700bc14a4017848e0012009c0050025003e4e9800f93ca003e4d6800f8266003e13a8066800b00c4002c047000b08d4002c005001f00b44f24005842a00164e48005808e001611a8005806200164e78005805a00167288005806600160a38005823a00161478005804a00164bd80059862001600b8005822600161218005818e001605f8005800a003e0f8800f8086003e007802396b2008e011803597fe00d61388035856a00d60c08035852e00d64e98035997200d64e88035958200d606180358c3200d603a8035828200d601d8035806a00fe6f0803f8d6600fe43b803f808a00fe17b89dc806b05a401ac371006b30c401ac6b5006b178c01accb9006b061c01ac9cf006b274c01acac1006b309401ac3d1006b322c01ac865006b057401ac26f006b186401acbf1006b301c01ac035007f033401fcc79007f098c01fc073007f09f401fc2a1007f092c130403b801e00ee0d884568067011c019c2350067005c019c0850067082c019c6b300670c74019c3f30691005e04e8017808e005e11a80178062005e016801793ca005e00b8033857e274a00bc031002f011c00bc235002f273c00bc97b002f1eb400bc02d002f279400bc1e7002f07c400bc00f002f012400bc01700672774019c1eb006700dc019c0950067082c019c0df0067) (q (ReplayFast.packedGroup 3 0x24001c00f00070014001c2c30007008c001c11500070afc001c9d10007274c001c00700070864001c9cf00070034001c4e90007000c005c61b0017092c005c9dd00170c24005c85900171214005c8f1001726dc4294007801e001e15f800793a6001e003800b805a273a003c2dd00070004001c00f00070024001c9cf00070afc001c9d300070454001c9d10007008c001c219002d00060008003800a000e017800396b2000e0078003800e000e15a800393a6000e11880039972000e19480039bc2000e000800385ba000e04e800398f2000e7288003800a000e4e780039862000e5608003804a000e4d18003936a) (ReplayFast.packedGroup 0 0x10007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2010100000000000110102000000000100020002000000001120100102000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2010100000000000110102000000000100020002000000001120100102000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2010100000000000110102000000000100020002000000001120100102000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 32, 44, 53, 56, 60, 97, 113, 128, 169, 176, 184, 188, 236, 244, 253] 0x2010100000000000110102000000000100020002000000001120100102000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 16 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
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
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
