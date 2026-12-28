import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be33c4784f)) (.fork (leaf 0x1da1b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c48821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e639c728e3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x72064)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc05792f0)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc31853) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2744a815) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1da3ac728e3)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23746d89d)) (.fork (leaf 0x18628c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xcf597242)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c48851)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16625c49883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1f22e45a839) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23646b859)) (.fork (leaf 0x1021f43a86d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ba2844e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc758730c)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1762b4558a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11b806)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x132834))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc53837) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x102169) (leaf 0xd65a5348)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227448821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6394718a3)) (.fork (leaf 0x16224446889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc4c839) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10218428821) (leaf 0xc3d802fe)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61cc31833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22a453889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1de39c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb355f2bc)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x13623445883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xd2d9e33a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61d439863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x16a2744a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1de39c678c7)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043f87d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x420740c815)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744681d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xcb58f240)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x87)) (.fork (leaf 0x1d62ec5582b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2023846f8a1)) (.fork (leaf 0x10f18d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12581a)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3582f) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e899) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14224447889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc5a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e42c839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4568a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11e88c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e636c69893)) (.fork (leaf 0xf61cc29833) (leaf 0x129822))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1131a7) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xb155b2b4)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15226444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xd159b244)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d2394718a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1762d459833) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x107163) (leaf 0x120890)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023fc7c881)) (.fork (leaf 0x1762b45582b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb956b236)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c6785f)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2dc53897) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141852))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xd85a9248)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d639c71863)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da394568a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23646b859)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x18620c21803)) (.fork (leaf 0x1101b1) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11f88e)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ba3646a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x107145) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1722c454889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb5563234)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x106605262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd4da2246)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1f63ac6d8cb)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f636c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xcd593242)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5702e)) (.fork (leaf 0x1da2b44682d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239454869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11d80a)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2023846c8d1)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x11018f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43a859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x79072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276))) (.fork (.fork (leaf 0x10815f) (leaf 0xc157b2f4)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e635c69853)) (.fork (leaf 0xf61cc31833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x10d1a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1de3ac738e3)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15224444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1422741081d)) (.fork (leaf 0x1722d452895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1161ed)) (.fork (leaf 0x17e2844f897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x122894)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1101d1)) (.fork (leaf 0x10716f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x104139) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1a626c49883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17a2ec5a8b3)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc8589310)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b45588b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb8569236)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x124898)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x16228448889) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822e45a899) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc3585b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12620c09803)) (.fork (leaf 0x3603c0600b115c2b054030) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc4d82302)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722a452889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb4561234)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13623c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x114a27)) (.fork (leaf 0x13e25c4781f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x123896)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 120, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f636c6985b)) (.fork (leaf 0x2022043e841) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x121812)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4f01e)) (.fork (leaf 0x1da2c45688d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xbd5732e4)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023846e8d1)) (.fork (leaf 0x11718d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xdb5af24a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc5a839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b454831) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc357f23c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61ec39833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1d239c63867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb255d2b8)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xde19c17827)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd1d9c336)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae35469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16a2644a893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3946a8c5)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3785f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2544681d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xca58d240)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x103175) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x85)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xba56d236)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xba16c2a853)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4e899) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xd95ab248)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c629c51883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c718a3)) (.fork (leaf 0x13625449883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f22e45a899) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c64859)) (.fork (leaf 0x104a07) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc6d8623e)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x10ea1b)) (.fork (leaf 0x1d22e454889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13225c4a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6565234)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba15426845)) (.fork (leaf 0x17e2e45b837) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xd5da4246)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635c69893)) (.fork (leaf 0xf61dc39833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14624c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2d459895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xce595242)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5b036)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1b62744d893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xbf57723a)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x202384688a1)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b42682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ce394718c3)) (.fork (leaf 0x10d18f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43a869) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1762744d81b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc0d7a2f2)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc39853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ea3cc728e3)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13224444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14227c4d88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x122814)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x10116f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x102139) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e63ac71863)) (.fork (leaf 0x16626c49883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43a85d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422744a81d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc7d8830e)) (leaf 0x1181c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb7d68236)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba16c2684b)) (.fork (leaf 0x1722dc4b837) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x124818)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a224446889) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11620c05803)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x10d19b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc4581300)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ea35469895)) (.fork (leaf 0x1e61cc29833) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63cc758db)) (.fork (leaf 0x1622a452889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11a804)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1141dd)) (.fork (leaf 0x19623445883) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x123816)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0xf61d439833) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043e871) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xcbd9031e)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4e01c)) (.fork (leaf 0x1622b45288d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbcd722e2)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023846e8d9)) (.fork (leaf 0x11318d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238440861)) (.fork (leaf 0x16e29c4b837) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12589a)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744c821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc2d7e23c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1e61ec39853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15229c52889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3a473867)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23746a89d)) (.fork (leaf 0x19226444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd1d9c244)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13a2644a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d83f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc9d8c240)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x102175) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5)) (.fork (leaf 0x1d62b45588b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d239c72869)) (.fork (leaf 0x1722844c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2dc53837) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xd8daa248)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16629c51883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e639c718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722d454839) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x102a03) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12222408809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc658523e)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b235462855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x109145) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d22c454889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb5d64234)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c237c6789f)) (.fork (leaf 0x19626c45883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4781f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd55a3246)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61d439833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1b235c6a8d3)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722d4598a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xcdd94242)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1762744d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11d88a)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846c8a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e440879)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844e899) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce39471863)) (.fork (leaf 0x12223c46889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43a839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11e80c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1101a7) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3a473867)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd0d9a244)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1a62cc49883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744681d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x120810)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439855) (leaf 0x12b826))) (.fork (.fork (leaf 0x107147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb8d6a236)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2cc53837) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xd7da8248)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a228448889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14620c11803)) (.fork (leaf 0x10e1b1) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2744d895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11f80e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0x102145) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb4d62234)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd45a1246)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc31833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2a4538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a25449815) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1de3ac678cb)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x121892)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5602c)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239464869)) (.fork (leaf 0x17627c4e89b) (leaf 0x125643274))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbdd742e6)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023846e8a1)) (.fork (leaf 0x13e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61cc35863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f899) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdbdb024a)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc35867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6394718c3)) (.fork (leaf 0x14224446889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc54839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b448831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc357f2fc)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa34c62895)) (.fork (leaf 0xe618c29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1722a453889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb2d5e2ba)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x11e23445883) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e26c4781f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xd259d338)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 5 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 9 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae35469853)) (.fork (leaf 0xee1d439863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2644a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1be35c678c7)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xcad8e240)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x108175) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a472869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbbd702de)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x116a2b)) (.fork (leaf 0x10e18d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x107151) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2dc4b837) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4e891) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xd9dac248)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e234467851)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3545a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13625c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1722d44c839) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43d875) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x15222414809)) (.fork (leaf 0x16e2d459893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744a88d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xc758723e)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x110a1f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb6d66234)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a2444688b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xd5da4346)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1d239c728e3)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xced96242)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbfd782ee)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844f891) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x482161ca79082a072a0a0cef102823bca157c2af14e90ade35c86b702390a464218290855f177c58785e0854323744424291908204720e8c1d114f10a260748120850b28845138a9084fb221459e887e847308e453f427b88b22a1213cc28504fe046a042c0850a8629fa13bca7902ca10340c8410590fa0414441427582ca0f0a139c12d0c4e187a138c7b510f909be4428b331105072e0e58a7884db1f6c4e6880484d716e453942638726097623c845484b311f451b8a7c849722341254257918622fc548425586ca0d34126c2fd05fe046a11cc23910d2092e4488120848f16f4539408181021b2a122c47908f61bf2121c39315060e945408a1b04831e5c4b38938847f20a4416811c847b0d94539423994fe21940848868846f29cc119836f0236093c152423394e60dbc117c07f01b5089614581a2844729cc1b7808501b5088617d82f90235087e16a82db023d086e7898f228327064c6b74217832635b210ac1931ad5084e0c98d688423064c6b3414d829a3202101c14d18fd08060a68c7c83ff053463d41fd829a31e20b4c16918e507ee0b48c7083f305a463741f782d231b20fac16918d505ae0b58c5483e705ac62941f182d631420f7c16b189d07b60b58c4c83c7002c62241df830a2fb20e3c18517d507160c28be8838706145f341c182e22f2a0bbc177177506fe0bb8bb882f305e45d6418982f22eaa0b6cb9d031205b45c741bd83122e2a0ddca710a0106e653684ec836f29b427441b594de098a0d4ca6b04a9053e535814e80ab29bc02a41a78f322a020d2c7b912a9068e1af834c834317f42ff8a908327358c0008d648323071c53c418780fe01e20bdc91f124204720baca770d062c04340417397862f140b7c54114f505ae624812d189505a66338c6902cf29e40b3816914fa18fc541415598ae2b2462c414d98ea04ec63b4145986a30cc6038ac51811002e0058c2f1839002e0c88155030a2fbc0be8be102f62f440bb8bc102ea05340b5816f02e605140058f211e3e2d42005c00b16bd05160a28b6c82e705cc5bb416f82de2e120b5c16b172905360a68ba482eb05d45d94155830a05f40b8817702f2300c6028bf317da2f745ef8bd5179a2eec5d6818702da05545c68b8f17122df40618b7a830f2e745cc8186832306140be81711832306c6038c09031e2ffc5f68bdf17962f0c55a8bc4831f30246038bf1157e2fca0c4c18916f2048c5bd418982aa2df20c3c5cb14e906165f1813917c905f60b8817b179d05c60be818502e205b40aa8b9f17422e645c68b8f17122df40608b7a830b05e45d7417d82ee2ef20bdc17b02f205d45d8417b82ee2efa0bccba700062ea20bbcbb502562eda0bac14d02e22e8a0a6c16b029a2e4a0b5c16f02d62e0a0b7c17302de2dd20b9c17302ea3c7c78e8b4e82eb002c5ae4173828a2daa0b8c14d02da2e420a6c16b029a2e020b5c16f02d62dca0b7c16f02e23c7478d8b4c82e3002c5ad416f828a2da20b6c14d02aa2dfa0a6c16b029a2dc20b5c16b02da3c6c78c8b4a82db002c5ac416b828a2d9a0aac14d16de05540b58f171e2a2d1a0b5c00b16a905560a28b62829b05340aa8f191e2e2d220aac00b16ad05365b2814594de2d82005ca6b16a500260048aff0015050e0048afd001505060048afb001504fe0048af9001504f60048af30015001e0048adb001500160028aa1000d04ee0028a9f000d04e60028a9d000d000e0028a9b000d00060008a99000504b60008a97000504ae0008a950005048e0008a93000504865388a6d1519047e5378a6b151504765368a711511046e5358a6f150d046651d800a822f276c005411591fa002a089c8fb00150446479800a821f23c4005410d8f96001a085c7c7000d04263e28006820f1f0c00341058f7e001a081c78d000504063c5800281ff1e2400140fd8f02002a07dc65d000d03e632d800681ef196400340f58cae001a079c651000d03c6327800681df193400340ed8c96001a075c61d000503a62b6800681cf15ac00340e58ad2001a071c567000d035e2b1800681ab147400140d38a22001a067c50f000d033628680068197142c00340c98a12001a063c4d90005031626980028187134400140c1899e000a05fc007099a001205dc0070996001205cc00709920012058c007098e0012057c007098a0012056c00709860012055c00309820002054c003097e0002053c003097a0002052c00309760002051c00309720002050c003096e000204fc48300110276215800881370e440044099871e002204bc38d001102561c58008812709ec002409184f20012047c2750009022e1398004811309c4002408784de001203ec26d000901de135800480eb091c000407384860002038c241000101be11e800080db05ec002406982f20012033c177000901960ba800480c705c40024061814e001202fc0a300090176050800480b3027c0024053813a0012028c0990009013604b800480970254002404780ee0002022c0750001010e0398000805f01c4000402b80da0002014c0670009009e0328004804b0184002402380be0012010c05d0009007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0xe9617a8ece842f085c1da8e5e842f0ba47354215842a0ed472e421585d239a2109c213076a3962109c2e91cc90806100821307523632109c3b91b3508061db8da883ff07fc10083a91b1508061dc8d9883ff0edc6d341f983f207fc1d48d8883ff0ee46cb41f9876e36920fbc1f703f20ea46c341f9877236520fbc3b71b45064e0c981f707ea354a0fbc3bb1ac107be10b81ef07ea35420f7c3bb1abd070e10a81c307ea353a0e1c3bb1ab906fe10981bf07ea35320dfc3bb1ab506f60de820102f2317c0fc41bd990a322a0c4c18903fe07dc0f78c5c83133214644417383860e940b981bf031206f41de44ad8c6a29ea1cac4e7007e29ca1c8ce4b06ce39221c5c7050e121c2c38383910f5a048427d880907160e521c0c333023a13f41c04147825a062c0af8146895700043e887b30f1d124e09183808677093c53f81a70676219a004c00914cd098e1318a84882310440048379092612ba254ca730b6e2c1c123445d94f61b4c58486d088b32a1422e8af108b1129e22e8a8488ab1154542445f88be2a121e1c3c31505129637f8a7c89471b3c53d44a18d9a29ea24fc6fd14f9127637c8a7c86270c4c53f449980021e3a09fc13f13cd125e49c8a808917257c5414489800a1f3a243c95d1505050e0a184a681bf037c53944858b6a29ca241c86714fd0926000824888fb000c28d447b825a051a18ac31514fd0c5e18b8a7e86370c6c53f4319863229fa03cc12b00f1036606c8a7281b7036c53940dd81ba29ca070c0e114e500b6091802c839b073453c446d878a2a0a1e5c3cb15050f261e48a828393072453c41af835e29da035c00300d506ae0d58a76836306c453b41b3836629da235c16714e2190211dc12d0c3d08261048a7c8417082c53e4207840e29f2003c007047508361068a7c88cf24ec540445b927a2a0222bc68314ed114e33e8a7688a324fc540444f8286298a226c9fd1509112e5008a8488930024533444393f22a12220c6cb14f510fe49a8a80887b27fc542443993f62a1221bc457150910d62f28a74886704ac294442d8bd229d2215c5df14e910a62f38a7483e3178453a41c58bc629d20bcc1f1038a30f461f81450852071461e8145186630d461f85f5183e308c606817917e2160c5f9442994e630746118c0d02f22fc405b8bf2838b071460e43219c4a0c8471341ad835a29da213ca790316057c0c8442594f205640ea81d0884722944558a90877b0ef45cd41c5838a309a19fc33f1dcd108619f8ee482e705cc5e343a5874a2f5a20fcec1139e3b0a20ecdd305ba3752209cd0d0e1a343a207ce251126389a045c2a501160a9a204c005023d0fd66a4818f1a8d0fc668d8d1d1a1a343c6808ad919f10fbe37b8a7c87db0d2c55e835487d7162c39f43d582ca0f2a1e7c2ad154a0aa21e6c4ff14e90f1e4dc838e839f073c53c437d911e222c548425d905620bc0f1c25d1509071e20a818307ed070652e84ee831f1dbc53a418586fa29d40bec5570bbd05c6193889314fd05ae1e38a8282d3048c26e415594f61b4c58d86ce829b2a0c1e583c301121eec0da40bd8c561b2a005c155079a05340b4817718ca05ac0e381c1001605c40be8185188a311c0c781e317e62fc461a8c3317862f1405e859514e5078e5e58bdf03c62fcc61a8bd50b8229d20f1cbed17b62fac6008c15183a30aa0e0c1c117f6078c0a28c10838f078c0a281c7182a30b40058c46879b32146474155994632841e68c9102aa324a1e6c17718c207ec10181f3990a32320bbc1f3079a07146168177038e305a1e6cc43038a309c60e41c582ee304c608818f02f305b45fb417782da07045fe416d838a0f341e7817702f20ef40b643cf82e62f221e6c3a517b10ef653a8b9709fe2e621ddcd55000e355a1dccd8f000a36421dbcd9d051e367a1daca751caa23b472b43b187622a0475b89c11d710ec653b8eb7080e3ae219fca811dc60cfc77043af9e06050c78241df9e16002478641c7838230040ef83a502fa2f720e0c1c7075e05cc0e043af874a2f6a0b9cbc314f62f140b9808514e50ea66c087bb1b0508161028a7c874f18cc36543a597a60bbc5ea4399824204e408f4125824a047a1cbc35b13d2117a1cac81d15210e46402880f09f60e2c090881515210e2e409838a871f26b459b89a6871b1b4453d431194e60d9c1af831104d50e2e40c812087130d941bf410d950204340838938870315d427184dc86ff1f543ed834c86f73a6c1e98e9c86ef2a0449d8b2d12790dc64318a7e86db1b2453d436b85d60b8408f436980760bac15343639a1a343c3908a7a841f083c53e435b867e2a021acc45b15090d06485890d02390cfe50e8a7a867b17bc090433b94162a0219cc3f907f62a3a19bc7530ea21d5c5398a77007a037219ac03d14ed0cce3e987d902390cc61d183a102350cbe49b8a8086573a6c4b58e9c864b0f3456683c686471d643a0432191462274090431f9596073218ec917122a0472188c53b14fd0c3e65f8cd48613238c45e4307960617a2181c7b5110e2c2c44042fd90da29fa17dc9591662257217acecb027e3b32178c8e104dd0bbe2ac8a7485db37dc70642e99cc204f473142e39dda0b8a173caef08b90b963808a7c84cf109c133414182823bda171c1411de90b7e4b2896315210b4e4ad8a82859f15cc29442c78c5e)) (q (ReplayFast.packedGroup 6 0x2a307c5db1921166e736839f1cdd107e62b8a81095a316210dc41f1506166c53c41738c1e05cc1ca821a8c1f29dc10d804102e5183678081de8c1705e40bb46098b0e1544219460792f225dc090441b883610344d44603883610344d740d581aa030c08e454f8a9e29f2018c031005915f63138452819310d4064842a8a9729f42a5857c8bfb2c1c17e45f7881a0fda2f8c261049117ae3d9811c88c311e4230407b811a01ea004ca27001117a651685e78aae21f22f2c2eb0545178e65c81e71975128e686870f1a1d062665383f482db29ec2508b17094505160b68145031117866d98dc68bbf32e43468cba8bbb3a6c4bc8e9c8bb732e40ee8cba8bb32a0c0b58adf0795175e73f8e908bab07cc10145d199c633aa2e7cd0d0e22343a2e6c49f01e20fba004c9d10011172e20d8a788b8f2024597880a81af221c06b887c8b83343438d8d0e8b7b188411d45bb89f629d22d9c7050b65129653e8707094916e6042853f01b516de61a8c33025216d6097811e81eb03d41c645b38e162a422d8ce1d1c6101ee03d80788b5f35c40d38d728b5b013c29645ab86c20d322d2c7090941034e22980d308ad16867498ea28b3f1ee44e6880e8b3b05c408f459b9d82106c76145998a220ed40a084c703e60b8c10145978e1204822cac35115ce0d322c9cceb1a01164629a8432851329d42ab8883020a0a2421a457d8e12127a2a7c7090a9e127a2baca750bda153421a45738aa610ca2b8ca730a7e1d7424240e38882038c1c6456f903e206c548454795020ffc53b86331382116a188c54714f908f611e83650bda0c42129c0b3016a046a0d3c1a704a629fa2b6c05f00b203822b5c9c9136626ba255c795095515a61ff803d054908261048acb0415159e05980b50359129631d84a48acb2744224403794e600dc09780dc826729dc0458521035d04c60998131151d158e50d8a7a8ac31e443d2849885f70bec541455f8ce619d4197439f92462a141cf8919150515760bf847a8ab718c4090410b88b6042c19745599206241408e45498ea21d2a2a3c54b0e120b961728b1d093d14de48185368a8b259c4b4812082df05bc5394543831e1d1218fca79063e072a2a0c9b91361146e14580b50a3514de3c984aa8a6708b41188a8e8a5f093c124452d806202d40c0802c8a571d5c3a98a73016608ca294c1eb03d2046a293c18f0e7d14963b3874d0e89148e1158744835b0e741cd811a835706ac56881ac8a4307540ec811e864b0c94541451f94fa056410c82088a3b2a1450589090871146e019818d005914662c2843285330a6414d811a8a2f243c488811c8a2b243c289c7b10931141673e8e8e842739c47268212899b38a471d44c39c02386a260ce011c2912fe6ec8dee897b06fc6e144bb9b5e370a1ddcdaf1b910ede1dd83b68973344c69344b79a2634b225ac1fd19f912ce6738cfc8963339c68141f583ea33520f6c1ed196112be64b8cb0893707b465543f5992e32aa1dcc3a9098638aa1d4c3a90982385a1d4c3a9097e380a1d4c211097a37c2108c1f707ea376a0fbc1bf077237120dfc3a9037e07dc1088d7887530ea46d841bf87c206fc25d8d3e87c30ec425c8d288763088425b8d14844307f425a8cfe83fb07f42598ce883fb07d42588cd683eb061c2578cc0830f07b40fe8cac802304ac0088221030d07b60fa81ed19310e0e474838287330bac40b882105c20e62167c8430a6204ac3568553059d0ebe52f8646870f297c282423594ba1a5a02dc23500b5096e1c3825a826f0e1c09b433f89360f820a8c49b02a105b60b684cc831305b46118189076230ea0fac16d03ea0ebc61242f585ea0cfa262c4c5067d132617a84c88a231314264450f9d323aa2286ce971d51142e74c8ea68a133a5c75345079cee3a22281ce771d0d1406722821689ff388c71b44f59c4238da279ce231c6913be7108e3489db37dc70744eb9b9e3792274cdd11bc9139e6e78de689bb37446f344db840236ea0c9cd330325136669a819289af342c68f44d59a12347a269cd0b1a41134666e8cf28017002c66644cf8016332a266cc2303e905b6266816d17f113365fa8c0e83bf3bec0ef42039df2077a0fdcefb1dfd07ce77c8efe82ef05dc65a41bd82ee32ca005c177001632da0bcc1bd193505de26681f3040607ec0bc817718c513360de8c9e899706f464e41df9dfa077a0a0ceef02810cfe76f833e89933b7419f44219db61082263ced908410bd675a82f4898b3acc17a43bd9d620ef21daceaf07790e9675683a4842f394c10b42159ca20852174ce4f05d20ed472d42e985d2399a261ce13098337fc25fcded097b375c1facdc107730ea46d642019afe08020ffcd7d03fd07e66bd81f8876f35dc0fb43a984220edc1dc8d75075236121dcc3b91b250ede1db8da0832735140c941ef9a8607ba0e1cd4103850eee69e81be842312ec10883bb1a760fd46a543bb8776356225dcd250973344425bccfb096b3394259ccd3096332f4257cca903fb07b464a41f5987206220f6c3b1095e07f40fa8c5b186e07b2257cc85190d0ec661083af97ea302a0b9cb8902e5086e5c3817283bf086c0ef83af1e11077e0ef8f108437086c1d883af1e0d0ec60ef8f0e85eb0bd476483b11d7d0bd617a8ed2877b0ef476383b11d790ef617a8ed0874b0e9476283b11d75) (q (ReplayFast.packedGroup 6 0x190c53d468f99721a3c65d45c18b8229ea399cdd310423752398cd1919c212ca397ce791cfd14ee305853a81f3034c07c84568cfb282c3354239847229fa29dc6830cf908e629d82388dcf29fc44686e68d0b2a0c0b286848e5b172c4e682748ce72a0c0ae86728e5718f411d47278e4e2a0a394c5cb07c626b2393c41904e91c962038a81137229da391cd39045634da0bbc177194e32ba2e5c5cb139a2a0a38ec4950e370bcc2d54719887e2cfc19747158bf6180409047138aee29d2388c90915011c3e2ab80c8810f01dc04383188e07024c0478318845f29cc08d8253045d1c0653b87510cb509d6541847904e91aa63548a7a8dff16142c4811c83b7076c0eb8a8e8dfb21f459d887e8df723a446e83548043008401381c88df3324c2578a77198633142ed8ca507e9194614086508def1da42bb874a8deb211411246f3881e38b2373c7970b3119461af83548c7f18fc054457d9d3e0ef226bc7690e7d134e26b84d31a1a343c6828cf915b233da283ca7b141a038a281ca1b14f505ee2c2858902f500c605b8740805b00c453b8123005a047401f857c85bf2a0416f8a911422125a10bc2170a0d07e610b85028387070c0fc41bd837a331a0bbc1771991141e32885068d771944742420185d238a471f41ff83fe16bc1008dbc8d4307fc6dc465383fe36da174c2e90ca508567218214890328dc2408a7c84571a8453d8763045629ca350ca770ebe29ea2f8c6a90ea21d022c8c0af0dcd004e00985f0815302a435d40a7814e164233ac0a90d4119764158674834b0694541463587fe197228cc18b0c6912ae48184aa8a2b210428a43d58d4a14d428c4241950611e41ea401184822a02006c00d002111a61ad846885f30e6c17c4587907a161a2cdc81706d620842cd400991ca00221e2ca8300fa02441e246f18d46189c11d4537906214da0d4c1a7035112be26584ae893b127453e46ef8fbe1f7408e443d941e10f2376ca2d08791bae72082148dcf1b9c54045f1835a17c2374c39505491b9e2a28631092d1b6e53b84e30cb51ab6315823a8d43029441487b50d7519d650786a10ce91aae53d86ab0881160e3568a80816f02dc2c18a7287230e44281432d865a103c53f46d9918a29fa36bc8ff139a1502369ce2d0da3194c71e82e88d9f25bc74e4209841229f207cc0f902410cb6712832d1c4d187600e801b0b6e29cc30f8a748c1b2a0473c8e7f1d2a143c28881410c1a0b8c263861d07691b363b48a748d93285422746c78e862ca43a046c5859a36fa35dc3410f26126235acdd315d63752266c4cd0425082e3a18741031e2ca410546b1918a22f2136c7b904d906964e681a481bf037c53946ad8c6626e41974591847e1642355cb2306d91a6653e8cf708261a5e6808d168d270f0c04483ca851329f406485cd05111a4641c883d0239155641e855508650be617c827f849e09fc2f843f19a3a0fc467b8d008b9f138c0b444a38946173c090468d9a1a190c68742a985522b74153468b9c623a8c7208e93042a1a263288e828d0f2b7418b416382c6176229dc53b02411a16541840d07851a0e1ed896b1505163e2c7858d02391a062c7867a895b2a04256843e8cff1acc33aca2d1409052e0a5849687df1da41f7416f8cea2a02042c08502dd19f63038003023d19ee3a887408cf31a9c5078a048ceb125c58c84508ce701940b546718f6a1262337ca0d140919b62c58a748cd724045148a048cc7240433146698cca06c2333c7510eae06ba332c4ad1501198e5148291140919866df8ddf1b5612ea201c03d08060a922c3c5870ae5014e06d805301b90cf62f6833c8cbf0944156465d94ee2a0431989c108a5196e53b86331372114a32cc145183917f61518ae50555166e09d81208b3329fc2fe848284372a0410d8e950a1e18742cc4179883e329c53c8a771926176c0bc8caf1985140610d8598898b086c262439187221402109c59b0722084a1d2c21b07490ba61c882e88997107c26543b78b5e0eda0dfc41f0b5e05cc0df8dc883f316bc0fc43b1883e05cc1d88d2c83ff16bc0ff44db8b5e136a0dec41f0379195e20f817883db05cc20f81ec82ef107c0bb41f7883e16bc0b981f6897b05cc20f85af097912d620f81730969088620f817304410ea60b985af083e0ea2108c173083e16bc1088dee893705cc20f849a87c3107c0b983e08cab05cc20f83b11a4d07d620f817303e9061e20f8173030d051620f8173028907f620f817303fa340a268c00b09a1144610d851085eb086c17a44c9843613221dec21b07790ed610d83b48a0f166c28345038b36140a10ac3910429085e1c88e47042d194e2cd8e728ca3166c73a464f8af615fc08e464d82c611ea325c165041919261f88ce119d5191e4d989b71521190e38f871b0241190654181210a8a1eb416940df81c22a8c06f463f906a20dc08e4635881a05840c842db9ba60e646ea403985b600e41554085810a29ea314c287051a046a310ca850d6628b4221461f986a17d4619461d9d463a941958e8d1d21186e53b84e30eba114a30cce9b0c0e3a7230bc173083e329c0fa461585ae0b64547461391ba22f2270c4f709c205a2308c141098e0b8c306449d893a2c8c1f7429386aa165414982528c1725ac1ee8a82899f1d4453d400b883e133c3088ca50c1e182c0054611837a) (ReplayFast.packedGroup 6 0x5fc08d45c98caa0eda2e2c5c90eda17141be826e8cfb1f544d2463f8c7e19f2436c69b0e9521ae10280510419107e20f81b290ab345c25b45d585e61752398c8550e610ec67088e188367092c2a281b302410ade15b867c83470bcc0d141c38762070a3d9c54509151e9e3dc87a686c7343468783630f651f8e3758e8b15062a0473c832b0fc5168628485a090d30c3c25842f181720bc2433cce10ca9194617986508c7723142bc863a90cb1c94394886391fe2a020d9c7af0f2e12220d8c1b3154606c20bcc1790f6d1be637c87b690bf1d1c58987408f7f377c3df485d8aee1da4418485b866e1d1a42cc7d90fa61dda42ac6411a2d214e53c8ca70bb607da2eac35f06a5166e2cd87e485c70bd436881411cfe0b8c2ea4809986a30cc40485b6909f199422d484d8ece1d123d6c69b0f5921263a9864f0e811eb637f84d68e5f0c4425281208c83104c67c4005800a1c52263c7ad098d08666868d0f04321cba2adc55b06ed02c605f80b10176190210ecd0d1a1e1a3410e82190811211e6868d0f043a086410f402f805e036a3ffc9ad0ffe207a40dc7d5103d089e3b483ea83af075c11347d78d763a4a0ddc3cd03751ad66e9881b1ba91a7634e87d6890b374c6ea8733083d09ae13584848d3f324c53b8a79194e176c34f46618f7e1ad433048458d9a20f605b873e907302dc39f48378da6086a41acd2f03dd1cde74d87371d3920c634d87530e8920961a089ac9047330c3db481f93522d044d247118e4a1c444d6465f85aa197a40ec5350c11206614787c4901737743df480982761c52400c1a10a891ffe14787250f891a7e1fa830e8c131a7c30447fd89fe38c41c886eb0fc51a2e6f084ef0f520e4470485091c3a1a2a3fdc30f19d9108618784b285c73a441718e9f074a10823fcc3a50fef108417147838f0612fa25cc4b9076e1fce25d8763097d1fc66da8dc68fdb37743df8e048fd71514169468b8d1614023f4ca0b14091f9e69581c28fcb0ab455482aa87c30f841db47e38a121a242d0c5a10a011f6e74d87a11d39089e11381ae8faf18f435647d18dfe047427e81688c47188c31c823a870f0e1c27847cf8f9213023e6c75114f51f2e08e83d58aa60f5233cc913145219e23e4c4bb097d1f1e22980d50d55131e40b84c685e302b4125854d05e11f161b282a48f871e5c4a047a786661e9a1d3ca7b14360e9a386cd0d0e1a343a3e0ca7511ce155c21a44a989ca17bc2544381823a048c1c047b38e2e2a423c8c33d09511e3e3c78a7a8a8323fc2a0478f943618cc35547858d521d0217dcb1d05f509ae067826a8ef714fc05eca1b01791c8e3918a828a271e4c289472f8e1a047a33ec82b0cf9112647584488ad3209c2b442fb816202ec17d457d9d463a442be86108d732a043cb878484731b9c11c463f8d6e1ae419982b70f6618fa31dc6ef11c222f217dca830a8a122c17d87ad0c760482391ca33034916be09c8120898f202c581880e883f205c09043b98f72239c17bc55714661bf2174c4c705c5086e3c886bb0e5e086a109c2f70f1e1dec174417385ee1dec3c78723042616bc0b9841f077238ea306c7910c19185e3c7877b0c2d14063c88500897f0bdc25f41bf8f1e1dec39181be87631dec3c783b089db0bdc27642ed85ee0bb20f6c77b03d912f63bd878f097912d63bd878f096908863bd878f04410ea617b878f0ef61c8c1d4449b8ef6126a1f0c77b0f1e0f8232ac77b0f1e19520fac77b0f1e07d20c3c77b030d05163bd8144861f1e3c18741fd8f1e1dec0fe44d18f1e1342005c78f0016337467a41418f220502171c79105c51efe17b8df28f7b1e3c66d47b78f1e33623d4c2f71be915a63ea8568860f0c1c21a47a791ce13f440247a5950628cc47f87b909151e8e542845f15ae10da309ca350df916fe2bb833d0b7d165e38385968ad323142c0861284230d942b441f78f1e0bdc3bd81f7097e1e5410846118f22132430847a18e6e04e430344ad8cca125c5a084ac8f3f26e44d3479d941a29ea25bc4b703851e6e39289a68f332b84151409381261526036811e88f71da434d854882af055c0a4847a8f2b1ad46df47918f222a0c7748a351dd51e4677484811dd50bde6f482f71bd220bc6f542f794fe0bdc6f543f19a0e0fc207dc57714e903d607d80f48e1b1c3410e8a7c8f1f333c3548cd08c9329f467c8d050c91009e013811e86373a44716831a8f1b101c3c2478b916622c417e47898d123a4a3c3c7d10fae04723c2ca8112ce11423c1c4bb0f0312e41db4041872a010453b477f9a1a0864687477d94e6020c1b780de8eeb16043ba4499823a1a4424c46598cb21dee5f880b717e51cc66768d010e611de63298dca8eef1a8c352811c8eeb1d643a147738aae222229cc71f0a720db2243c2d31666121a3b8c18b031a09321aec37506ba0d3a3b7cdd306d637523b2c1c31a2e34aa3b1cdd30b363752033c067023d0c6e3688e7e80bb0c4c02e831a85d31c8c174841f0b5e05cc1dc8e3e83871c8c0e143b78e460eda0f7c72303dd136639184d883271c8c0c941f78e4607da25ec7230979084639182108ec30b74153475f86de29fa3adc2f306be0dfa3abc46308ca076a0a1c46502851d26021804704091cf62bb87530e951cee48686ac8ba3346c1f884130ba11ce648683c68e6f1a0c305811e8e6b)))) (q (q (ReplayFast.packedGroup 6 0x8fc13184e3150615c4425891a805b00b41cf839307420e8c1218a8314f62a043a8853f074e0c1401c867105e203e201cc9b9072900b653d8751150214fc1d38a85092a18cc4dc8411082a2a045428495137229ec3a8853f074e1aa450d86330d5629f4131877107ee18e43168635005a05d44cd803888232a0c48d87930c72186c3bb43958aee2a0450d8633065e18bc3c986ed09c61dda01cc7930abd003e5428a7304920c141088a7b07aa003c01c8a7d15020d9450d86330ea226e448d845301a6115c3c983950bfa0b74208849514f6105409c82f101c6153429e821f0eee0db40ac81e10b1203040738675085a1dc40c781ce882324740d940f984222a0431989b901a6158a01cca7b07aa29ec3a88a81137203e2007c30506ca00e410883cf150a12545408a7b143618cc3a8841515060e4c4dc845301a6115c1ca87c50bfa0fec16b800f14f61d4407c8a80801f29f423c816504ea104412082b30f4210fc2a38793122e003c2538771013e185429981e503a503e607c87690d361d2a124ca85092a2a0453d86330ea20c1420a8301104e0fb41b288ed0b2a237c05b80b30d361d0c1988a7d031e26e431c8453072a17f415c82b1084e0924338491d950226e447f862e87f30bb427743cf87f20b641e74671892a094c338491982b2047a481c52103a523be129834c8f1f14d41d347838ea218cc22b462f950218bc4b48376840714f41014669920619a207cca8114f61e3c3198a1b0a7a0ddc08580f88ceb22442a6823d1231158e5408563058d19c614a88ed04a918b601680a70cea23ba0c5ca7b0c5a115c07b845c805b29ec29f8751074e1b6c3bb400f852a003c3c1867104a6046c0c5802c858f2a042a2845b0d720b1a19cc61b02390ab630a833905591e4607c845a8ddb29cc3ac87908a831bbc2a041f188522c4c0f8451d950a1acc3764305860a1472047c1e1023d01de04780768a3b2a14540882b0a3a1a9c53d447f87b20f4c547407780ee11b221eca850d4e10f2208c47f04621042182c2950609246e54089b9143618cc38c430594f6069c182839f1502286c2c1491986aa23a41374305892a0c12477c7bb0e4d00b6027802c8f9708fc3e54305834e2a0420a89b914f618cc50d843f065e1d4431c88ef01a6092c53a830514ea29ec3a886a911bd0c1659f8a831436069c484890d12160c1437f847b14fa090412e86070a7a120a48bc9170b211d2e3a589178b120d020c5c18d031524560b3819092231d443a341898312243e30788228d9f1b3c74d49078dde22f247ec379069d239624a80710746239247dc7d50dad23e62a285469003258c4b28800886f0f342154305861a0c1421b48f794fa11e40b282048c9729f423c864a91eb1d44479c7770e8123c667586978d2e1f9a31cc3ff038d062625781890f6d05f63b4817c8b7b18e42de48ef950202e405f862f01f210fa0c5c18b023523b6027851a91d7242433f48e584a60952471c6a70ea2237a455cce119d622ac53d48df8e822c4c3a347338ea616043a046ab8d5629ea251cdbf09d6139c6e98dd50e66372c40b86530946235e68b81ee90c71c9443189ae912f217460442d389162c74169463d94fa28cc31e43878ca6225a0ddc3870375235634e811c91a702bc3188202906315dc41848d1807a0d9406e42e585ca29f2465cdb51195233e6f084ec90f7386443d48cd8f02104c53d48cb9b8e1fb20efc7550e8d05060a081de918f1aa4353845485c70ed41714641825a094a25bc5510855070e25b864103850c262c58308917338b410a48b78d42372a45ace2f0429050e1148142821f043c21548b18b1a0d02457c6a906b11f8e1c887e28ab304742ac862b065d22b634d859708b91aae29f87530d5522ae25887308f0707a4131467183d6098a334c7930ce10846145821084071a6c2cb86d483e707cc10142fb8cd21102058ca8305f602c2187c30f09661e0a43dce311c5a1bac43d46998d321f9a454cc350e2a30ca453caf5086d1dee53d86a30ea61dea04dc09b151d229629682548a27242c289489f828a0fd244dc7bb0541225e6e588939bc21ef2446ce110981221e12681e290ef3a047488ea5076a0bd40f988770405221601e836501b518de53a87150b2e13ec0f84131986a04c46194625921a1abc31286370475220e34d873c9103202c3df873309761a343c0487d842a085a43dc6d1043521e67408e911d4a0ed417a814103be21de3fb83a51d4239e428245a58a7a169243ace1f1c61159651885648fff207c3ff87d9068121ce448888486370c6c74f48679d3614ec74e47a985f208cc08d46238d76183226cc9170d46188a0ffc4d903fd064e0c981fe89b7136426d41fb8326136a0a0c14103f507ce0a081f289db1ea427648338f52382a3dec7a91c1106f60de87bc82ef05dc3de41ef9a6207ba3dbccc50f6d16463548740895312a453945139052144a054c0b90b21029e05280a880270284053400f801e004a40ec83310391a76482869c895b12b45404487890e2a0a394c7250e51146628c8a7880ab0f3402a414f8cca053a0dac7bb0369024e0308092909f213c32643b790ce0eda31ec63d07dd001661a8c33000a16da438c2f306c21652366c6cd0e890fbe53e855707dd12fe25d84bf1c0d02f605e8a7a90df07a40f586288bcb00ec2f246558302) (ReplayFast.packedGroup 6 0xa3c141881e82b305640ea89108a0f19940d541af920229ec2838a0d11f103a653a854d086a03a443f40678c421c943cc4051928a116a011ca7d02ca008c32588f700a2019a01dc03b03b206ba221c44312322812228c4ad02de114439281aa930b033440741058aae238408245cd94fa1da42ab85cc8f331e644be49838e6a0db24c0ca8508f20b9a443c887150914c637787770a611e6e1cf83e50f35256e2a6854485ab0b544ad497d8e4a1884152420f88a22c6c233404d94f22444290804d00be083a4bdcce1038518be107842f0c5d0816102820d00a214824bcc2510fc91126517876d1396112221cc439150921b64368e268cfb273433e45878efe0012204c77f08121a322b9c8430ae504a6094808301b114c6298858692e71f7c0b4478f94f61d443c749719c22103c70c8e311c5a25b637586d112d7085c31140f18f0e237440240ed81da03c41c649618c66114a19aca7304561d4419a80da82bb05741e5495f9b8e220640588811ba912c667084b112bb196434f45838e1a160a2f1ce930a16178a4adc251055515f6749857c92b329d4473817c92af1d4c3bb87408b07104c3468a7d00061dfc08f4069950223fc2c1402780d2009a488ca79039e2abc0e841258ed21a6c488409b80520244092809a8f9b1aa43e688de91fb013402f82068b5f177c2d7808e85ef0a0447e42d3869e23a417b409d85a62a0a04dc09d01351ec608e87b109311eae35486a703c510e648484388de31eac37e415b8642000c2ce406780ce056c08f45178a2e2a1233fc2910cfd189e2408a2d05cd145e28b8439941a10e222ec6f10c4e1b7c22e4955825a1bfa4a6c3ff007a022a493c2f3092a22222ccca810c6626e408544838906166404280da92330d6c505846105e629fa27cc4f902d1234e007863914ed22864a382da8fc739e470f84ff11321f8a408ce050a03387c27f83910a1222842804209809a0822136c28104d90b76402881102d20b7449348d1922627344d248819016220440b8dd2915b1b44446c88d1c5d229e53a84e30a9a03a421445138fa6144a442ca85114e0d623f4c82b12121fa237bc6a70ea6150a2fbc1830bed12062408a3515051a5605d80b9115229d20a8c151029d06f60de8cb902ee195c6498c9115aa32ea0eeca7914ee077434a41b994e600fc0dc41b794e600fc0db402d805a29da156c2830559171607e85c48d67246453c44a78ed2129a0e1c1c314f515662ac8a808c77209c31d46138d661bda0fac1f50c251d2e0fa874a8317062c53b4883817e234a431c8ad14f51b3605b86cc8f4f02843d3448f891e29e2398c73114f10f3e14183ce905b2344539417d82fa29d231cc2830c710dce1ff886282870dcc0a14711910a29ca33cc769110519361ff87108b5b20ac33c444b873a07a432642e7950a0b9c22a4439950a112c59e843883e307c453a4297852e16b21eac82d07a916762ce8e249297006400a808e928f007c00d808e927f1a9c3a988de927b00f40d5466d831e1da410240758a420732039c07300ea0f0a1cbc66d0a8506ae0d58a7684b309641cb47078e0e29fa49dc6a904b227c422a45e79466179a09dc13b064124e6127825280cf073c01180668afb2a0473c857c926f02ec498404b80b2012c103493591ce29d2189c1a7062524ce1d484cc8b3b389c196859c8afb39fc2be493194ea0cf4090854d085124a63538a0d0895249e02082a68afb2a0c745832b0af91c1e127831289af1acc05b84d68c6f1c1c31b492594ee1d7432d492394fe0d8403f83128f4f27343d3492187fe0aa248fc7530eee237a12fc25f1505246618f81cf00922462011c1cf0046064248ec743164a1cfa355c6ab1351090e121891b95a2072228ec51d150918864dc803d14ed147628e8b430c4111363538a0d0899141e53d86a714f618cc3a88506922f2a0c0d6825f84be1c9a48aca7d0b661a6c17248c39c3e13fc1c885090a22050417483b511433a8c74986890dd622661d88e328f1f1e3c53d488986b628343d1486d913222845484163950611e40b1484b84b228b422a4771881e37f23a5c6130fcd133e0f381c88883021426784408cdf1a9c337462f80b218ba398c1d502b2073a335ca0d107619aa376c1cd02ce0c7c53e876909391b2653c8183082a123a07ac0e301ea0482131c26315091aae5a289a6824f049c06c468794e60dbc029431594fe1a1c18a462f94fe0184343862e8313132c53c8ca7195e062233acceb0c92341c2e8467191ba1f543dc88048c5f018402c831483c3078453c434b84561aa43a0404591d223841a84043808601141a5462d86661f4230dca7714e600f402981328c2719642658caf104633b40fe873114f5075e0eb8a768bc73a8c1da861088671a94219457194f2073c34985208ac726e44d341c38442070a2a3ccf90b91138e473854d111106c60d88a76894f1a6c39f408f997232ec53c85e3011d018e0368063040d123e0ec8049063d109e3dc861288231ee44738804872b230c364430591d215d2180c7bb0785003e14a800e858f162c07c426388f209ea124c69b14fa123c23b88c68487063c48a400f94ea29ec00788e281f31da443640398b1611ea016c0d3058d003e5428a8114f618cc007802d14f61d44540800f0a7e0e9c3548a1b0c661aac53e85770ef62a1424a83010492)) (q (ReplayFast.packedGroup 6 0x1de407e8a7b0d3600f414382530c520a341b28a750cf21da411386b710b60d4406d840711d226ac53f86e50dc61bc431b40fd9a462a046d58a770bb62a0c0b289b71cf2338453d8c931d1a04ac67c8a75183a227c21087e71b66371c27688810f7e26d4177802b1c220cd470e88df09fe1a8c07e8a7511ce307444f84210a26103c37f811d0c5a38c427e81f9034207c42d085a70d12302406f82150b0e17ec7168763097d03f66fe8e05113238640fc87b114ea239c27e8589034207c448e85a101fa141c34447b18f621e3c7168e251c4e22740b888a3117126d653d8a8308f200343368a7f1bf62474702858b1c3e38e427f89709173160c25c47b19d1a085434486230b421b4474e8e39125a1ec2283c6f9117112fe25f8e18845708ac28341a983520a8a4d6c28b135a246454049b1805623da4d6c28d049a0a2c4098a8308f221bc22a839f15020f1a409c28b139a0a3c54088ff13491c861ad8a0d06b11c5e32187170e42204c54849ab94f6021403f815514fe19dc50d84a08c2b120423c848a88ef11cc23b86148f8704842a287c293471b440ad8e2c934329d460e861f0935267e411860f02892676210860f096521ce2a688728f071e0c53b49998d5e1922448c98502ee39e46fe8cf9028a196425986491a021f9c41a88b71b66224c6e38e1d101613fc70283911132386437586890c1a1b443c78e2d0f920c842e087808dfb239c37e46f39cf2130c71986f30dd622424cbc6890c19224634486d10c191a5e68088d6808f36ac44987bd05b6371c4a3877f1b661fec34b402f808e00ba0a2c1450f6e329c44f44d189a222424bdc6170d5e134c34789969067185c35784d30c92265a0f6c98503d91ef66f187bc8f7f378c41944ed9bc613b2350cde1106512f625e87be89bb1a8426e49618d423732329c65309b925763298dcc83df34640f747e79a321f9a0dec1bd19dd24a60de8cf0801706f4005417782ee33ba357c17719e1185e0bb800a8967185c25946598c2e33b2257c659095d132e32c84ca828b0514257445d8d5e1172436c281130e0d4a0fac86d14f9008e0118a7883c707d44bd415d83c62a12031ca7d1506018c0ae47b18f0e1ec20e1c1f5038517ce2f98a74866b1d4c19a482992522a12183c30714e907161e6818f03891e9e05187a68cd320a43344735815e1cd24a5c8e10d2222f22e8cdab12251356290831e832729dc3a889608313348c65381bd14fa33dc26a8659032606242e8469f82f2329c0de894b0cb21a7a466cca7037a05e44668d23032620d44ae894a9123134c4484997906a064a448c891032517462e888349227244c65381bc89271f642494985828a132a4a5ccf119da0fc248cc909078d124e27e84929227348c48981fa8bef0e4c2fb468f94fa33dc209891888131c344a5868f0811244e00584d319c233ba466c00b19e2134a2e8ccf11a0a17420c2c185069d20c63b4883089ab33dc53e800b09aa134c2098ce319dd1e76541812d02c205fc1ce83330bc615c203bc3c500ee0a8a35bc22b11bd19be14684068443202c25d82db128e0eda055c221015519366df8dc70cc1151e61a86051865101e1b08287007a08ba028c05114e615dc53a424394f2063c0b38242856f0a042ea405180a229d2055c8cd0a8d01462c48051052228a44898a810cde29ea028c6b7025a16242bb8913130a02dc314805101560adc540405194fe217c1158a8100a2238c53d405186ca29dc01e8a7b0f3a1ab43158a79046e19342038050930b26142bb8a74930b02dc53d85ad14fe0d8403f86a7066a217c53a493d89861bca446ca810d5a18ac4a4845a8cef08ac332867712791cb63968a78860720a4181483f834e08422e4c03f007a114a2bec57d1509161e3c085c90b82161a3c7cdfd09862232367c98510090c4653e869b0ed20c422fcce9b1d3a25dc34185af14ee176c53c41a19d363a744ba86cf14ea07c421580fd03422a442fc86188cc3198440546d98faa20fc17986d9117916fe3a9853f0b7d1d7e4858a7b06821ddc3c744bb90161efc3ca84ba8e0f021429a875f0e0d098654182610e4d147654288430a39258e7468e1d09fe38cc1c886eb04361a2436885a11c5a1774190477394661dca09fc963027d1136514844c932b28344424993851612541fb44f989be13e249ec93d14ed246e2408a2905cd1cd605f87348bc7172c206881e887b2a14415843c82eb29dc4dc81748323246c0c8457d8726260218cc6890bc5018674585090af9016603080590631236e484838e912319d441a45f38be6236c2144565834e1f1204ec09d1505138e44884e283c714a40f143678b660d9c2b2415982b229e201dc03b14ed12663da8498827704ec2ce486d94f22a0c12082750112008a37cc86d1c4913a6480866e89bb137427487951b95120e60e81450df21a7c241498f99c219d21fac65907e9220e3a9853f1436220a345c65309d6372c176868a8c7b18f434848f199f2338469188f08d63209c358498d995e208a25bca750dfe12dc08e498b86ca23ba455cd231069083e1078a80890722ac69187e686cf1dac2d942fd85fa0d9c241498785760a9a11bca770c3605fc0c082368e331c6454049458ed21d1248ccd051a35244619886388b5f1a3c2d7409d8a8a027247cc81d0d3a1bba3ccca75038a10a4177866c83ab) (q (ReplayFast.packedGroup 6 0xccc3a785e30231081639586a515061a8c19989cd103e2a020e8ca7d023619540af820503a11fae0ad84cc8fa3202c3df4313841e0d6c18947cf84a621c23dec0b70e810e1e3f083868f6f0a1c297473d8e7a1b423d9ccf91b56220467084208f2b1e5446147b19dae38446fe8e05026d1e563818e048e571d4c39541ef99f234042da81ee8e9f29dc4dc8633078e1ce448583388e7b1674716472b91be29d2388c7650812037228fccf90a3e29f2381cdab0e051c3e6d98592834333e453e8dab0ef2011c0d085df01ba36ca381c70312be177c21047039b56371c4af880b11421082372c4fd0f95042e00c825481eb249c22d810b01e901863758e050d123864369806088b31fec22c43c1878221aa371cd010dc5035e54180d70f651b8e21085f88d5b2834331469f8a261f2a338c16508320462333c68900c117ee3e784cc8bf337f406e8db30b26257c283459392c2068228fcce10b26147a2faccf91a0229f446b81ef081216d667084208a3f037420487648a0f37f440843878fea37546df838689cf1da443544bf950a24044144475920a1ab2161c18305850f060b38474877f0efc1e0811884570a3c4e689a4814f1f5429b80a715061eec1c9868482db29ec50d815502da08ac25044b3873e0f94392838e896312cc3c08dab0f9222840fb44af9056281223ac3930fd62a02238ce11081e38647188e2d10f911be3e4877f0e1a1dba234c9a31cfd116668080dc863338742798e3107221bac18c42a388ea11c4547425189860bec719821503f20c62104ce331c5a080410a896a83b3348c53c8a770bb605e43fd84b101b902464e6867080fb007400f89af0e4a1884128836f05460dac048807d101e1ee40b5405f80be0822097c5f5025e29ca035c1d9009201aa214c65514f1101e6d9895c869b04743954221816e0d320f1cdab19f229dc64985db076e08840f183eb9b6a0eea1e4c9f111bd0a76145836505390bee49e878e85d72a0c2368af507910a7624a88ee84d31da43874265801e0a5c53b425b86b626520efce9b12ea3a720dec3ff132506d6467819109d906a62bb874f1099068644987bd03231e546e3417b8c662a020a9c6a9031e1cfa0a8c4af0f6e329c1fa414f95e20d3a02dc287051a21bc14783650c520934129812b00f6204c541847914f629e40b28a7500b60e7c4738a81121a242c1a085e30f5a1bfc3e884fd0d26090448e80410f32063c33685a70c9600ac03685b501c1016e06f828f10de0a0414388130032123453c8a8302ca11e4540805b029e29ec353828105162a041e38a77007a037c1478287102629e453a8a8302ca11e42f1838f0d6e1a4c12082750e4a06ac0da806502a209920a7c4590bc6090404f846908de099c0a6405b851600641408a81078e33840bc8ceb096229e453b85db007a324c06f8ca710de18a4146824d050e094c4098d23068a38e453a8a7b00f636fc1b2852b183a384444f80dd029e0a0447386290a560a2c54083c714ee0a3c541816508f20a1c146886f0a26178c1c7885f04ea053439286a70d461ddc3dd826908b21bfc27e805b061a247440682a3031e0bac02a8118829f053c76b86a710bd053e6918ca7037a2a041e381790cea20d445b85d109ba29dc2ed8c931d5637f41768dab113e348c6d98dc70f7a04dc702880b0cc222043b184210d2a33e444b80aa826f39e470e84ff07222a04746814e81bf3384140828b0032329c0de8629051a09344098d23068a38e453c85d11d1a3aac6df8431088e2a0473c8ed7078e29dc64981790bb619d4675883509623074708889f01ba137445b8153051e0a2c1408dbf0c5204ac4098019068a38e453d8ce110de0a34126828704a6348c53c8a75150239e42238ed7078e29dc2ed8365026e0bbc015833502f233ac2588ca71926307444f80dd0ba206f433a883509ba22dc4738e8d00f63aac289881f071e217c4e889b70d361a8c3bb8dab19f21bfc3e884fd1b66108421481a11b8e22042d384ed0f7e302406f88c30b0e17ec3f98e0682a737f449182ed053a36ac6e98db31126371c70e880b09fe38141c8814f9c32226446186eb1d363a742ee86230c16268a09bca8315020f1c670817919d612c46918ca7037a19d441a8a770bb6324c0b28a7b08f201ec6df800d0cda307444f80dd116e30746fd85d109ce0bb454083c714ee176c6498ca71a463aac48e85771b5630246d98dc70f7a04d440586610ec61a5405541359bf629fc7028e1f09fe25c208cc19114f1037667080dd14f503f627783911d1a224c70e89631c6238643758e050d12202c2d08dc70bf236cc210885481bb1d943f3841319f2108204cc66705f5021e381808708d900662e88ce1135a29dc4098a8308f218a4437828704a60a34126807b05163aac1408dbf051e0d9407e8a7514f61a9c4d68a7710262a0c14382530c5221bc35b8019031e1da453c88f7127e00ac388401994f229ec4d68a770d4e1adc146873d080e29fc507882b0c520a1c12987110056021401e836501ba204c541847910de093403d828b051e237c1f581df0e7e1d341a8817b013226941c78a0513a2272439281ab0cee128408c86e5152223dc28f8605045a053c0a9825b026e04d400c8029035103f676b845515020e7c3cd881f0ad60e3c4e88a79194e05e434f8ceb1b56348c25888350ca6) (ReplayFast.packedGroup 6 0x33dc1798e391bfa17446d5825b19c2166473c8ceb192634041fa88d70842194c42a82ed1b661c3c279839104020be43e78651073a1574474887f0212052a100cdbf0f4e371c082880b1dae381470f88990dd61a2430686d11c5a384470c41bd94ea03ac47f867d0996176c2c58ca7195e208c3578d2301d609dc76b81bd11fe29fc6fe85d11b560f344e688fb0f72324c1fa87fb07e220d432982ed0fe61164387829112d20c842798e11183a37f460484cb0bb6329c65788230d5e324c1fa87fb07e220d46d584590e1e387473c8cf90656259c4b4868d064222a40f18e311c0a07e470c8e2d042a199c6498dfd1b56302410084c119c2214a148c4870916246c1f4824312390a260c183f307d2253426a428594fa1fca0deca75050a29fc0de428594fa1fca075ca7509f603ac53a41bb818206ec0dc41d39d5637f448c8c93194e214c25e8e0709821e3c10084cd10f1074640f840d0306074a07ec07d0a4103ae53f828505e603ac6538a8314e60dbc6d584cb01fa2a0c53f828505e6096c71c8c09099603ac6538caf09fa36fc73c8e8d14e60dbc6fe85d11b56176c41186af03263aac14489b91682324c1fa87fb07e20c0423c81650546348c4c088c7106a33840ec86531b661c3c17681d105e619fc09684d700b616aa0e8ccf90842257c7028e1f113213fc0fc86eb0d123a4c2878c1d03a202dc2e185ab06fe30d400c812d05221bfc2b085150d1a24b40fb8e9d05b107465398725007a29fc1b783cd07860a3c3ad88190a5a022c0598527049e07421e1cb4105c50c0653e869b05122d045418a7f050a0bcc12d84fd14e60c0433f812d108a1adc33785aa860337f453e8c09099603ac6538caf0bb6208c35782891372324c1fa87fb07e217446d58cf71a02128c1768dbf0826235c541828503263aac71c8ce1084221546d9870f094e371c2e18c35183a0f8425d87b081fb29dc64888e302a20fd476b86af19c219d4675830119c229dc3a88a8314fe0bcc12d8e391b7e39e46fe85d114fa33dc209869b0a9e340437d822511ae128c3d98eab0ef20bb407e430185462602171c5270d162692144c289150629fc23c87b303260e3a16ccea30f1e0b8a151c39b073a18d2144ca731506064c53f82f309fa0dbc14480b70b0a0dfc1a089a6851329f425340fd94fa1da434d841319ee12042a585cd1c220c8424280fc832710340c9428594fe2a0c0de858b14fa129a0dec7d5037a29dc14281650512162c0c7891c85131a2c40d4285881a064a0dec03914fa11e43d9857d0f3d064e1c981bc81d72a0c53f82f9083229cc1b7819315060f342c580eb137229dc3f98a7d0ce2063c48e41938ca221c414082f3131623a41ba8379016e159c05980b502c2064c39289b90c420a9c53b82b105b205fc0a183c303ae0a8a0c9ca8302c210641e682850182064c08c818f12390a165418161025a0bcc12d8419079a0a2423c816308c2260412f87ab0f66027c2328291050a2a0c20c83010bd10a1622182850df50a260b0812d079a29f434d87690aae25143138751051229dc148817f0dae22123f9c58b094d03ae27e8a7f15061fcc3fa880301d626ba407c05f01b103ae3d9848108f203ac53e47f3872618e453b803914fa15f6471857c8f4b12ac680454f8d361b322a1c3f50ff50f4e54189cd0f49041634d869d0d5903ae34d87690b9a0fbc2a7812101d61a44082428594fa059432a811b109e19ac4b783d30a66150c09e874d0eaa0a123d9c39f12120b9a32ec9090cb91e4670c8e8d098209441048e9b1d3a1774305815a8e97348c3c0472b83f2265a37dca770ea218cc07186108daf1d5c0e646cf8a261b920dec18303790a6e14d852c8d170f342e581188cd721ac4814635803223ba308ca8114ee26e431985990f210a6619882990a5916ee1e681670399167643480dc8a3312ec70244a594fa28cc25241fb9d162a0c1958e11130a185c35784d303f613ac17684ef0722142432c83f1106a1de44498e1d1c621bac3448e931d4618441de8e9f1d2239fc3688e2d1c3238144058dc71b66329c3a5445999f211620d2ca830f72273424580f3034912ae32c860f0ff511ce4c2899901ae176c53b8c910cb217d2212c999106620d4345435986b215dc53a43c18d521d121acc0610ea61d0a161c75703b611cc1ac40ed81da038c09042778d4e19aa0f7c0d70826235a0c6ca8109022524390845a81af1fec0f74061879a063c39586a90d361a9c53e820500c2146413b818d150a0e4c24a888680c3018439580d70a262a0206bc6a30dca29d2030c2050e561a6c53e8c1d031e0f3416183c10306109403084fd14e901863538a85092a0ffc541828b139a2a0447f85db14fe0d7c17986fb0d36384476b86a50d461aa46538985195e267c3bb80d71c720ccc03043c18e562a0c5408a770dae1a94351833281af2a0c3dc87870d221b3c40784ab01ae1f94240891b06d604e41e040619cf22a0c1958dbf130a348c4198999106a36ac3298dfd05da329c36b859f19260da444f859d09de0e440ec8db30b26371c70e87b31c620182161ca7f150608140c78753079a200c20a8a8106be18d43f982c3048623fc2908487027216ec2a247f395062a043fa86d714ed18d6141865f05aa010431a47119a021c42102ca81079a063c39586a30d4a1a6c53e820502ca))))) (q (q (q (ReplayFast.packedGroup 6 0x243465384fb150605b40f4840f019638e453983cd06ca21bc0c681a513160a8c05b81b90d5221120dcccf9183a21bc541819314e60d946d5838f0bb6132c657882319c205dc33a88ab04c236fc3bc8d2309a2194c7088eab15ae286c3548a73137225f46498483049e01bc0748db31bf60c9432681b5027e13bc76b81b2834b07a443788a482db29f40658e391506176c00c85d1032629d427d84fd16061b3c1ea85570682329c6918e11099632bc4118a7d08261abc4c788ab0c563aac32e8ed719ee103c50d8e8d0d5233840b68c9309060fd426e84210f0236d44b081b509de069473c83911b560eec3df8e1d1c621bac34485a10b4a18620d9ce110b26381470e847110f506963308dab0775063617f824d0c5214b20a9cca718120fd442984210c3a1a5425c413f834e00f44158909095e0f2435b873f0a4a0e3c22887550eda26cc303853d08460cea094cc0914e6202c4408dd31baa108417088171012126a077c6a908761c1c2b940cd87520822065ca8300320f343ea8a750b161aa42f18153023205941138a7c80a304a453940398eaa26dc1ca401980a2286c53a801911fe00e453b87510c6626e40698b030d9e1ee435184d904961f0c2a6888d10fd030651985570ed21a7434d8449050200f447f836506220b9438280b1019a032c27b813f0f961ed418182d306fa1d542a740b1894a286c39781b30f2e1e343b04039803223fc53a8a7300720d940288a1b079a13ec58189cd016229f406086cf0f7204b4351862b09b208ec409852d049a006c07787b9084e256c30a40ef88aa01c4008897d024206342a686fc818301442d680188163006453a83b900a1027605885970ed21a6c18882e5013a15442f5401994ea014400c8a770ea218cc4dc865b01a6115c06081b909e20ebc0d283d50d9e0d04351827301de11aa0d2cb0314ee1d4432d80c10c6626e406983d50d9e155c1a0816d8ea205b4431401b86ca093431a401980722a0c0c98a7500a229cc1e684fd1606006453e816507aa1b3c1a0812d0d46016c452852d016e159c44387e9144e0e3c41e852505c6288432385d30fde222c13e40199812132c5398051007229d460e8ca7195e267c3578b0309fa13ec54181931d5600f42ed8e390ba236ac1e684130d361da420783d50d9e155c32e8341025a189476b8e1103760a046df8ce119d6006c00c889f0936324c454875102d9006600c867509d621a467b88d7034906ee452852d0ace093422a884b037505b622e86f080370b6c00d816c837709143788596834b0a046df877919c2233c21084ef10aa36cc6e3880b0d42387471886eb042e086c3688e2d1c32381c3a587c882db374c3b1829f0a7a1c240b6414b94ee1d4431989b901a6052a09fc9c7136604fa053c4f7040223e43344039807213ec53a403980a2286c01c81a514e900e653b87510c6623ec32d8a83018206ec2c5803914fa11e41128341078e23d441380a6844b1d4435285350d95080640e88d4837b200c40d41a580a206942c5891d0ece174c22488ff11c2209c1ea858b143609bc178888b111e092c2a286470c6213644a08857120d069602883d50b160f3454187d509fa144c3678777068218ac11d85e3048624720a5c1bb08a50406117824f12f903d614488d281d709a453a405180a213ec53a40e59c3e226410a86d109fe1caa028c0eb00a229dc0d2814b14fe0394179805101d629cc1b783cd0516146c1128a7506aa02cc474833105e6222453b86330ea223fc4dc80f50e021e0c35186a5127603042af8611023a04042a68270834b23fc1e3414b94fe0394179805114ee1d440758a7314fa052c53e8a7f01ca0bcc0288a770ea2153c112414b91fe26e42a785ab051e27344d740e998120fd453984210b0d039602880eb11f629da028ca7514e606f40a5803d01d629fc1b783cd00a2273427e8b030402069407286a7141a28a427488430cc6234409687ff12721d6a072c3cd14e629fc07581bd02960144581836f007a273410081a51b7e176c2658ca7195e208c7458d231c7236ac76b8291079a29cc53f80eb037a052c0288b0306de00f44e68201034a1ee447f869b14661da42ab83d30e46027437088ff10fe0394074828f135e24ac49784a081d3068c05b80e8852333e44cc8835052237f42e8865305da3b5c75585db099632bc41189cd1a4623fc195828f135e26e473c8c9307ea0b62148ce111bfa29cc2e88dab1a46302426585db194e32bc4118999106a194c1768cf91d5629fc1b7803d139a08046df8b031c720cac73c8c1d05221f841c38dd50a0e10944058e251c4e371c193889d053636ca16ccce10ff61b8a14dc80909361162148ca7314fe0dbc01e8e791bfa17446d5865305da3aac6df85db1812132c6578823139a23fc19583730b3e26bc153808b102e26e44048c93096a126c32c8ce110d217e20d2c2f311fe00f41b7821105160a6c49081a7049e239431a891b1112051c0d2866502920cbc1cc89890b3d08063fa86510502031e1b9898680a30bcc47f836f079a064c151816513021eac02882e30a4e08ac06383bf03461ab43db8640829729d407583110a8a29f41e98a7314fe03ac47f81bd14fa1a6c188876914661cbc3d7814b05e6089405b873e82973aac26585db194e32bc41186af0d1e1294242832107de059c2ab85450826) (ReplayFast.packedGroup 6 0x33ac2fa865305da39e469183191d3a17741ee800505b63844448432594fe37ec702897086431a4c2c58a83123a063c3b480230ae21aa41a5808311fa1ccc06c43138626116a13ecc09183a051432b86af0c9220d444f8cf914fa29d4670851f1b661c3c4618e0510160eec07489470bbe1024002827c863333e46fe8dbf1b56338428f8db30e1e1e520beca750b1605f218bce1104d10c3e24a84be86071d4c53e861286031dac00442f194fa33dc209869684db0d7c17981a3008a09b214dc5770536252a009c57b00250b8e53e847902ca14a447b81f5004606b4015808685c329f40f4886b0f390b661af897885a70124338818f12390a7e027867085371f74298429987aa089c31d42938b8e20343dd872c852323fc37d42898b6e0f5c098428586b2030213ec1870f01050e1fe814284f31a6c3b4852284e7132c6578011093612ac38841d59502286c35c85450ab505263cb8370828f3a2c13440d182360cc40a4814680d71f7447a403b843e29dc01e88ff023e148403586b30076172c43280d103aa0a9a0c3c1871339064635081910f7d029605180a50f5909c654183c70bc60e7c349802284df23fc1e3426989ba032c1768318845729cc01e836511fe27340c0817f103e0e3c11587d30fb225f43bb86b70211091635b8236803b329c6df80e90f9200746df87c902a6005c2c140bf981229cc0a5880b017e0eda119c65702a21abc1f88ca70a85089e3518732844b1bfc4a2421b8ea21d0434088b1078d08266df84b084031c4c37b403b891e1ca401d406b843e01ac08f41bb857e0aa20d2c35f14e600f435b808300a6036405b88450a4e23f20c6c97d11b501ce53b8a73007a1adc343823700ee08cc03985210852073a087c915021e10b20a5cdb51b8e1982084ca7306ca093c11740bf802e0074404401f9a1e1cd4686401d803e00743b740af815a02bc2424017817602fc2424015802a005c3b740ef8002025a076ca8512021132065cdab0e1d031e69186988183000404b40b1950a1a9c28e8516812f2a14353843880332a1451584be8023243c0a840018032000453b814b0f99000600c8a73000200440f58097052e2442053ca7f03b61d5c290808306520c5a04bc019002207a40f58001019629cc01e8279012e0a5c1b2824d052627343fa80c6812f032c0dd401194e6000453e8a750ed2032c18888ff00321aa40088a7f012e29d4142409790e2194405b854f11d2112451985570e9a1d54075843510021cbc17287af0e1621fc44a8109012d02762c58944812f191c107401194fa1aa40608365050229f43b48311007a23fc0538a330161000653a8b0309fa082400c809d03d207ac06586a914e60f3401e81a51026063405b825300020ffc14c801111120ffc5398365007a20fc224869f0c5623fc1538719092e26dc4c489650a4a15bc2cf401194fe093c3e240018032027469184cb19c205dc2ed8a75194e32bc4118675106a13441e68a730412069405b81e90196307411384dd102606341f6825306ca13f471c89cd1b7e23fc75580970996006404e8ce102ee348c2ed8a75194e32bc41184d10cea20d40658dab0ca636fc3bc8a73041207a41e681a504a6000460e8365102613f427d8e3911fe1aa450d87b90c7e1a7c1ea840f0c561a7426c847519f208046d98dc7036a04a43df84f3002237ec127897d111a15643e1885109c5004676b8a1b1b563aac6708e051c3e38c4375821700221bcc34680ed0436054a04bcdab14fe37f46d9824f05da1c3c6e3897d0fca100c4d780970fc23754405822501de2092112ce051dae1f8c0dc836505461edc3d18225077d089e354848304021d444a2422588c614ca10dc751192508261048a7f0faa006404e80cb139a29cc1e6803d06e6204c2968529049e1f12104c0cb00321aa45398a75102606ec41f818306ca13ec4e687d506e600f450d88fb11fe0a9c26380a902421adc09c81328377273440d409d8436089471c8dfd019629f434e841319ee27346df88ff0bb600643548c09099617446918a7509f613f43b48311013a329c0c98c1d195e06ec7558ce110461fec43484211b5605dc4c782090d32128c3c08db30e1e0bb41dd86611c0a387c44c84ff0dd6085c08284a51dae12143e4878f0da21aec306422594ea0a1210dca7d01960ee453a42098d5e263c45542019a4630242658caf104629cc478845902db1dfc2e080050935032e26585db194e32bc41186af14e6032c0b68a7f06c20bcc71c8e8d150600641e685d1032606e47558ce11a4619d4455820103d221bc31a82a307da0984297824f183a36fc4be820914e6032c1008019079a06943548844841333e473c88db1dae1e8c23181650bb630242658ca7195e208c6758dfd14e636ac20187e50ca6025c17685330232105c1d981311d36126c37142018032176c2658a75194e32bc41186af019605b467086751156348c27e84fb0d5229f460e88450bb6329c5418ce114fa29cc0c98a7f1c7221c438d8dbf040229cc50689090cfe1adc096866e84033b5c6fe85d11812132c657882319d61a6426e82ed14fa104c67b8eab1d1a36ac6d9870f1b8e04a47028e1f113213fc37582171cf2140410d8e9b1d3a177430c86d10c161a543c782db09360c3a0ddc89f0936324c61a87510b8625120dcc405028505b600c8a750d9e)) (q (ReplayFast.packedGroup 6 0x1c667c80710d4a1ddc19980c3083636ac0a88ca704821a4c2e886af0c920fd406885af0ff6035c68086530ef2286c319824101a22a0c0b284790d2616bc2c186a91cf236ac67c840f1d1a3b5c6df875119c2108442a8db3036a1d0c691818f0f021c0c325886b0322190c03684f306da1dbc708853d0f92387430c86071c0e094407b843e80e329dc00c87390a261c043a883a701aa19ea01fc019012e2a0c018847902ca29dc48c8ed71b7e26e43808c910cae1d447558dfd19c205dc01f8cf9078e1ce44858d2300e21aa435287770e9e0ccc0618e79083636ac3a18151194e090434985d1031e192467583f50c9621ac41a8d010a3e01b40478653034236cc3b784211c220bb44af8e1d1c0a29d460e84ff0f2203a43e4407194ee1d4442f8a74807f29dc00c80310e021d4434d83c70e72242c3a0874701aa1b740aa403194ee1d4400c8a7d0e720f1c485803114e900ce00c8a77078e1ce450d890b0d3629dc4dc87510c661f1c33d40318dfe03e2016c13b062d006600c8495012d00660708031005a003c53b8265052a0064108836507fe00f40388097054e0e8c1988529049a094c03d8357057203d2016c09714ea038450d8031073e00641d083a307262a0c142802d107e02a4019803107262a0c142809080670a2c3dc88e706ca00f41ff8635054e2734417880710e6038a016c03107262a0c3dc83a1074629d447380e114360e7c00c8a770ea20d940758a770c661d44018839315061ee41428a7511ce03841ea8a1b073e209c2c5802d14ea03841ea803107262a0c29b858b104e0a2c1b286330ea20a141d083a304a6239c50d839f003210044de89bf006629d42c587b90d461ddc078878709c203fc0b4803f02dd00ce073803305fe07ac0408a7500f20bbc0f885c5085500ce1c98a830f720e7c19881230066273408e82a7100e16f4071402d86ee034c01680ff01ce1a8c07840eb8c6a20bc439861081c7208420f403f807e1592070c097020e105414a80eb14fe0d840188a75003200041d083a305e61f3c129804506ae038c13b837506f203840c1829702860cc429482c300f60034177842b031e253435940e194ea00c41d083a304a629fc1b082f3008a03ac000810714ee18cc3a8839f003223b4198852900fe003417781f113720c4c4b38969067a1c54070803f08a5041e142809701d629fc179803107460e84048829c81ff1ee453a88e71286229c2a240eb80622a0c1c9809681c7162c11040b1852e0662018ca750162286c46980e3107e00c454182850f4e273434f84110c56262438c40e3812e02c44698a7501c603ac35187a70d3d03de4308dfa81d729dc3a88a7511bd039e53a853d0a9a1b5407381f081c729dc3a88a750162234c47383d514360064541840d04ea1eec07186a90d46097443983330c2226440a4880481c702c450d8a770c6626e400c8a83081a09043a880eb01a31e5c4bb843e81630a2c1b28a75003229fc0588183042200f41ff80310c72069c127892107ee2a0c142809711fe02442e587b911ce0bcc49380a90e36201c47780b3016a0e640f480d08163025c0a48a770c66006453f892705e60a2c4dc875106ca038c38c81a7016210541e785c901a61e0c3e285fd05aa06bc1fd82d70f46118c29980f704920ab40f283e711fe184409c86b281ef29fc00c89270522038a058ca7f0032249c53b89b901c618cc38c875101ee03fc058801914fe249c14880e281ef29d44e6841081c7006453f892705e629dc319875106ca29d4541840d08f21eac13a8241137211041c680d30f06038c3dd860701ee0c4c21f8121020e266c0c5827f11da14a43d9418b91ce20320a4c359018103ae06980e303160482058c777018a114a018c193012d006600c8495012d006653e8019029229f400c80b11506064c53e8019016229d41ea803101d6162453b86330ea2286c4dc80d304060d0430840b1950a28b421e401994fe29f40588019000224d453a817d12b202dc13640b194fa29d40588a8314fe064c01840b1816213f42c48958806329d453e8a7705161d4434d82c700621c720a4c3b914e903ae53f8a1b14ea1da42ab88e712b203ac18380c10b46169c2d488830b7e092c0a442639bfa38141318e19015a258a131ce1d09fe0e446fe8e8d1c0a141c44c8e1910ce1bac1968836840702ec101400186b200020f3c18f1239073653a88e10d1605f443585490419072e14483d10b6d07261e6811881b707340e58167031e1272017ca7d150611e4338804f03321d2401789b101b5066654181ad04c2046a008c005007a207c53e8097139a2474008818f0ce20b3415f82c50e4e1e6c15340119b7e001401e85db1bfa29fc76b8c1d14ea132c6538caf00221abc3248a7d012e33e47558dab1226348c48e8835031e194c176819719260fd422c8db30196371c05f8e051c3e226427f896d0f1e338400e419794fa059440f868b139a11e42e5879f0f9a09c41cf826310d6192c0cb819904821a4c149806d023e00842f2830b01b1001676b8a7719221d4431989b90f06034c6fe8dab122630242658ca7195e0044357864907ea338467585f50ca60bb473c809714fa207c2e589b90d561e7c1cf827504823a3453a8c1d02ca3aac691891d000a063c20e82cd04fa07240f387da800b36fc6fe8dab1226132c357864919c2) (q (ReplayFast.packedGroup 6 0x7c4848ce102f233ac65383f50b3a3b5c46684dd05da38e47558c1d1c2201e2054c07514ea02dc53e869b0ed21cfa03ac01f073e025c53f82f306c201d4054872705960b041a940a9803e24344858a7d14ea1bfc2534075803e00644848a8300ea29d4486890b0dfe329c4738e39012a020400840959b56007c4848ce1000a176c60e8985195e208c6758d231926227c2ce80948023006404b8a7f05e60d8447a87d90021020647a891d0fb208142e74075803e2424486890b1b5629d437f847b0101014615c82a6807f2a0c1cd8260805b00f40bf86b70f51007e00c8097000a00b400f8a7f15060be4140803d14fa106401f80b30ace094c32a872708960ad416682a9033e0c7a01fc03d14fe0bcc1b0886d0e4a0e3a016c01f0032025c53f800514ea20c454182f9050200f42ab876911ce1064179836105aa00b405980b704a6195413c87c1086e05840288074805b21b4392838e803f006404b801f078e324c32b8c1d028a1abc53a8005091a124473c85d11b5600b46918e391bfa176c7558ca7113e1fec1f888350ca60bb40548a7500320f1c53f803f141a23ac420838f0e4a01c201fc019000a0f1c6d58c93183a329c44f81d91a46195c0a286af0bb61fec1f888350ba238e47558ed71c2200fa054ccf908b2025449f8dbf1b66371c32b81450d5e176c653889f0ff60fc441a8dfd01963a345418c09017e3384702801d1c3e22643c784ff0dd607e436886891cfe3a4c748850f1d4a21e41da82f502821fdc1d28e9f1d363a742ee83db12ee182c0e5858302b60b6c49940959926195c60e81450d5e00142ed889f0ff60fc441a85d11c7200647558ed71c2200fe6fe865305da36fc6d98dc7007d02066fe85d11a46324c32b81790d5e00142ed8019194e0fd43fd83f1106a194c1768dbf1c723aac76b81d91b66371c708803f9bfa032c73c8e8d026e38144058015015e00fa03cce791bfa032c6df8e8d026e38140a580ab186a30cc30e86950c0204bc433813b04d100b600c83c714fe29f40168a0d11d6210446d872514ea01c634d8845000a00f41b088310f5a1adc096866f046d00b600c83c71b56348c649865702f21abc347883512f63b5c73c8dfd0ca60bb46df8019192638e47468eab194e0fd40ec80cb1b66371c038880b002a02bc3ed802c80e338e46fe8e051c2204da00fc019012e29fc179836115063aac03c8c930cae174404082a31a462224670817714ea30740a28675106a01c405480c3016602d405b80c5003e093c4be88da803f006404b8a7f05e601e4040836115060a8c75585d1000a348c649865708f233840bb8c1d028a19d441a8071111229d405480c3016602d405b80c507da37f467c8ca7113e07640658dbf0bb610846d58db312be381470f88990ca60bb427f8e390dd6085c73c86891d1a3a4c28788e702ca05240dc898b0a521954096855d08c2055c3328463012a0ccc167855318120074215878f031e1b440fa886b10ee102c20b876f1c2204c40b984c1003e1faa04ace8d012e00146918c930cae05dc60e81450cea20d46fe8cf9194e227c0ec80cb1b7e176c2108db312be381470f88990dd639e43448e931b8e29d44738a830526178c0868094818b025c0028a7f150611e417988c706c20a3c14386550bc60b8c29340c38102006404b8a7f15060bcc1b082a319c201e46498c1d028a222453a8eab0ba20014691865702ee19d441a8071015233e46fe8dab0ca60bb44738165029236fc71c8e8d0bb60d441c485ab05260a1c146886f00b6329c0bf855d113e39e40ab866503b210840868db30196371c4af8e051c3e226427f86eb03f21a24749850f0bc602567088cf90032307404b80051a462a0c0b284791b7e29fc17983611d1a176c349814d05c6160c2db8267046208041c28c090706074c04a8e248153025c179807b014a16ac33f812d00b501c66d58e391dae39e4708848300e1020603c8c930cae006404b8a7f05e60d8400285db14fa33dc34d807b06a223a453a8c1d0ed2155c0a286af0d1e329c44f87fb05e2020451683010606127c060870b0e0a00c446d885b0c0a191a040cdab1cf217446498145003233846758d011dae104c71c80050bb63aac653889f01023844038cdfd0ca60bb46df8db31b8e37f4065826300e202bc405408f85e60d8414682a302b902062da885480f702dc2a789590ea603ba03cc019078d01c66fe80cb1d1a098c4058015007f04ec3ed8268806329d42ab81f0800b00640028a7704dd001604b80311506106453b89b90f061d440388a7d08f20594002839f12162434120825f14ea1f3437f80790e85001600c8005143629dc38089b90c661d442b180c514ea00fc42f407194ee049453a403f8eee1e4c197400580622a0c20c801914ee26e43c18097007e29f423c8165000a01c435486a30d4a1bbc3cf839f1216090412f858f00f22472002ce39007e00645418a7713721c04319875100f61a9c35186a514ea0f1c485834106721bfc002407b90be29d203cc18f10d6192c036811f0092133a038c7510e821a0445d858d06821e7a002c0c5000900fe53b812514e900ce54180b50ace09840ae4031803229dc018839f078d00c653b801904de29dc00c89191b7e1c044dc87510c66034c6488657012e3aac541803102ca11e401f8a1b0a261ce40388033007d) (ReplayFast.packedGroup 6 0x1adc01e85b9105a239c2ab8a1b00621b94315890d0476128436f86f10c6d00c628983d511ce155c3b4869b143610ac01885890dfe18141a0862b017a0e3c250875513660d9a019ca7d1dae2a0c0198dfb05da29f469184cb0bb632bc41186af0c9220d460e8cf91c7238442778ce11812132c65788231b7e33ac68080371b66371c09481b2806f1d940b680dc80671c6c143808e803f0e6c1ce801a80230bb4279400d9506001400c809714fe0d841798011001a0a5c20c801f0b0201d453e847902ca00fc294805f044e0b4c39986a50dde00cc00c800514fe00440068a83003e01d453e8281007a160401b4075906229d2019c39f1682090448e80331351017e541816508f2106453f891700fe021a00fc01114ea162c541800d0832001400c8097003e0e7c02f86a90d36206c53e847902ca0b4c12f82410066247202fc01f073e004453a858b15060034002809700ea007c0088a7500be29fa03aca7d0e4e0b3433885268067063c0e6401f800a004400c800d14ea162c5418a7f003e1a6c53e803d050200da00fc005001a0a5c00c809714fe0d840088a75003e29f401f85290b162a0c169847908320bcc01e8281012a0b8c0c783970a4600ca01bc91d071e063c39281bb0ce100ce295822f035a245c0ab811f0106203a00fc58b094d00360088a750b162a0c03a8165012e11e446e801f044e003448587330d521a943bb862d09fa0202006c0190022025c0028075003e089c53a88310b162a0c0b2847911ba29fc01986a9006e159c1ce80df00f20bbc47b800d035a048c296807d053500de01986a9012e01d453a801f10622a0c0b28479002200dc43580110066006404b8a7f05e62a0c03a87ab068a1aa4002816508f21f5446e836101520f3434580fd03a102a6541816508f21f5446e8293071e178c40d87250d260f2c1b481cc8103169c3cc407d8b52071203cc58b0faa237403e84fd040a01e414d407d8d52162c3cc85a70b5225cc4a540798b5210d201bc58b031e2472019c0110e66007e002803d002229d42c58a8300ea059400c809708f21f5446e8a7f05e60d84019839f1682242c00f86a90f561ddc40d8345069213f448e841b05261e640c7869307960c840e68369032a00da00fca7f00220064002807514ea00cc02f8cf912123b5c60e8d23099633840bb85db194e32bc4118675106a17446df8dfd1d56086c64983f503b2032c26e82ed01d2052c7028e1f09fe01e430e870d1cf236ac00f40798032001403a8d23099633840bb85db0022329c65788230cea20d46fe821b19260fd40ec80cb0ba213741768dbf14ea307453f803300be33e4074814b1c0a387c27f89091dae3aac73c8dab19c236fc6fe8e8d0bb600741288e9b1d3a177439b89771152000c346801e80bf001403c834900f500ce60e8019000a01d46918c0909962a0c67081770bb6329c65788230cea20d42e88a751b7e37f47468eab078e324c1fa81d901961374176808119f203a40a58e051c3e226427f8e7903f2017c3538ed71b5600743c78251042a3a6c74e85dd0c460f744bb868311520b6c019405f9506025c02f8567010201d40b28479002229fc1b0800500fa020c054407d802229d42c58527012e2a0c02f839d00ea037c0028a7502ca11e400887d500fa06042f18a7f039e14841e282d880fb2a0c1ce839b007a29fc1b0822f0d6d017e0408097150601d423c801114fe0bcc002807d015e1aa43d5805f06921df2057ca7f012e01f40028075150629d40b28479034902a63be8335072e23f203ec019012e001403a8d231812132c5418ce102ee176c6538caf104619d441a8dfd078e324c1fa81d90196174426e82ed1b7e29d460e808119f203a40a58e051c3e13fc53f889908f20bcc7468eab00fa1aa435387ab04f63b5c24684911cf2118c6d581f9003a1e3c12882151d363a741bd87370c4625dc3418131002a00ca03ec005002229d403a801914fe025c05783470692052405480b5012a01f2057c01114ea162c057818f123902be00c809700ea004453a83c7150629fc1b081650faa11e42f1838f0e4a01ca019c583006502a62c5852680fb23743ea8293078e00f4541816508f229fc2b885cb0c0601f440287250a421eec15481b10ce60daa04ac03d06c205fc1c786b7020102060088a750b16129a03cc03d0b161a6c05282790682088c2aa4075802229f453a858b094d00ce7088212803f30246538dfd1d1a2a0c2ed8ce102a609442618e9b1d3a17741ee815b05b60332008c09714fe0bcc1b08a83000a01d405980b5016e29d4008841900f200fc32a801f10620b8c0c7891c803f01d400280b70022007c1cf890914fe2a0c03c809704be0b4c05a803f0a5202cc32a80b102ae047c17980330832124423c827b08961c9c1b08081059a0c7a040c08303361d5c0ce812680f301d453a80b714fa129a008c075016e006400f890b002202046538094802301e467c8075183a261400f801912122a0c0548ce102ee36fc53a8d23016e3b5c4858e391bfa3a3400285db1d5630246538caf1046134433a8ceb106a39e40578a7511ce0042057cc93113e03a42ce8db50196137445b864d036a381470f8899118613fc4b68e9b1d3a17743c789770d0622a42c1820880f337f403a8d23003200142ed8a751062302405b869b128a1d446498233106a)))) (q (q (ReplayFast.packedGroup 6 0x162c1698297007e14a40b2847906ca106448e818f0ce2008404b8005000e00f400b8a75003e00742c5891d0ed2063c00683d5150605941b287dd0fbe1bbc3bb812d0d6e00ba010c81f00420e7c12f81cd048100865418419103e269c392808b054e0734159846c803f001414b8097007e14a4541816508f202cc05b856704a6245c32a82d302ae047c48e818f09cd007600e8019012e001c00b801f15e20a041b28353000a00f453a801b1506025c1cf890b121a1c9c37f82c9123a063c338401f801a025c002803d05020a5c01f85291506059423c83650832286c1ae834f04aa007c17b817f02c6112c393825f0cca0b24158866b045a0a9c3f28725080a069c23f843e803b003400b8a7500e9005e53e8a75002e162c3b48557000e238400c81bd0855005e53e869b108a006404b801715e2001c140836506a629f453a800d07aa02941a08005007a006e1c782bb0e4a0a9a00bc00714fa003432e80c1001a29d41ea8281012e0d94002829714362a0c28988e7002e29d41408365000a0a5c04b876900f606144aa8254802f29f423c8165007e007c00d815d0a521c9c2ec812d02fe112c41787bb056a1bfc31688730f32033c30384ad034e1f92003c00d006229d403a8cf9183a006428983d5012e00146918a8302ca11e42658a1b1d560d942e8803d1b56007414787d5166e1f641998e39104a1ffc3bb8341025a1ce43158725136e26cc0d386b711be05e415381ab0e9a1abc324883508a2194c010848d0922005c05b856704a620f4293806f0eda05ac339897507b22a4404d813d01b211fc0ed80850096001c29d871f0941005e01e8365054e022c6498dab1b7e302450d882d046e00a46fd8ce104320bb46758d010eca36cc0658dc7002e04d476b882b095e289c0114021801a0064289801d0fb21ddc53a83d506820ccc315823b1436001401e86b7012e00c459b87ff034e1ce441287250356114407985d11b56348c60484cb02f21abc03a8649106a194c6df87791cf2237c3a6828f06ca0a9c0458c93136626dc09687d51c7233e460e8a8302ca11e420785db1d56030401280b5016e159c129883d021201bc3b68dfb194e11ac0b5867305da0fd432289750b6e0e6416d8047038208d454883b703c613cc0db81dd0f9238141c88e1f0de63b5c010813e804b09540c0861a80470df417e40179016220400b8809030d00862ff847c803b174400c8097001a00c453a83d51b5600146918c090996176c6538caf10461abc03a8649106a194c6df8779103e00f41b28cf9183a2a0c0b28479081e33846758d01006e36cc6e381b502520644279802315e2008405b83490ace0d0c48e8e390e5a063c170825300660072010cce100462a0c006801914ea178c04b8031000a00f41b2816508f2286c01080390d4e246422388db0d6e09043498725105a16e402981ab004e019404c811f02fe009201cced70032025c670800d0a2600c453a83d51b5600142ed8c091a463074653807519f2132c657882319d6340401b8db31b7e1abc32488350ef2371c09481910ba2194c0da803d06ca3aac71c8039031e24742c486ff0eee0d0402f812d0d6e0e3c02d8725046e04d201cce390032025c0118af1001a103c2e8803114ea36ac0028d231812132c2ed8ca7195e208c35780750c9220d43298dbf0ef2307467c8ceb1a0200dc6d981b51b8e04a40c884f3007a0d9400e403380de0632012c02900b60a9a010c019001a29d440f89c913a22a0c2f180970062001401e836500ea059423c882700720d142c5891d031e1d9c08c837d0042111425988f700ee0a9c1778025039a226c2364021801a006401c8a75103e27244e88097000a00c42c5891d0ece0df45418165031e209c2f1803d06ca01d423c872d0d261eec15082ef0cda081c03185910ada047c0108336803b3b5c04b8dab19f2239c54185db1d56384470e8971064a381c0cb8c930039008e00c8097001a00c453a83d51b5600142ed8c091a463074653807519f2132c657882319d6340401b8db31b7e1abc32488350ef2371c09481910ba2194c0da881f1392274454185e306ca239c0b28479081e3a3475580c1004602d405b8567123a1cb412086930526063c3b387bb02320b84129805b049a01bc3d58e111cf225f420187e511be387446d802510421d5476b845f00aa1f6c3d0837d013e015c3fe833f1c720f7c41382a105de018a011c019001a29d440f89c913a22a0c2f180970062001401e836502ca11e450d80230d4e2464484882b095e288446d86b711be1c942dc80530e9a01dc2908099030205fc08582570611008e060800d081e174400c8097006229d41ea8dab000a348c60484cb0bb6329c65788230d5e01d432488350ca636fc3bc8c1d19f233ac68080371b6606d46e38129032213cc40f89c913a22a0c2f1803d06ca059423c8e8d1d563b5c01988270072162c184891d117e063c3b38a9105c2077c02d8023073e12cc3cf8e790f8a324c00e8e071c3e09446fd82f300e60c3445740238b16209c4738a8302ca11e4349829300f20604011857100960cd2011c58b0b22008a03cc72d0f76221c294834b00de014c439859a80eb006428983d514361a6c05288450f5a1adc1a0862b04760e3c370862106ca16e4250405f8ebe0f1a018c00d0032144c53e8a750d361da441e8365000a) (q (ReplayFast.packedGroup 6 0x1ddc48e833300c2001a040c39311a501fe53f8a73118a209c2c0826b047101f603e8a7a80673844019407d812e2a0202bcdbf076e11bc02b4077850201da03dce9b1d3a17744bb893080f3144c1c0406794ee1d7436d40039d363a742ee806712ee000a03bc84705b2086200fc01f14f101d6539853f0c661664254898280e7063c38983c080e30cb4369406f94f22a0c14f819880cf3a6c39b83ad10d501962ed8a7680c71b4c3b884c31159017e1d8802c80b729d44708574809b301c60e80311339011653985770eb212a201ccc0714e629d460e805a8063301c4d08a72802b1b4c0228e7f00723a440268031002a17ea001c0031261016e30f81f6808b3a8c195804480af36ac0fb402f805e14341958e8c80ab0a2c0d14053878a0b6200bc557002d00ee01d815080a33aac1da4039877a00e2026c7db02760c6a025ce790bad00e60118038808f2a0c0b2847904821a4c2a440459d1a2a0c7518ea51d363a742ee8e9107ba11a2000c001150100fe27e82dc807b1c5c40a86428077183c4c64039804207ca00fc1450c1e007a01bcdab0ca500ce1d48e2f042500c62828ea0805f1a24285402d9c3e38ca014ce1d09e9009e30b84d28017002c26940259dae1442011ced70991008676b82e880370b4c53c40198932047200bc31f01b5004e3528012801b19c453c4005800a07f2003c57f0b9d00160a886588003000400287d30fb229d448f40058032001c4e6881e8003001c0028017001a0a5c0008a1b06ca00f453a844907aa00844db89b300ce069c00d88bb0fba1f7c377891d0eee04b43b386b706fa04243c5401b802e0034000800500420d94147803d0e4a0a9c53a83d5003602dc48e87d30fb20ccc15f82bd0eee090c39d401b802e00640108725000a001c006803d06ca0a3c47f80970036053c43640218032001c00b800114ea0f544e687d91049007e0f68822800300140068297002e0a3c04b8001000e29fc1b08a75003e1c944dc862100ce022c153824f0a52008405980b704a6195448e815f03ae063c3b48159009a00ec041886b01b208a423b4021803e26e4392862114fe0d8400b828f14ea08dc35b86a30d4a0cca00fc019000e23fc1c7401d8ea2237a006c017003200146918c09000e23fc2ed8dbf139a1f543e987d91b5638e43bb803d003a02d405b8a75183a39e422483c70a4a324c0bc800d1436103c2d683d50d3e3b5c3ff8825025a18ac11d86b7034e26dc4d9810905be125c6fd86b50a8e253c0fd400d802e00643e987d90eee007453a8097000a000400388ff078e05e464980b70a4a11241478e79183a02d401e87d51c7236ac1b28dbf1a4630242ed8a7f1bfa08ac00f8725136e26cc4be80710df21ef435b8527034e093c0848677026614a4096815f05be1874435800d0d6a11e476b81fa803f006400388ff071d00760028019000e00f42e880170fa61f643bb87d51c720d944e6828f1a4623fc2ed8eab078e324c0a8801d1436103c2d68ed714ea0f54119869f0ffe209441a8ca70d6e069c39283f5046e37ec7088e7911fe0cac315823b0d3a125c22c894f028d007600c800711fe0f1c002803d002e1f4c3ec877706ca0a3c53f8a75003a1c94122401d8032001c47f838e802f006400389cd103d003635386ac8003001c53e869d000229d41ea833314fa1a6c00387690d3a19a437f873e8003001c53e869d0d36001453f8a750ed2155c1728001001a162c45986ef04f2182401e86c10d9a088a006ca7514fa1a6c3b48839099600142ed800714ea329c65788230d5e1a3c00c809714fe0bcc000828f1a4620d44bd8dfd001a38e414b8a7d0d361da451985cd062212141f783610d3a104c67b832b1d5621c41a9848d092204944748375014a324c08283f51dae1fec34c84dd05da36ac01e8db30e1e39e416a8ce1014e10843c083bb101638144618e8b0832254c01685bb0bce040c25b400d8996329c65788230d5e1a3c53e869b1466173418884850d3a104c67b8eab1b7e1e9c3ea87d3020a36ac71c82251cf23b5c2e88d230ea213ac41a8c9319c20bb43bc83f519d6108444980c70f0236cc32687c91c0a0bec072400194fa1a6c53a8557000e1da41728a330b9a0c4400c844914fe0d8434e88ff001a00740008a7d014a1a6c2ab876905ca1124470858b013a252c31e87550d821afc21985b3069a044400b4001800202dc2a787550d861afc2d988d9019210d42a28121022a044c3d78489034e019c22d40019bfa132c00285db000e29d46538caf10461abc3478019012e29fc0008d23106a062453e812519260fd43fd869909ba0bb405281051dae1244246869b0aae1da4172800d052e28cc1f782f306c2104c67b832b1d5638e46d5803d05020adc6d9870f1cf20b541ba8ce1014e10843c083bb0cc238144618e8b08322544016837300a21bb200bc7b50ee5000600c8007003a29f42ab87690892025c0008017000e006404b800114fa1a6c2ab876905ca0034179836110e201140be401d91fe26cc4e389ae802f29f405b854f0eaa043a006c44911fe273447389af136e0e2a003c00d000e29d41ea801f000e29d42bb8097002e00341ea8a8302ca11e43a9851311ce00742c884fd010205a200fc5130fb200763bd811c802f001c53e883114e9001e5418007002e001400c8097007a0a0453a801f003a) (ReplayFast.packedGroup 6 0x142404b802e803729e45398a7514f615dc6fe801b00c2247200dc0091c722a0c019807d0006023c53e8e79180e30745398a750c3e29e467c8ca7006202f4691803d0bb60374265801f0d5e192441a8a7b0106324c1db80a9019620cc26e857702ca11e4106886b001a36fc3f880b50722239c74687990bde17b403d876300a1004e53f8dfb081e144c06580111b56255c67083eb0a321f6427c88750dd6085c02586d30986015c0fb801b043900365418a7d14f2059423c84190502003400d804f05a2011c0d687490ba9000e53a88e700fa023c5418a7911ee0bbc53e816508f2301c539861f183a007c2658d2310661abc324883519f2329c01880bd007a176c06e84dd006629ec2bb80091c723a340128c93076e004c60384cb14e629d430f8c1d003e1abc04786491a4620d453e8a7919f2329c01880bd007a176c06e802519260edc05488e700fa2a0c41984dd006629ec2bb80091c7211e474682f306be0b9c73c839d000633840158dbf0fe236ac04c80571c22025c014401394fe37ec20780130a26032c6d5801107d6146443a86eb042e1dec08e84fd0f3239e42f68e110059009603e808f150629e447b82ef14f629d45398039011e29f46038c1d14e629d430f8a7919f2329c01880bd1a4600f42ed80dd0996007c3578649106a01f4004857714f61d4c4dc8633008636fc5418479006605941068ce1009a239c435883309ba38e474682f305ce1ecc3908e790006166403a8dfd019600947128e2702e2228c70885830ec6027c3c0839100e1009600883910a1200940f98021015e1e243758e110b6101266fe87ec808729e45418a7d001a013c20c816508f208344358049008e0e7412681ad073e0a0447b80430e4200ac164845b047a14ec175403d94e629ec3a98a750aee00f40c78742807b29dc53d8a83011e29f453c816500fa11e453a8a73041a23dc1778083007229dc319875305e61ecc3908539010d00e653f80130ef601e2019ca7314f629d449f402980be1bac3c480af005238641c88509014a07cc0538e9f00c6175a001ca7d14f2059474d800307560722015ca8314fa29e40b2847900de1d242ca4009950229ec5398a750af21d4c2c88a7314ea29ec2bc8009031e2472004ca8314e629d453d82990012023c53e807d08f229e40b2857911c200e401587d500da0e7c67088f705de21ac1068dfd0c3e30746038ca70062025467c80bd1a46019c2ed80dd0196132c00f86af0c92009c0ff84dd1b7e22dc029808319260edc3f880b51cf21d4c0398e8d1b5601ac28c80570f320abc149805f098617bc2f6876d007a07e43b18d0f006501b65398a7514f60a646fe8a79011e187c60e8c07194e00c404a8a7d19f202f4691857900ce176c06e807d007200ac06584cb003e1abc324802703fe13746df88b700a623843ea808319260edc3f880b51cf21d4c039856b1b5601ac28c8ce100be015c0fc84c300d901ce50b808480d729cc53a8a7b14f215e4030891c80730a641798a7e805729ec5398a750af200ac0c7891c80572a0c004808f14fa29cc53a8a7b053229fc73c857900ce006c53c8419083a301c265861f183a007c3578649004e329c018809503fe33e405e8d230bb6037426e80531bfa089c470816500fa11e4746820d11ee21ac0068047079a013c1cf84310f3206b42f7812b005636ac03b813b0dde0c54708870f002216c43cf809303f2324c1758ce1076e02ac01c86c50a32130c019406794ee019c035890b11e9014e5398a7514f61d4c2bc859114e629d453d857900a6063c48e4053950601f40478a7d08f229cc53a8a7b053229fc00488e10af2014c36c8e791bfa29e430f8c1d180e329c01880951a4633e405e8ce1009a1f9c06584cb003e1abc0138649006e36fc45b87b31b56178405a806b0bb60f1c64983b70a32017c0fc805709861d4c39080850faa15ac11381651d1a21ac036806109f613f402d87450d221ddc3b185610d1a00ca036c07d011e2a0c53c88f705de29f423c816510d6002453d8a7314ea15e46538cf90c3e30747468c070f320abc2f985ed0eda1d8c1b1803280a729cc53a8a7b053229fc2bc807d011e29f403982f314e629d40478a7914f60024541807d14fa11e414c8a7f083215e40b287b313020e74140835f00d6006c029806d031e2472036ca791506106453e816508f20834435800d00de047c3a4806d06ae0b2417540738ea607a40f585f100e601bc53b406b94ee019c035879e80132a0441d8a7511c229ec539857912121f542b588bd119223043538009011500ce1d480330165022e484808b03522a42004c76d001102f600f87a481633a7c05840b59c2200a2059c8b50095014628487ed005f009402f802e80971f5c2868025028200840258050805f1bac017814080e3232c016402f8f1202bc010402d9c3200b43758789005e00940f98021015e014443380710bad02ae0e180ab1b6a06fa01dc4cb007629e2028cea500a102c675283bc80473a8c01140af9d460142054cdb512c1029e75587f8804b3aac01240a59d561312014c4ed0051027e1768028813b13b4279409b8ff60fc204cc4bb0f7d025e25d8e06812b007c239404d809a29e2047ca7314ea20c453d403783fe00da045ca0714422812043c25b0c21021646489b7089d020e24a8739078e242c424864f0d4a))) (q (ReplayFast.packedGroup 5 0x1d4c0038a7f0a7e000c50d807f09b229d41ea863a800f009c00f849514e616043a98003000e14fc462826b001a00bc53a4007804a007c00386c914f2060c539858103ce0564013863905060ffc2fb835914ea2a0453982270e661a9437785810ea61d0c36380270f0a007c1d183a1073e001c1ff828300060bcc1af865f023e008c0d38019024625cc08d84df011a1514107897f090e059c317866c804b29f401240238f0a0a9402c805d006a10bc08d808d0415002635e802b0a89001e53c8a730b0229dc1918775044e1a9403086ef000e29d4001831d0dde29cc53b85810ea6252c22487671192230454086110012150450881171521005e03080228027010400f835f004e0bcc0bd828300062a042a2845b041e0d6c0d3801300ba0aac1f383e507c6087c15c888904b2078400b8a7c804f2a145398a75127d008e53980b9004d008601185d7004100ce011802181620082000c00114f100860108140805f29cc2bc88e1003e2624358402b94e61394015400b801600b601d8928805717bc12340298b62017c2078048803f007c53d4027815a24da012ca7314ea19e200fca73003e15dc53a401f94e6000c3a98a8111fe27343a088591349007605080a3139a1ee4199803e803733e453b8c930bb60eda00ac01f19f229f4139806508b1004e1af82810dd100461f58518801b2a0447f81d4801318cc0ba4003800601f424a8a75000601f40478a83072629f423c8a7900120bcc0c98a7b14ee231c00e400980fa000c24a8a8300fa000c1c98a7f0012234c53c4009950229d453f8a8300fa000c5398a79032629dc24980090ef608fa004ca731506023c53e800300fa0e4c53f800914ea29e40c98a771c2215a471c88e7081e01146038c1d0c3e33e46538031017a3244206824108f21a1404487bb0a06132c00f86af004e19246918835006e36fc6fd8e8d0dce16bc22c83b71b5606843f88519002221d4375821710e6386430c86d30a121f5c73c8014801329ec0048a7711c629d2004c07d00062a0c0c98a7880072a045398a750aee29ec3a980030d521d02001ca7314f61d4c53a85770006063c3a14003811e301c5398a750c3e307400f84cb1a4620cc3578649106a29f453c8cf9194e00c405e803d0bb6037426e803314f615dc0048e3900fa3a3454180030106324c1db8013180e132c5398a750c3e307400f86af011e1924691883514fa29e467c8ca7006202f401e85db01ba01f453d80090006020c64983b70152239c541847902ca21ac106883309ba00cc2bb8e391d1a39e40068dbf0fe2006c207851312ae1f6427c84fd1b5601ec3cc80990bda02743b183910f92) (q (ReplayFast.packedGroup 4 0x1c00f849500a9001653c8a7306b229d40018005139a10445398753000a000c3d387d311e5001e53c8005000629cc0488358800b007c0138007092a38e40018a79194e001453c801f004e001c24a8a7301f619444748a81001a007c013800714f2004c1ff8003180e329c691828314e629d442e861f183a125432888e906be03ec6d5800b003e004c1ff835f0506197c013849514f2071c1d183a114e629d442e8a7d0d92060c00188ff05e603ec20a875302f6003c4dc832303ce1cc408f8023034e01a400484668017006c0058dfd0a26007448f400b94f2001c00f802703263a2c73c8e391c22301c6918a7314ea187c653803110ba307400a8095080e10741f587d100521bac3c48003065600ec265883309ba02d41c8850914fa1b2407d84150022386400b400594fe37ec20785ad001e02047458a811cf229d460e832b1b563844603802d19260fd401d8a770bb6026c00584db14e6187c00281ef0ca60fe41c885091a46217422c801b0e1e00442d88e190dd61b4c3c48020802f29e400f818314e6217453e893f03ce00cc398873d0bad004e00188ff004e007c0038a75092a194453c8a730ea629dc0bd800f137205d449280d30025003600b8304800f001c53c80bb015a02e4539858100b601845398a7511c224c2003ca8114e6) (ReplayFast.packedGroup 1 0xa7b000229cc0018a81000a29fc3bd85130c9d000e540800300122a145148005016e001c00f80ed061e1bd2004c005016e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000809000080044000000000000000010084020000410000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000809000080044000000000000000010084020000410000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000809000080044000000000000000010084020000410000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 58, 77, 86, 91, 100, 170, 174, 187, 204, 207, 215, 235, 250] 0x400080000809000080044000000000000000010084020000410000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j13.mp hpred)
