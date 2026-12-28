import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c6588b)) (.fork (leaf 0x102159) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2844e895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61b43582b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d638c658ab)) (.fork (leaf 0x19623c45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc9d8c240)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10a163) (leaf 0x12c828))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x133836))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba15426845)) (.fork (leaf 0x1da2b44682d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1161ef)) (.fork (leaf 0x1a62cc49883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xd95ab248)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b6354698c3)) (.fork (leaf 0x10915f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1b42682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd1d9c244)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844e821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2022043e879) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x143856))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdfdb836e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de33c6384f)) (.fork (leaf 0xfa1742a81d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be36c6b8d3)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1111a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x6a054)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d877) (leaf 0x13b846))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11d88a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61d439853) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61cc35863)) (.fork (leaf 0x1822c4568a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdcdb224a)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c69853)) (.fork (leaf 0xd619c31843) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e27c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021e42c839) (leaf 0x139842))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xde1ac3382f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd5da4246)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d21c434867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1322240c809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1111e9)) (.fork (leaf 0x13224444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc658523e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe2dbe24e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c6584b)) (.fork (leaf 0xc21742681d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1d439835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac678cb)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61bc3582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xcbd9031e)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b235462855)) (.fork (leaf 0xee19c31847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x4f01e)) (.fork (leaf 0x1822844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10817b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbcd722e2)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021c437851) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2744a893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xdbdb024a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1021842f821) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43b869) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x11a804)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da394668ad)) (.fork (leaf 0x11318f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x123896)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3646b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12620c09803)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a472869)) (.fork (leaf 0x18622c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc4581300)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x116a2b)) (.fork (leaf 0xf61cc29833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe0dba372)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1dc39837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc728e3)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b43584d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7a0d416825)) (.fork (leaf 0x1d22a453889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x122814)) (leaf 0x10d1bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee19c23827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x79072)) (.fork (leaf 0x1822844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61dc39863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c456831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2644b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdedb624c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023e470881)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb7d68236)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1722d41c835)) (.fork (leaf 0x15a2ac5288d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16228448889) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x124898)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d21a433829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19226444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc7d8830e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722844c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe3dc037e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c658c3)) (.fork (leaf 0xc21742a84d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21d439835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac668cb)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba1540e815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d638c5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xcad8e240)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ce1a433827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de39c63867)) (.fork (leaf 0x102a03) (leaf 0x125643274))) (.fork (.fork (leaf 0x109147) (leaf 0xbbd702de)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746d89d)) (.fork (leaf 0x108a0f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xa213c2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023c4778b1)) (.fork (leaf 0x13a2644a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12589a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b635469893)) (.fork (leaf 0x1021842f85d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x10ea1b)) (.fork (leaf 0x1be2844f88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x106a0b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x106605262))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10d18f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd2d9e33a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3646b897)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629451883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a472869)) (.fork (leaf 0x12622c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc357f2fc)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe05b9370)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1742681d) (leaf 0x129822))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39837) (leaf 0x13783e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1d239c728e3)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1422741081d)) (.fork (leaf 0x1622a453889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x10f18d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xced96242)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x72064)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3d83f) (leaf 0x128649276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbfd782ee)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc31853) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e440879)) (.fork (leaf 0x1622b454831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744a815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdd5b324a)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e635c69893)) (.fork (leaf 0xe619c31843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x107145) (leaf 0xb6d66234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b4558a5) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd65a5348)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21e434867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3b47586b)) (.fork (leaf 0x19224444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc758723e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x1722644a889) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe35bf24e)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e32c6384f)) (.fork (leaf 0xba1542681d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c6a8d3)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23646b899)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x121892)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba35462855)) (.fork (leaf 0xce18c23827) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x5702e)) (.fork (leaf 0x14227c4e821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43d83d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbdd742e6)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61dc3a873) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21bc2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd4da2246)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239454869)) (.fork (leaf 0x18624c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11f80e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61ec39833) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13225c4a889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12789e)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb0d5a2b2)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10e1d9)) (.fork (leaf 0x1da1b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22a452889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd0d9a244)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12e82c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x610a212422843084)) (.fork (leaf 0x14227448821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043f879) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11e80c)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdf5b736c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa34c62855)) (.fork (leaf 0xe61ac31823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023c460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c63867)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb8d6a236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2b45582d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1121ef)) (.fork (leaf 0x16625449883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd85a9248)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d61b435863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x11e23445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x120810)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1be35c678c7)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe45c1380)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c6588b)) (.fork (leaf 0x109159) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439855) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ba36c668cb)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1962ac45883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xca58d240)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1a433827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de39c638a7)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x124e42274))) (.fork (.fork (leaf 0x105147) (leaf 0xba56d236)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10c153) (leaf 0xd9dac248)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x10aa13) (leaf 0x12a824))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2844f88f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x104177) (leaf 0x138840))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb255d2b8)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1da1b42682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22e454889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x140850))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd259d338)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043c861) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc357f23c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61dc39853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x10e1b1) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b924c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c64859)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15229c52889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xce595242)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1bc33827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x6b056)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbf57723a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdcdb2362)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 12 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c698c3)) (.fork (leaf 0xd619c31823) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1be27c4781f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd5da4346)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21a433849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3b4758cb)) (.fork (leaf 0x15224444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc6d8623e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc29833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762d459833) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe2dbe37a)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3346288d)) (.fork (leaf 0xfa1742a84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d639c71863)) (.fork (leaf 0xea1cc2a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1b235c6a8d3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x121812)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5602c)) (.fork (leaf 0x1c22844f89d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021f43d86d) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbd5732e4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2744a893) (leaf 0x142854))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdbdb035e)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021842c821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43b859) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4561234)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21bc3384f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3945686d)) (.fork (leaf 0x11518f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd45a1246)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c698c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x14620c11803)) (.fork (leaf 0x1c62cc51883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239464869)) (.fork (leaf 0x14624c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc4d82302)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec39853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12781e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1be17c2781f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de3ac738e3)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xda1ac2682d) (leaf 0x131832))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x15a29416825)) (.fork (leaf 0x1622a452889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x122894)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1dc33847) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc157b2f4)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61dc39853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c456891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdf5b724c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac31843) (leaf 0xf15db256))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x2023c470881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb8569236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde19c2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x10d1ef)) (.fork (leaf 0x1a228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd7da8248)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d61bc3686b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1922a444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc8589310)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762dc59893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c124e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d636c6588b)) (.fork (leaf 0xc21742a81d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1be36c678cb)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d632c5586b)) (.fork (leaf 0x15a2444688b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xcb58f240)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235462895)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce31c53867)) (.fork (leaf 0x104a07) (leaf 0x125643484))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbc5712e0)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c43786d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2644a893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb215429845) (leaf 0xdb5af24a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b635469853)) (.fork (leaf 0x1021842f859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10a177) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb355f2bc)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x10716d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x11018f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x123816)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c63897)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11620c05803)) (.fork (leaf 0x15629c51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14622c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc3d802fe)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba24c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xc217c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1378be))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728e3)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b43584d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1722a453889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2444788b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcf597242)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x73066)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc05792f0)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61d439863) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c456891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2644b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12681c)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635c69853)) (.fork (leaf 0xe619c31823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023f470881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3a473867)) (.fork (leaf 0xfa1ec3983b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf61cc1d833)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x124818)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d21a433849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x15226444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc758730c)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10f1f5)) (.fork (leaf 0x1b22644a889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe35bf37c)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x118629450))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61ac3182b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce19c31847) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5b036)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d80a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee1d439863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2744c895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba15429815) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c69893)) (.fork (leaf 0xe61ac33863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e434839) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb5563234)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac3384f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd55a3246)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c63897)) (.fork (leaf 0xe21a433849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12222408809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x18628c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x11f88e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61cc31853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762d459893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422644b889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe25bd24e)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae35469893)) (.fork (leaf 0x10615f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023e47a8e9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb155b2b4)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1101d9)) (.fork (leaf 0xe21b42682d) (leaf 0x105603262))) (.fork (.fork (leaf 0x104139) (leaf 0xde19c17827)) (.fork (leaf 0x1722c454889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd159b244)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043f861) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e88c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1cc31853) (leaf 0x110619430))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c456831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdfdb824c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea35469855)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x20238460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13a844))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb956b236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x20230440841)) (.fork (leaf 0x15a2ac4682d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x114a27)) (.fork (leaf 0x16625c49883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd8daa248)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ec3686b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15623c45883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x120890)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1d639471863)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de39c678c7)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x128820)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5de439817710f110960b584608843057c13c441b84c219d4354866c88330834165441794a61f34439441585962adc162441390f62c0443c441183ca2932204c90d121e089a203ca0514b1100628d84f487bf233c46b8a6487b7220c1ed43d187a2215c1edc887047d0d8e1b181fe87ab2ae438543d39036207c11343d194a2214c0be8856879f0efc1de81fe863b206418e43cd903222aa1e5c3a1074e08f21d8ceeb1df50c5e18b8d3c875f0c5c69d4397862e34e21c7c3171a6d0e3618b8d3485430a84626438b8542312a1c4c2a118910e1e1508c4686ef0a8462242e385c630fa1bac2e318790dce1718c3a86e30b8c61c436f85c630da17ec2fd18410db617e8c1e86d70bf460e436785fa306a1acc2fd18310d5e0058c1086070c0c5e0435586062efa1a9c30317790d461818bba85a30b445d042ed85da2e421a7c2ed171d0bde17b8b82855b0bdc5c042a596e60a941568b64869b0a945b0434b948e168a1a4ca470b410d1e523859e868b290c2c94341948a0d02199ca410665054e5208152814f2914053405f948a017a19ec7b714a90ca64538b0711550c963e78948864728144e84321906e294a18fc82d063b2354452431b9aa2354c18cc7d114a50c5e69880011a650c560f08a4c8627022c04043119222244c113430f86f601141c1430b94961b2c56d86c886132e645cd80998baa026452843058bd2294a17ecc1504c2305a171cc33186a05b6526816c85c3308c54d8c24856f313c62882a783462932150cc4104ca310a14fcc0117fe2a545eb400b80162fec5f5400b860a0c241818bc306022ed417e8ba505da2e5c17182a1054e0adc170829f00163be477b8b268017002c59a429f853e2d0a170c2e116990ade15b8b5a854f0a9c5b542a185422dea171c2e317110c265e28bd4860b0c0c18082d117ce2fa45eb8bc517a22f045d98ba117322a1c5cd42a5854a2d3c12e8b50854b0a945a94303976e098c5dc430185a20bf45d142d186020c0c16882ad054a2dd45bb8b6f16c62d945af8b53020a2d42181c2f717090c061768b9285fb0bf417b82e3170d0bf61768b9485ef2df40018b7e85db2e2c12f8b8c85c70a841688b7885430a9c1508b68854f0adc1538b58856f0b8415b8b4a85c30b841718ef71dea2c92171c00b16650b8614f8b4085a30a841568b6685430a9c1508b56854f0adc1538b48856f0adc1688ef51de62c8a168c00b16610ade14f8b3e855b0a841528b5485430a9c1508b46854f0a9c1568ef31de22c82156c00b165d0a9e14f8b3c854b0a845a282a5054e3bbc7768b1c854f002c59542a5853e2ce2150c2a1054a3bc47778b1e854b002c59642a196760a7e5228b3680172904594400980122b64005429d80122b5c005429b80122b54005429180122b4c005426d80122b34005400780122afc0054005800a29d40034265800a29cc0034263800a29c40034003800a29bc0034001800229b40014261800229ac001425f800229a4001425d8002299c001423f948e290c530423d948a290452f42279486291c52e41ff9482291452d41f9801628fc00441df801628dc00441cb9466002a0e4ca310015071e516800a838b288400541bd938e002a0d9c9c5001506c64e1800a835f23ac00541838fd2001a0c0c7e7000d05fe3f2800682fb1f8c003417b8fc2001a0bcc7df000d05de3ee800682eb1f6c00341738fb2001a0b8c7a7000505be3d1800a82ab1e8400541458f3e002a0a1c6a3000d05063508006827f1a74003413d8d36001a09bc695000d04ce3498006826319ac001412f8cd2000a096c667000504ae3328002825317ec00341278bee001a092c5f3000d048e2f88006824317bc003411f8b82000a08ec5bf0005046e2de8002823316ec00341178b72001a08ac5b7000d044e2da8006822316cc003410f8b62001a086c5af000d042e2d680068213160400141078afe000a082c57d0005040e0038579000904060038577000903fe0038575000903f60038573000903ee0038571000903e6001856f000103de001856d000103d6001856b000103ce0018569000103c60018567000103be0018565000103b62ab800881d3155400440e78a960022072c5310011038e297800881b714ac00440d989920022069c4c70011034621380088197109400440c986b20012063c3570009030e1aa800481830d4c00240bf86a2001205ec34f000902ee1a6800481730d2c00240b78692001205ac347000902ce192800081630c8c00040ad86360002054c313001102960c18004814705fc00240a182fa001204fc17b0009026e0bc8004812f05d4002408582e6001203fc171000901f60a2800080f7050c00040798282000203bc13f000101d6061800480e302fc002406f817a0012036c0bb000901ae05c800480d302dc0024067816a0012032c0b30009018e058800480b701fc000405980fa000202ac07b0001014e03c8000809f01dc000404d80ea0002024c06f0009011e0368004808b01ac002404380d20012018c065000900ae0318004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xf8c52846c380021ea2360c29113911afe4938a548d7b252c52b46b992a6295a35bc94d14ad1ad614d8a228d4b252452b454f92a2295a14ec29d0a9d1a8e43d8a528d4321d4529469f90fa294a34ec85514a11a6e18280a6864f0004193426d84da23ba34cc261028d0f861f08a5087cb0f9452843e787ce29421f5c3eb14a10fa61f48a508d2f0994352469584be0202016c25d0059079e0f38a4c86b700141ad446388c6295a235c46b14ad11a62348a5688cf119c52b418584ca0612349c2910995078e0f18a4c83af075c525468f83a2292a039c00300e507360e68a4a83ab0754525468d82da291c347466d84c219b2335c92914a919a64958a548ccf1b2452546658d86292a331c6cb149519863628a4a8cbf24b452a465d853a28aa32dc87914a519664398a528caf275c52c4655801228d2329c9d114b119464918a548c9f276452c464393aa2962320c9d314b113de27b8a588c7b18f452444138826294a31fc25f0b8518ee3208a488c6f18dc52446398c7e2922239c63914910dae31d8a4886a711bc2398a6285ef0dac1a98c09053e2ffc6008c0b0c9a2fb45f88bdb178a0bda1a9c3530c860d4c5e282f717ba2f1c1a881e506120d3c15685df069a2d7453c8b5e8c872f5c5ed8bc505ed18d66fb85511bf1073e0e78a4a865322f419446338ed6174c30d4631949a06740b283148c5b229458188aa8c5729340af81ef03d5189e4c88b051311177e2ef8b708b8b171475f46258b8a3af21a9c35317ed0c261848b9c83cb07945d5461d935a264225ece991d36187425e8a56897312e42558a628c3b3a644da8e9a8c1b368c1d48da48bff335c3a08cd88bfb37dc4448df88bf7294c2fcc8d9149102f61bd80bd06f917de002823c8beb345c17d8d148be733946738cd719b2332c55d8cc28be3282c5028a57067611aa2f7c16b08d117b61c18a7706fd17ae4d085ba83d307a45264401880229622f4c27d04ed16160cb82d30591119625a818d092910ce35486af044d0ece117822d03fd0d5e2f3863686030fdc4448a5085fb1ac4359822685c7119452b42e184ba16120a8c1510866292a168cda307663692150c8a9161a2292005c2e10bd20a8417182ed18620bf40058bc505a22f341ab829f17bd002e1ab829f06022f8c5fc800b182517a615b8c5a85c331bc63685e918ba0b8462f45e985da30b41ba838b06db0adc62c42ed86da17a41a98bf905da0c045f245e9981e0d4c5fa8bea86a70bb45f08bc505ef0a945e442ed854a0b445e742a586a617a42f582ed05ee177c15245eb86122e7a2f4c1e51759177e5268b6f00ba2db22ebcd23000e34922eacd5f000a35822e5cd6d101235ba2a9ce290aa6389a2e3c5c714aa3a3c4d58e908b8f292c74784a31d21171652a8ebb0a1a3ae21aacedb053a3b72181cee300123b92180c2d117a60c0c0f2830117610b461aa85c506120b422e2c1e5175d0c6e6a98d5106360cfc52b45c18502092c2dfc093117a29422dec16103de07a216cca59090211244e841e5974e0c145d441e19a020b646814085949a078404281e482e729540bc8173124516ee4c88b09131516e64d0898e8b6f16242c245b582da0c14394826e8b6739bc2388e708b6329544948afb12550eee4288a50876b0eec1da823c8b5f058c2b445ad8a1a295227dc4fb14b1168e52c8a05120a27422d0c8fb11fa089a2cfc6c7149514364f2850d14b10486524863b02421676323823e8b27083c10881fe8b23278447989d88b071f3c43e4581951209322bfca4b029e07bc0ea457d84fe053c127457b8a1e0a0c1254579842202022bbc0cd019e07fa2bac43d087607fa2b9c39f09f22922071c00501ca038c1ad457194a2215c57d88588243292431d81210c6d15be1e5837c8adb0b0c1668abd0ec115ae4928a54889f294c43e844f10e515a613f8276812f09bc13a80970acf0a0411e4565934229522b1ce6f12be39c22b0c98911fe29522afc249150609322aec1890829156e2358a9f08c9156636c86df14c9112641d84488aaf281452b84268aab1fc4113455391b6294a2a8c899112608fa2a6ca9d03cd152e43b8a528a8f242448382268a8b322c650453b99ae0a1466c453590fa2b9443b453390b62942298c87d15ce21ea297c6a70a5b19dc336452b94ae2814204894c8a533a8c1488ea488b7230c22d452795660b0a227c123089d117e17a845e8a47294c46c8412860b0c1452445219b8e377228bce3304da38d2284cec50a11144e56584fc88b71fb422d44a989523b3a284c4a91d9914164ac895714c913e64738a5289e328044fc8a6489c7253c52b44e194021e4451a44dd8d5a264226cc6010c79135e33e823e89ab12d41cd44c98a16084c27d44c794a628142098177024e08fa22ac12708a912fe52684b5082112a6764829b1d95125e31b8a4889271c14381822688bb20d422e44879492181c31e44818e021bfc113446d8d5a264222fc22505811176419822683d707ac526445b91ba22a21a0c34108b30c6452b4457825208fa22ac17d047d114e529887b162621d2227c183047d0f461e88a50889720ec38085c2889320e41134447873a2b0c1cc44458fea2632221c29b0a6510ce3418a548857292c3b786ad085510b627c8a588857292c2c689a50d8910a61b0835d03fd109e526816b09620c521b1c36506c5) (ReplayFast.packedGroup 6 0x262a406ce551017399c73c47fd886619823f6c30104791fae3bc855309521c5c1b6850907151f263e487af11f61b0a3f4c2ff14c51a8e65a8cca8307060c351445794a629242f3865b02ee115c31e47e78b9218fa3f2c56b027e197a3f1c2c1154a0b1a3f0c63b15ca0daa3efca490c8a177431e47dd94b208643edc50b09ed1f662f1863e867b19142e7861a86630cf41988a508faf22dc46285048fab09cc54e8274817b292c05e85790d1d064e0c981fe8d570bd416646a78d561a9c11347d383fe164c3e24439922a296421c890b14ad1f4617d83050c6d1f2e0a681670d311f160a681870d311ef6353852c8f7319fc11f417f8cd205fc2b547b791ea23dc11347ad8ed21ab43b047a992b6257411f47a7949607cc01d81d08a9b29342a684108a1b142c28686408f4b1ab44d089948f472964285821f09f51326528850b011a0f8a115c4c914b108a6115822903fd1e860b286988f3f10dc21a81fe8af307bc0f9823c8ab7156c52b4089811215e2286c50d14a917ae35685ea8f37292c173814d039d1e6652c89e111f219023cbc9011206089a3cac80711491e0e45f840f14a11dfe7278e648e3f393c73043899c86387c1c447139bf63832388cdd11bd91c3e6e88de68e1b36a46df46f39afe364a2ebcd7f1b31172e2eb85ca8dc7337467846d799ba33da369c41d198d1b466588cc68d9b32c4666437786ee328215bc2b718f91b2e6318c7c8d930adc63b469198c631da2e3c5c70e2637f22e3c38d0e2237a21c6c38d0e1e374a1c6c3670e1a37021b3c34d0de636aa1a6c31b0dc6365218dc31b069a0d9c1c68d4686370c6c6c0434d8b8a0d3436b8d088b8b170c3698cf28b8716ac3688cde8b5710743668cc8883b10743658cb2883b0ddc3648ca286ef0dbc1bb8c8c86df0adc1b78c788627097c00983cf06250ade1ac82b718c90c8e0d6841c86430efc52c83210646294a040c25f019a022c11180808b5320d42e4825f0dee178c2e1452f84c2240c381852e8b4f23a42d54525937e16a2262ca1b12e1129e50d86908847289c2d3430d944a1ef2057c30d015d100e211840280c3108c03043b1898a129a19ac4c50669055e2628156868714941a142a5854a1c7a156c2a517e20ab42e38c0686b30a941ac83b117e514a629485c48e2b1c542e247198a521c623bcc7150e311dde7368e7e8ee339ac73f47659cda39f23b1ce6b1cf91d667248e5a8e93392472c47479c2e0e5a3a2cdf51c111d0e6f98e088e8337d4703473f9be6381a39ecdc71bbd1ce66e48dde8e6b367c6da47339b4236d2398cda11b6d1cbe1c38d8a8bab17546c5431799fa0c5a396ccff062d1b8667f86e08e573354674472999a633a2393ccd519d51c966548cbc8017002c64c47238016325a38fcbf106b10a9638f82a517951c7e5e38bdc86073b4c181438b9da20c0a1baced31dad0db67688ed685db0bb4640430985da31fa005c2ed0016320a17bc30918cd0bb638f836d07160dd417b82ed185d1c7e1848c6a8e3b0c2463443039daa0c0a254cec70951171675b85c48e333ad42e246259d66189238bceb10c4914a674685288e2b3a2c29445df9d12177a2a9ce870bbd0ebe74183ae872f38941cb438f9c460e3a28bce210a2e154c71645178a2e38e2389cde50e23373c387cdbd0e1b369c379cd910dc70c6c6be43879a9a0e1a2eacd4f070d0dce6a5837286e335241b845cb9a8a0d9a18dc38d0b9617546a1831b1aa917562ea8d628b97172c6b843179a220c5a370cd13062d0d4668783508beb34341a8434f9a160d3a2ebcd0706990e3636b838d0bae34142fa8d188baf175c69346d799de1b4e66d86d1998a1b3665786cb993e1b26644837798ea0dbe15b8c6086b3301415642b78b8e0adc1bb836f184e300c1ac42b7856e314a2e3cbef07632f1c5ec41e596be07921aacb5d03c90c0e1d8830306aa3b82181c3031dd10ec61d885c706aa3b7a2e3c3031dcd14a62948ea10b8e3a5a294c5291d55177e2ef8e9f0b8e3a522efc5291d510ebe1d78e9d0b8e3a4a1d7c5291d4d0e5e1cb85531c610e5e28b8e3c871f0e3c2a98e2e871f145c71d43898712154c71543898a2e38da1c3c38707120c6c6ae43898baa35aa1c3c5cb1af10dce1b983870636356a1c3c5d51ad10dce2e58d7686e30dc41b9831b1ab10dce2ea8d6686e3172c6ba436786ce0dc418d8d5686e317546b243678b9635ca18bc31706ce17d469043678bae34ba1a8c3af06a217d468f43518bae34b21a7c397069e17d468e434f8bae34aa1a6c38f069a17d468d434d8bae34a2184c30907120bdc615837286130adc62b42ad855a0e1c1b8836718510ab615b8c5483cb0d440f28309069e0ab41a685de89f3387470d84f91c36103c70e44f9917e29420d6c4f9149106ae0d581ad014615ba0a3c261033a05940a346c784be022404046839496268434186ca8b0309fc0a785810af916de12e85b68a5b0984296457984be15e22c8c59114b115a60af856889c309840cd8167028d136612f85c28997281452b8a0b084912ae26c8a488897097c225400980121382237c2fb0f2d106616a8418875712ac148846f0756132a0e9c2c3154e0b1a053c055060a029a0e8ca4b03a22a640e9417782ee294a062c263018913f627e8a5889eb13d452c44ff89fe2962230c46114ad1b163668a4a87c7))) (q (ReplayFast.packedGroup 6 0x23645294a018ffe237445245bf8b7e292446c8a5293db27b432e45bf89d213444f888ab0b7e092414049ff8ffe22921dccda3077236923dbc7b70f561b0a4fcc40d07c10ede6d283b71b4527de6d18ac91b491c4e389838893eb22944f8c83114a527a653184ad03ea10424f3c80505f915563fb855492ff29340d0897e93cb1ac4484898883af22f445841d59496075c53d81d493b3271411388051149275e5e2829f17d50c964d98324937f172437489be832b06440ca81fe93ab1a044d0856a93a7091c036824c93a3332c67048c194961634460480d8aa6242c40645bd8b7a29322b3c27f0acd27260628280938f118405d8468938b20ac41782269387201441588a6937f20bc2f2863e90b70ef4196835d10b5234652a89e311a126ee1648a91058126d641688d90c5926be106857a93331dec4cc4591940a16424d4c1ff0aee00b24d3c58905c1268e23a8a629333230c2c6861891031e0c46188808e9f335c3a78cd888b3292c16d868e867f0cfc22c420b86fe2b041be42098412082c531498f8f0622aa4c2ce031cf2384c733838f1303242c72a497f896a0c524b8c32f047925b656083e692cf21c43d48a5702d220ca2e8c5d1047d258e2ce863888ef11dc4af8a5692c3235432c49538dfa254650489da929f29441f58a8507c9253646c8a48896f21c4001823c8633295c1cc839d096e0c64352456f86be15ba4a5c7cd0d8525264f189da928f053417382469273230c45347b186621ec41f1492d914a1e544028492925700e41be458391aa160a494c8f3140a276a493c09307cd249601e849f06f5248e52c88ef14a620b4321459d8c8a1672490c9e314a9073e0e7809b0d1d2476524836b15c618e248dc8c31151027e123809f049524661978382922f292c34089a10cc11fae3ff87ea922b00d40ca81ce9227296448a843d122615d248aca590a1613f427f821d079d244e1e787a291030de45638380908f142c1f147eb91ba22920f3ca4d02c207bc0f3453394a214cc34e42f786aa31cc5268a4b18be20f417b8c7b191d1d1e1aa8846897b12f43f54715897a1c5227cc4f90e8d0e2644084f907110ebe25e83ae8a2f13e428b471d86aa1c722e5c81b0b950c6e1aa881b03ca0c6c6cc437190360dc22e1c35503ca170c67b437390360dca397c81b0e5d0c261aa830892230d5417b42b783ca0d5415b42ed86aa0bb21c6c1e510360d541c68de6869b0d5440d81e506991b4e1aa81e50da516ae1aa81e50b550d9e0f2835510360d9c6df46c983ca0d5436445c586aa07942e2490f83ca0d542e18cf086ef0d540f2837686df0d540f2836e86b30d540f28358853f0d540f2829e883b0d540f2841d19991c9600587248ef312f43bc4529897a14a238cc4bd0e31177e25e85de8aa712f42a9475991021d623a4c8810e910e3e27c838e872f13e470c8396921b2204722490b9102391a481c1690d3123fe0cd819f03fd23be4128a5291db295c475c16b04ed069e0d381a903fd23a629d8ce48ea7265c4ce8a648e9f1d4c3a7823e8d8b292c3628ae90b3d239e0f18aa903d51b8666b829919b117561d3803907010d4640d84f9110212f4661853b0da2338436b8cfb06a21b841b985d51b0e1cd46cd85211b621cfc6e287471bb21d246f787631c061de470984a9071e21f472385091caa1c5c7338e790aa5238652c86fd1412194a46dc2d503a5235e600864d17fd234e0a88681049d234647987a90cd123360d088cb85ea0b22464ce791cf6158c72f8e62918f292c2c488c18ef6198245fc1e506aa31cc1bb48b9917a229a45ac8f90c9d22be1d183a514c522b61e58339073d228e0478281049d228652682f5113f05ac0f4489d8c1a36c236ccc85107a1b64525489b89521c5c284887c91270bf44c4488d934a203a444c95f08f2295a43dc99f13251c8e52a89e10f6215aa005c3550e462224638888710f6002a444c3090015221e41e8c5c910338fc21c8e4086ab308c0a88c2483cb22040f2858f06a9220652583550082079243eced9060521ee17b82ec8bc3178431f4879832e21de257849490eb12bc2304873809600bc016487192da25ac11f486f8342068c4c5418191b2294a0bac18102ea1a8220dc2270a8e1a2c20d486791f2276a239ca4b044e10cc33a8114822f043c08b8472830718f4086863682f305e40c148658c92192c532453395c214ca430ca49047e166409045db949219142ed863c89b3178426c485f8f9e255242eca4d00ae293425d816b033e0c523c0c7810ef60b140c48a4a90b70cec193440f881e23345284859806a00b224bca490bce125a39bc5e70e6d0eb61d6823c90af146c2804083813a020a409c2f5102521565298a0910a7179c32c4851990a081464342ad99220a966398690853f0a9414f82ac909702442bc484798e60c245268c93192a20f463d8c5d05ed21166d688439b06365a420cc850daa321a41fce6f12da39c241ecc8503ee321a29aca5307b614d420987c70bba08fa29ac53514a520ce52b82e3158611a233dca4b0cf61b5433148299ca2398a413c7c7047d088e6568cb4844310cc33742178442088c0ff4215842a085c0ff4825940a147c52b41238d3e048c32c466f8cde19b2410cdef1c05020e0418694903734fc1988d409027068416048118226042c23941158cc20454331480f8866) (q (ReplayFast.packedGroup 6 0x172a017c02f041501062c7804114951fde46187f711512c0e2b3823d0126093a580ccad0a7632d44e84aff85ce228a2a5ca530a962c443504afd844e2714361436f978a29245f588d706dd2bee2b3827886b32f141ac4a17996e332c50b4af98986366a406ca3b1019047e08f811d0a9521fe37686ef044d0a3e1e5828f115d0d661ac829f11ae2fb2434c5e710fd1aae0d086aa90c70f6c4318869030513863cf84e08a9f1ac433644e389c62c042a74af78ace09321dacda3076a3692579c34f19c233d2161c4f309d60b0a578c0a3047901be1f1806f07d50d3e54b834e8b972a5c2e545f5952e17d2396ca970e590c5e54b8316869b2a5c1a64367952e0d9a576c9dd10c92ba646188b095cf16b43274ae3881a2942570c9b31325147617a82c0864b294c28e832490970fac1f3832f1095141e281850714f90a76283829c92a315045484269905a2542133c26904ce0c5202cc05300b209ba56fc2d30d552b6e6ce889c95b32964416865295af1dac3b048fd91fa2752111cce50be617fc1114ad591fa17aa569c5ad13c6091a444c477111208f2548c8cd1522204a566cc850dba321a50bc53b19c1194624e8650896f222425b43ad822a285c33142d19b46369416883ac9593278449443d187a22942563c005047d12de23b84b69107178c31b45d1892624a21e8c5d107a114ce52888830a6521d643a8a5695870f2c26a4abf850609f45314abd8346117a55dca49002e00445164ab9900e2972559c6f50dee089a558c86714a92aae345866c954b2a9452b4aa9888e11ec4c8431d8ffe0c72552c4bb08492a7e140808f10f92a7652c88370ca5128e2518a551342292a54dca4d05ea06842134a979a060bac68042ed85da31cc63d4a958ca22a4e58a856a951f16b44f083e6951b02541738247155e0912545c50d11f22952544c59b044d2a1e2f38182950b02d405c83e89507032406083e894ff292c3b48916884b295c28d84248fb729641e787da94fb07d40f88a6294f3294c32c8b0b0d410b8e009800f14ae1e7c28d816905c529de11e8567012629d60358a1d14520312539c99315e22622538c02b008e078a293cc5f0d96292c6478c91107a31c434842c58a4e0b12507ca0f0ca91aae10686aa94df0bf43c6876094db37fc70085fd1bc61c3a533ca4b0b16299a535c24d13a6028c1e54a69812a091a41bc83714a514ce3d985328d3f294c1ed823f0f8e1a7a533c10f0d8916de07985b694c339d42ef4a5f849a2a241274a5d905a236445245b7886616da491ca5107d22a241f5490b8a220a72476c805100e1202407c9a1101d1cae4f586b48e4f1cac3938cd719b2333c6618aba909f201c4c541258c32049430b47c385aa046610c82cc8223046408886388eb329542828a6513d61afa3a4c7f5109d13e627c8758872f0e5c3ac4371872e1d221a7c34f06e10c261848c9285db0bb464a475992161d621c3c90b1cad0dce1b9881b070e36323c2c3731b11130e1b98d86871f38541c7444789862932175c2eb0f0a292a18cc44706311ede3e187b6864b0c9452b48b58a36248a412ca09140a209447647f3916a29623c0c76b0f011f263f987c894871e24324836a8b9b1bbc2e6863e8f97061c3e545ef94ae146c2f74313801a0c4a20dc0f90835216e21a885a934720bc3ec45b39cde39c42d989a291cf239c526433386620cca3ddc33114861eea36cc6d9190d1b2e38e86ca889717942254a5b917a22aa527c807100a089a523ca050c9d29165048642948329642ba84f6947f29642a084f6947b278452c45318a62294a51dce13071d28e628f864e946f067c016c057005928d6250829c94670b5c1678a629463296440383110ca528be47c89e10c9d28ae5258589122d275633c866c9193295c4ad87c70d6d21f610c877785aa092a3a3c41b044d1ce64ea8a54883703d407886e708350f3645e83cc8b7f13e43a441e193e207844558a5311b22922274c3b70772298a268c36f06ee151441e8c7083c313a426885bf03c2292c54c85c08dc3126c457820a83c327c40f087ff114a235452941e193e207844528a4911b2294a156c8c914a617f4528405d80ba29320f0ca490a821fd43068d8f1af6078427484d109b6201c4028a2b19da32b464d8a2f05a631743a38ca719722f1443e82d517ae0d6448886cb055a329465a8cd10be633e42fa83731b0e366c6d886e10e4a1cac18b872f0e6a27c46dd8dc50e723a047258ec11c1613ac757877711b2294a3bbc8ab117a29446e688c91bb237843a084f917d61d2445f86cd19c233d43bb4a2f949228bc46c8a52945f27c426884e911561702516c9f1079e294c52888d9117a22aa515c02100320acc1558a29012e286c3c68a489453018c033824a944f201c40286fa944b23c44d987a4921b37fc28bc90d1c1e145a3bbc34f06e2360c3bb496592ca39c2511cc850ab2321a510cc85040e321a50fc64d149128760378075049501ae03580710495286e356876f0df61d8250cc78d0ec1213e40488af07051bee37d86f9044d2136426884f0ad5285e0a0823e8eef392c6c7889d0c1a365c6e28dad1bb2370c6f78dd51c0637ac7098dff071e383c48585171caa24343bb49c9860a2722464cdf707fa37e243ec8d714911dde52a8e4b1ca239a43bb8779095221f428487171192154a505c9f1114a) (ReplayFast.packedGroup 6 0x1dac3b04b7b855a1c4a1a7c6d716f60d3a3b3c7670c351cae4fe872a97671e146cd4bb19c020e3a5c8c5bf17212e4e2908b3717252ad603081588ce719cc336438b94ae281455a436d86da0e2a5d7cacf09ed2eb614f86909757366c5d4cdb1166d2e9e6f0870e96ff257422748cb8312232a5b6c38917d92d7e285809504952d163728ad6859306241644b35995a32d43668b6c9423284432a4909995a16ac2c7853a851f2364455428d851e0a3445741918322083a25bce6f096e39c2433ca0910cd09a6476826890970e2452447b794a2103442544d981ee03bc26c44e1845a004c270467192121bb4338472d81e603dc3db43738e5a0dca18bc31706e51cbe396872e89530c5c397437589520dd21b6c4a906d91cf659a873c96732cd46ed4b37966a3762184c30916710bb61768b388beb33ec2fa4b2199222cda2e8c82d0ba1083e1078b5e864b146c1924aa991b229222dbc0ef0b6d10fe21c843e948723dc5a244e389c6295a3dec4a315511be65218a488d171be447b868b0f79054e0a88152869301741a4434780ba0d1a56fc07516411b8e5bf89028b971b8c2e5433794ae257434384e2864f0cdc193418b83122b7a0c3c18b030e07fa487c90f0b952e966cd8db097471ffc4c44233842608cc13b4ba184de019c13b4b9f8bb208fa5cecce10dad2e165c28a16973737846f54b99892623922e1c151048d0d3e2e1834e8f6b29544cf87b50ad52e5e46c88aa8f3b1ea435c45258a4a1e722edca490bce295c50985db0c7a060c3d484e30d721a243e3859c972b16042858a7693ff041c113463b91aa27fa164c2d304320b22090ca490b3a18ec0904b938e7e37bc2df8e03172328ec25ece5d14ae2954725856309792e3e2a286cc967f040459f46e38da614ec3714b8d8fea23644584b8b91b222aa40dc8bd10352e262518aa911e229525c3c9fd0ea50bde17b8b368a4f149c59b4b3b9b5e2cea5c2cb7b19c12e0e5268c73107a0d3210bc1ff042e240a5c0c3cb10152dfe0a8866896fb06245264b7b8bfe330a5bcc8f113212dce5b985ca8f7305442b5474f919629321aacbd718be292c5248beb11ae0d522fbc7b90b610a2e01a837e850f335c66c874f05160a1c2fb4b778ffe2c5a172c1f105c92dd61c38e66869701741a54b7396ae1b8a5a2c6e71689185e6bd8d8f0c1a1c322ccc5991239044e089861696e32934639883d0b552abe62f8a4b149a31cc41e8aae96df365c5ae4b6d8a7633825b5c26504790bce17985e896d333e42fa4b679cde22247384b6585fa16844c84b63991e2cda58bc98d162e26225b0c3a112312d7e0a6890296bb36b459d4b5b807a1162557c6910a890d6e1d0835a95332abc13846978d12257433f873b0d2d09261248a9904952d662a28cb696af15143684625875e1426312850896ab36146cb4b539b5a2cec6ea4b5194960b4c0c481d494f726047578a7a922b24545254b4f93c2276a5a6ccf5069d2d2e01d83a706fd2d265eb8a4917d6235c3694a7b9cce39e42a9889a80bf017402f487b91e221ea422c8451675202e1c18a7b070117162e285ca897b1d8c4c0880b09792d1e7378b311ce10b96172868e968b1a2c4ea46718ce21a1c2a74595884616525a1c2270b9b178c2e6470d8de61c325a0ca0114911ba637386e9044d2cfe07d8a5307b61774291492f8f6624ba59eccd70516336226cc48109b1037e06f837a966716d431c4b1d85e20b3c1644b0f94ae292c4ae867d09c604dc18541138226186a422cd8f1af618344224b058bbe226a572c20d11992b264cf87ef1329239640e8ac88cab239432a48618bb62182530ce791cc6298444d4add94aa1ecc5824a9791de146c327429599ae0a5466c463b95ca18ea40dca4f11b222c238bc263047d14b6345852c86cf0a641b3861a8b8f295c599822689a31c5c28443899032236452d4355961e2f1426841e595ba2f145878a970712206c0f283550b8e38321a8cadd163a0d4245fcb0f178a22fa25ecb1d09791c3656e870c86372c3c5e28a970635170e5e28b0f0b851cf656e873c8a432b7429042b7978a0ada1c6cadd178a2c3c54b838c8da72f1458786d28b572f1458785aa8d932f1436445c5978a2c3c2e2490f978a2c3c4874377978a2c3c1bb429f978a0a7a2a2cb0f0a8910765878bc508391c96587872480172c3c0058ca9197d12a658e84a88a132c742844b3b95ba370a59ccb0f194d2cde5878ca4966b2b746e24b338a8e1a2c3524ab58f9e1ae227fca5909fe2ad427b4367881e0dea1a6cb0f15ba2f141a6870d13ee0d9a44dcb1d0e32226a051ca4b029e0754051824c9663222413188708fa3058c13f85af0fa209ca098c12b026215aa003c00714c52cbe5958ad2965b2684356898a9657278404a8a508f332964411879896532374593c7ff11512b165878bc50d92151444383768daf1b5c1a74379958a0de2592c9a113212c8e4cf88f913152c860648b1f814a08f20aec78d0dca1eb20a4c15d02921a624fbc9f71b1d2c765298b1d14ae3b0450a8ec2963b3b0428f8ec295bb36e44f88dba8be733442f942998c362b7430f429585320a5411e4b15831e2932587cc9b04363272474ccc3199e23a2586c36b0c060b82584c03b074e082a583c03b0add20064c08e668ff71fec4008226960b29544ad865e832706640c9458f8dc6)))) (q (q (ReplayFast.packedGroup 6 0x2d165048c7096271dbc637467581f219d2508cc031499087e10f8bd891eb308452645e191ea1782473c8e714990d5e1ab8a4888cb0d7c23249b98f1a2d12289c447137113d652c851309e9195e52c8657162619021c6c83b0719207e3c98a108b9b207c2e644e1801e13823f6c7ed1bed320e50e809307c9291e5238a589903007400c885098ff008c00f88508f3700f43cd4c7d949a0624450476785f61e34137400991be26c400446498c921d9a564c9b315910e3e1c78dff1c0217f46e6870e98cb31945284c7991e6291a606cc0d14b1214e5298a1310a531de132863495db277c5764c75888e2642499c9330cb123be47788b51632194a5facbf514b12bc60f48c4f15e10e761ce8a81073d135e4d084d687af0cc41eb85c30ad531c650288ef14ae05ac02c4b8794ae23c43ff8b290f9e26cc3eb88b7132a2e1c35c4b0594a202541f183e7013e02fc0474aa19cea3ab45824a6194ae11ac55084668a4b0234108824688df29547258a60868f11bc292834698df0bac5724675949610cc4d2867493ff040c633412d825a27fa2c3ca4b08e6161c636c6dd0b3d09c603a806904e131ae19883e2830b09fc0f781848fdb37e415687ec98d321444844a619ca22982633ca490b3a08fc2ee8638883f0b4c5848a7686870d0c20f492394a20cbc48c80c31245298652b8e5d0ac62982632c32d07c5230602884108d0b292c3bd89168ceb19d446042218d0a0882631c1f104020c2a630c23d0af20814185492794a2143c1fc892698b7126c1054c59949a068425a82f517dd315e02e808515850bce10982f298ab084c55f824c987f30fc52b4bef8a9a07a40288bee84f701d4034827a98a726cc4788a7298a324146194c4f83d200c418a4c1998322632551caa303c531360b683149897086c378857c9893268401e8a4a988f23e45964a4594b223864168a4516322382622ca5311aa28143e7882d0245310e0ff88ff00ae07b2620ca570f3e30fe19c8aa4987b0f2c1468c3b8126092261cc82f0c7530de6f887450b7e1d8c3bc830309a2154c73c8e67130228ec61acb9b1c0930ce4d987ff14e530c62d6850b0cad30be10682d30b0115ce0d6857315020e724d5c9ab14a929a616a850b043229a2616c2190a16027a09fc141027e0c2a3d7c88f112e29922f0c7af12950e3638085e083cb0e3438981e5185717f46e64b4d883a2d324a4ce010a2d0e1619783848b071bc44a443638b06294a017c363005e07fa614c3e507c602fc11e801900d2025a613c8d9082d2e160498b8504912c1e24d801900362c1a612c2e714d1308e0368b84984307bc0af81e8983f278c3cb89da983b278c4168928983729340c684b518052ffe5ff8a58888b111460ccb1b13151a9652a8807149e168435243ed812628741f64c17831229322aec2db0ab92fa60ff8429005b23fc016496d949a06245f443e594a225b41f24b8594a201d44b68b8497a31c745268c7318f62f42111ccb511d23344111491b8fea246a60ac06300d20f92609c5d3117a186a5c2c07500da0f92592c2a7164910761ac871d18f62d8c65b841d170a1512172c2e51495226e2a9889a982326844c547d58b26159c3ea434f8b560d3a487ccc3121d303e52c84490c812f6600683cf011a1a525b7ca5311b22dba428cc85190e29344288bd882d307fc2c9816904ed303637e86529817296441685a2971b230c4168b8c98131e245324c0794b2281456c4c0594ba2922601c1f300a215324f6ca590a821f7245dc8bb13d915161ac871d18f62d8c3488545166a32b42d5853b0dad21e624d8878980315643314bff8a3610b2555ca5913c22aaa5fec58d0b3d2aae3cb86408733102455540b7873202dc1ca4bfb904a294a14bc2fb052d239e0af88e697f3236422b4bf794b21904327821b10492fd6249864097e7148439f4bf197e22922146c3a1074e0a325f8c38914a5115e0c1845697df057c11e47d5813a1f525f4ca7d03d12f9e4208acd047d1fa63b486810cc50bc617887e8851b0a4c1464be582da138a5f1c3390479135e52a87a90cd22b7426b4be1918e089a1d6c3ad0cd1023e2b3808f04792f7e3b78760948b296437e8a4497bb159c09d8abe97b706940ff8057084d2f660fe823c97a703045e9469f90822b3434f4bd580a20e6223aca55134223e42b5447188ea11c45314bd3816a118a2c8ca59103a1642549c9b114c928be5178a58848b02841224651952619425a1c33f1549176e46c862c87a70f4c5a141a5834a176a14bc16d06290a4e14b829304791f2e10e87ca97a30a945e7c88716c5239e0fe88e6979b05840f6496592ca39ba5e5c21f0d8d29d652a867d12ba19aa408ca4f1161045e40881170ccd023e0478a7497930cfc1cd4bc78bc61962512c7ff14492f1605f8566978704ec0394bc180ba18da5dfc33f0f9e0e6a5d5c33f1585274628d816b04dd23ae28d88ea90d732d44e88b4c88cb126c23242a58d960a9459046a58cee15aa1abc78d06ad19be343866e8bb706740ff45c799c217d22cac4c317550d2e2ca834a8243295c50988f114921e342ed886b0b8e1a9435c810902412dde17e8b76977b287411e4bbb9b621cf2090c68912b604822ffc58f0bfe24225dcc4a30ad52ede0f781d496b72d6c525428b86c20a2a5b7c5e70cb50dd66c7860d16dd0c0e1ba8302976b) (q (ReplayFast.packedGroup 6 0x2604733846f0a2e37fc6f08dea87d71a0436742e1949e22a213cc8c30aa901c603186ef0dda1d5c3af8a551492236451589d880cb293464c857900ca01c413c407d8fea267c60c406380c62364524406394aa32342b0858700fa0aec15a82b11492295c5da876b0872295464f86450c9619544dc862305c203e44ea86790ce205b42ce8c99000a1a145268c9f191a0fac03185788d0b292c1d689a113de27ac60042e193b2293c17086031151161e15a82b1149226e4526885d1979158635886b31492236464f89d880fb01f452444cf938a18ea0fec6d30a761b5a0e0c6b1148501f646c8c9f00fa1d644dc407d91b22954646843900fa2f7c34089a10f121e442678a5500fa26843408bdf0d5a236448d8a4d0712294464f8c8d0ac21dac21c82bb056a0ac44028a4f04c227540b68c9903fa10e43568c9f149e27540b68c9911b2246c526838914a232340e181c103de082c1e583a107d6018a0fec6850b0e19ec331804103fa08141218a2d00c608f41e58005065e08fc1c085cf081a103c30d44cf965a1e94454842f116e231452b8505135a133a3acc6b11999133e33489eb14c9090e0b682bb0562009c42e897f052e295c223890680fb236448d8d7b13ae1c741768bd1197623a46618aaf142e17d42618a4b00161c9c3978c9f14aa32342b0876b08720afc15d82b50562090c46c891b1af6275c38e82ed17a232ec4748cc3155e285c2fa84c3149a292c41e8c5f00161c9c3978c73071237345288c9f14aa32347058439057e0aec15a82b105520cc4056832f07d630540b6807d02d615dc52b8b490caa307475784cf02a219e457581d5149e27642bc88a90d662cf445b88c50c1a2ed436b87330f12360c2908b870a0a2b6c1ba84e30eb225d432f4759966e37547408b90899f295c32a8c9f11b229542a78a4f13b222a435988b7118a2ed43c4850519921d62121c243081e263c04d88a913e2279c5278bb513aa1e243c8816d182a0e84650847d0f7a3a0414b8b9300ba133c599424391b2246c64f8a55191a158421c82bb0562090c50589e7149e09844ea8a2d02da009c01283150f7a0dea121c56105760aa452a8c8d0712294452688d91236292c405850b0485333635989d8999326b42714c15949a018c2bc8c9880c70e24664806300ce133c13b406380d2018c1c48a51182a2b041f34cc984de09e42678c2287d7293421c8a0b09be279c52789d502da3264137827700ce15e2121ca4b07c60fac03780c30af2090c0ea4cc78c062c8a3f0c7e114913316197880a8cab28343c889b10ca9313662689d48ac30afc15d82b50562275c2b08a48991b323452c45618e3a0bb40058a55091a10e44048b2d0a4e32ec3938a4b195235ec740838911b229745288aaf114a296465b89f1105e20ac2f982fd0e5e2ed465785610f121e442fa84470986142c5c94cc1972232fe1ba8dd4997b1e7c02989d0972723d475783891b9a382c7258a55169e2e1c6f08d8f0c1a23046cd87350fda36c45c9442184fe1082659c3a1074e29da658c83d0a8932be59a8a171372330a5d1c9b317452f7e3568bde816302c401481fe995723544fa4ca9918624e458888a8994f167431e49398fea24e2652c9f10c76294a651c8350fb1026e4168b9680ff026c03f8c9899430e0c2078ca086cf1a741b340df881a037a650c37f008217b430c4a9d95762a72460ca4d03e6230264fc5c9134532766308bd89937293423286ad14952c8e40382e0958b31cc5268bd711ae2b1243bc42f10ed2bbe24d835f1611116611e8579006e11624d5c7f516450b162bb82c485bf0b7c1664859865e0e02332caef0cc91e6e02c82ca8aab155445443658f36292a0ccc19906ca2162328c9ab0ca1131e2f184c70c7d13f652c84a509fa0892016c0cf006600b264cca4d03d22a040f5455f8426157a613c6ad1831286652985e71426309a483c907086628644038c18920f241c4028992943310cc2a38990907729242f388d90f1a18f238bc8410e2e214241cc6fd1431112641c883b089210cc4274c97854e1ab452682f50595323647c8c8c992b292c0c48b5a992718d400187ec986b2bc40b0823c875b292c52a8681134230d421983ac8f2f1e5c52c4877893621da648c4a5141213d243bc35f10ed323e04a8c2c8f2f1e5c646c9e30cad170e04685c286230c4452c43b394b20ecc5a74aab94b2208c5554c8b9cba24dc72f4c89962a111c5084c3594aa1a044d0817e915b22b411e4b919c9637c43a28c35172131c62ac859e98df26cc4c44a99953209ba610c0f301de224e48289b311252bd65028a4715ea194a601c51717df2e9c7004bdb949a05b417a8314975f02541238b2f0a16193a558ca0915612d3e52c8baf09f52ac640e88f9169d2ab615a82a90495287e2d68ab0942b287c06248ef94961a9c330411985a60462451c51b11dd227e52684b1113d1a76020861e8a3f083416a88a2894b147c52b8a1514a505c652880fb02020f6c40e869c824305c4090441f985e107a184c309190a0bb44888c5f18ba2ab464343c194b2294c41683c087b3292c4d584a4868b01041a243d787b20f5a477c8ef14b12f665f78a4c8fab00543ea434f869e1512537cbdb1499206e40c881a883b1bf4537422181ea08821bbc377083900b6008802c873303c41cc4b4d86ee2d32433c82d10cd) (ReplayFast.packedGroup 6 0x2922017c235005e0e24524402f8a1600bc3ff88090d5a29544d080e108720aec15881211322111c10383cb009e0cdc6e6802f0ffe363c057860d00c632b439280dd17ae0d6438e82ed19721c9c6bd8a55134204845e882230e5e1cd429084390d5a26444d8861d088e3a04403880501c2293415f82bb056229243568a5513421dbc7058e4b01aa330c58085f509860b4459b81271d5e37846f787450b7e055c6fb8df919260c0433e8c9c82af380c51d815709790cde52b879f004e0e6c2268314846b29441c48a48809f018c15a82a9009e091c02d8a48840f018c28582b50552274c02d8a4882af21743cf4127813617442c38493116e277460487608243018c285880901c202bc15a82a908fa292402d89d3048e0f2c027820b004a15d2017c6ad14aa268407080af00c610e415a82a905c2262c20788bd091a11f421d843d14a2142c5248a0b00b6248c4e98247047a0f2c027802e81c3018c154802300360ad4524838914a2142c02d8af681ab1e3450d40b18046007c525814f0af22d42057c7f51951029e5a881f31495028e0a78b80812f292c4d0858911dd016e06a8a4d08720ac402d8a59105a025c2d680b0812f294446c805b14b220b44c78a5511c22934031843905760ad415882a901362ae452e892d0ebe201460586530cae295c2528825168a12ec0b58235012e09bc52c807b02a2028c05983c1015e029a051c569151e30a41f18c65017e1e9405140d785fa2e8a062ca51143a024c61180c481ab236448d40b1846e2fda057c0af0785028e6308c4280b72944031850b11b20ad4154805b131e27c46418a55056a294446c805b131e27c4031850b057e1e0c04d8b4f14ae158c594860d09f6129472e882f05c2293c403880913860bf46c78eaf081610145608e0b1af632b406e8bd706b21c741768cb917a2088c65a81511b9a1c943938a4d0872392c15d82b10552028c52b8a550006006c00e87a500a20e9c63080b111b225744ad87a90b3a1f7c3aa84110f7a3282058c66b0162035411f868701ae0cda051c15701c225e44d089731d020d5405181210d9a1fb46f0835081c32944031850b13e20ad415f84fb094a20bc17e8b4f01ba293421c82bb0562038432385190a2a081c64c816d04b6153c55687570132186a070ca5711b2037421c8a5501c219143ef85dd01621d6c3aa866b0a9e186c49d812681c3295c3d4823f14ae0994343833707961adc2a7844710da1d6c070420798c629f453182070615049e093854a82af001403f823c81c32f045df40d78d6e111c5df40d5919205b464c40b191b204040818c670f761efc211834880b72944031850b02a2293421c8a55057e0aec15a82a90162003400a825f00b6013c2648c2d04960f94198832f184608f400187a50cd60354358800300b6005400688d90872295415f82b501ae000c02d8015001a23645268a55057e0ad415880e1105a22a2070c00311b210e445280e11012129456783cb00a2295c42c8a570cb619642a88bbf088e0cda070c05300b6236427d892d0a9e05b402c87670bce121c41c40d781360ecc27d8a57094a25743d485510fbe17743ad86a11276153a06ac8d913b2293c55c88a905c102c652880630a1601ec52682bb056a0ac415480b101aa097401380250ebe035c50589f109be201414780970ee6188a06bc75f14a2142c06b832f1906188a06bc3ed01c20e0206ac07b01622944031850b01ba0aec15a82b105520f3c06a81ff01ae02b40ab83ed00fe2e040a948a98766295c32a87d70f521e243ef48598bba1ea23d2c4a313421e9a3b9c3a110b1025e46c8019004228a450e806b0126272404b878d0df6121c3b0462388721dcc25187bd0c451dce070837c8ebf23643ae875f0d6227644e285e3134612ac147462382a201fc630841081c301fc1e540dd80c6295415a82a9019e033407080dd1492188c1c48a510a1629a403d81ff145a3192369c4a318920dea342ca51012a142c632462391b210e452c882d051e24b43c187990cae16b45958b2f00f607fc0598c648b0f26743b988c513be1972168cd8f05a22e922b0ca590e06301a237c389172e29443c18b090a162e54617846e8aab29643828c0a88df32cc48c406380c62932038c05d088e0c52031ca4900c61bb4377807111b2276213cc65f15d619aa038c27900c61bbc376875f0872155403182790ebe10e452a80711342213a038c2b1056a018c37286f114b2097465e8071107a1bbc3768a4f08dd1556527898888df31cc62f891118f62d8c03186e51986275c5578a1704f2295c63983090016244463d8b6319761c9c03186e511d229543af8c19133e35ec39789b31b1e183439a85f50986366c6d8873d088e0aec158807111ea23043f68e810de2382c17082bf1d5e392c45e8dcd166e1d042df84bd1476380c6f08dee87d7360c65f42e191522c44453427980e2018c3728cc30de23abc52c86ef0dda1d5c3af875b0872392c52a82bb056210bc21e843b14ae39742bb884b0ac6382c5248beb17ae37344eb88d711b21c743ef82ed17a2002c65d872711d209e46bd872f149a31cc562883d195e17d426182e1149e22944e28b0d00ba166c2cb81050c56363c3d48c1b0c1a25fc25f8d9b0fda1cd40b681f71b6214842718b3712ea1d042df876307d6317c0fe8d8306ea37546f88e031476))) (q (q (ReplayFast.packedGroup 6 0x27642fc402794aa293401482bf05620aec2328a4b13421dbc52b802714aa292c4d0876f056a0afc014833714ae28ac43f8227183a1d8413088fd04861f6a013c027016a03c4297867702da0c2c64c86df1492195409340b5844e2ae4524402794aa293401482bf05620ad415d8337064e18ec2328a4b13420d7c1548a590a16292414781910b82098433b87db0616009c01288e7097e2b0c6598c61016a22021d9c6db0d810e2e17e8a5511e226843408b2d1322213c3348a4f126a21fc47e437995ea29621aacd8f0f0a366c398889d0a422cdc6f787450b7e1d8c7018a3b1302399c73c85530a520db428483af1cea398c72885171bfe0fac6f5433794a20e24524432b8b02126c5838b6104790c9e41688310fb9001e6fb8df907e6001c3d7430f91b20e245288121105a24b2103c207149223645288819117a22aa099c133149908d63b78234840f0ad415f802919220004103882d05a329243c685e717f10a2e2f388d902ed08d63568760841f23644294207856a0afc0148c91000229243c685e711b2115c41887dc827f04fc3ed41e9937e0bf45da41d58d12295c4ae88f10d6d06461c488d9149e29444fa89ec82cf29340b3813389760c52070c3790da5029e4178bc6800300040148a55057e0ad4070800100520afc15a80a681c3295c4ae88f10f9e26cc1c586b9094a13d418e8a5081bf1e3439b40a78ffe18ec18f88310801000652a82bb0562037c07080df00520afc15d82b5056200040c88a49014e04ca070ca4b0ede19f4070816b149904ce1c48a508243296428d84f4814f292446c8755149a217425d816b0fb60c5441688ab00ba181c3f0400181be00a415f82bb056a0ac40908151120604cc0ea80df0242054452a867f055219f4099826500520afc15a835d0676293425d816b014e11844788a490712294427a8ab9000107564258a49038a2944526885d09ea05ac0ff883900b104ce52a84a50a36296447c8ad90265055e2888a348243037c090816b1499048606f8029057e0ad40ea82b1056a0aec52a802901be083c0578265055204842d689e113c62944659813303d20d7441688a30676216c19688e11816202c13b85e908c2102c202815683d320b452a88a300520ac452481c51072293442e80590fa504864168a5511f200a415a82b1152e254c02c827704de019c090892d1299048613283cb0852295447c810101fa195c494883310e219a435f84a306622d2c145823d024207fa0eaca590a3613d452883891491055e14184b8826720b449688d91491048655d832681c3292c4d086ad149a3264031866281bf02bc09080df14aa295c478882d1492071446c86551572026c52e892d100a03845278ca30c1e049c4cb861c81bf00a415f80df1012292417088bd14a2282c3ee40df8c1a35ec52a812114ae23c463983090016363c1328029057e04cc5248beb053e2f4465d872702ae382c1c48a511b9a37840e289b911d21cbc39a852103aa2abc56289a114ea0cc406f41d59d5e35ec7408e4b195e17d42618d9b1b622cdc6f787450b7e12f451d8e030fba37dc3f683c5078e0c3a0e2ca490d661d7a0abca57149204cc01482bf056a0aa452c8a5511e209941c488d914a21f7428589f1196611bc4c78a4b070626841988a74827f05943e24133949204fc2518a5914aa295c4788a4d12ba00a415f82bb056a0aa427a84a50266296415f82b5005213d428c8515094a04842518a5514ae23c4526895d04ca0aec15882a90b5a13dc32a8a0b100e1d7c3de861d02ae27c446c88ab118a22dc505880700ba009c37c83cf14ca09840e289d90bc6196a0abcbdb08221adc5df8cb307461dac33d84a114f904ce33481510cfe04cc33e87a103aa138c35b87db0a16111c19f802714d60e6a09fc38914a1037606e8a4e824300a452a82bf05760ad4158812106be326c24a849d09362fc4525813f14a21dbc33e8a4d0cc61b5444f841103d2295c013816511e22924587866912fa16b452e8a59079e13da000c001140a124c5cc8a9d14a230c453b832b064d048625a8a4c81c31a1c33940dd90fe327a031c1f70daa292a02dcdf707e637e2027c05d02da25fa017c3cb09762f544564029805229645248b8d14aa23642c3882d149a018c21c82bb056a0ac41548ab90712026c3af8a5d125a294402d840f116e20246058ad9151614944e9824d048e295c4fd8a0304fe026425d816b1966328c4ec8261009e202c056832f005d013e525876f134219dc60088a0805f15e4621402980521acc3af8a48805302bc090843900521ef42418447131220240708157040e0f2c15d8063005e29343d3823d1232101420584ad0982142c1548a4900b63152014c1210a16055c0278207005e03845268439055203743cf842f04ba00a40138a490ebe016c0538915047a128c2dd835081bb018c090850b02ae013c6e68cad0e4a03745eb83590e3a0bb465c8727015e35ec017852704461cbc5268a4b107a317c7058439057e0aa411a882d105e20ac75782fd14922fac1aa88d700b62cd42fa84c318e615146c18d9d15b61cc439e8b3705a211f419b435187960ce41cd4337922a15d2168ca571d022e8c66042358242055c103802f1496038405782bb05620f2c11a8809114a17e211ac235065e230411e42359552263c405415787122922090ca510712) (ReplayFast.packedGroup 6 0x1fc52644a780321f521a7c377069d06760d981370a261a3425389bc829706740a546bf8d7e294a3a6c9b316f11cde63c8a588a9f007c2a746d3933e1b4a145c28b14a50aee4f082ba841f083c52941ed91f207b21b0c8f1159100b61b0802c844303e411043998dfe0e62216c42d14b10a76205829c814f294c46c80a68ceb03d433a471791b2271445845e18fe220ac2f0470985ee31cc18487370e121c5c55745838e4e160a3a5cb69062d160e2c183168e6f32ec474459b9006166a398c29f0e391c5e14f89b917d91c2665d8cb70be5166e2cd85b6889b330c29d844c854b1cc4384891105da29245f5829f054a1c5c65d872f044617cc4748cad196e05745574733812203aa398c70912220bb467684a90e2e0a9414f8bea8e2f002c65d87268e131c5c62f87090e3a0bb40058bd119761c9c397822311d232b40ae8a488e2f1c2438e82ed001633b4254872717a232ea384c29f17d51be61848cad001632e439346658cca292a2ffc81d14a516ae2d585fe8de7230c170421f8026087a342c68503fd1b6e04a850b0daf08744a345ff8bfe243a363ca51081a24841f183310e7118764cd861c8d331c4453644b194b20f3c3ee415b949a0bd411281a10961052e0a5815b087a1a62360c03f007a19820e6c1cd14b11afe2f388d90cb116366e6871117dd04962c6812488ef39bc738896b08ee0f045258141907a293209ec13d028216c235ec50b0a8210bc28046b796ba2cec4fb86f28ba3174452846a195c63192348ca5706762a9201ac1ff006a2fa20c8c8cf032116e647885b88d0f284c434467392ae1b02332c6650ccd198e4f18b4e8c471544529462187ea0fbc53e457d85ce15f230dc0950af5186650484810ca512c65268a57096202ea163c2eb0ed20b1a303c4a5140a13d22f4ca4b13420c2a266c40f165109d65518314839b10bc09040759b1e183439a406f8ffe2b82036c06f00da133413a406d80ea01b41f441ab835607322afc14f0abd17462068684842b085436345c18e0a18fa2c1c22316d103de526818901ed160640c883114a2142c216c4fb15a210b206bc0f301de035a2a7c019004229da03fca4b00fe2eda297c0f7149902d605a8a4a8a531f3457e442598ee1fb205dca4d14ae17bc21280bb00cd0b7652987cf12c10a7616e853709420a72264ca51077e1322293c4370f951426398873313ee366a27ec3590d2113c60b5813283af20640eb44e398f62d8a13cc27914a9137e38387090c7d137640385b6898f02541258b5f15cd12f64f188b514ae30745294471844a232a221ca630886257c2388a56895b167430c42f985de0be45314495952a2952241ca570d6e2c6c35e446f949e098442d81fe8287295433f81430e9a1d2c3a9866888db1f043d58afc88a32314170444d999e3392211c9a517f910062d08c1087e70b84455882f149d0fb649c8b1112350fae3fa82e0878f20245844027933e009a1e2ca59044a04821e1c00114a50f065668716876732b429d85c4875f22f41bac5d30c410dae5968a2717bd0cde4958566864f10345288783104622aa187cc73149a292c62f8cb0857716b459583e2856b13c453289dd13b50ac6002859d03890aa6205890a84df10e40b684510d6d090e4d987ff1325081e3fa887a83df268423641ed934213720eac57919310716524836b0c720c143b34191916e22aa09fc80906be2c5a093c3310ad504460ea8a5681ef057c0f78c9881c3256c4ae8860805320641938a50804f312425180e080030ad415f8029004e00040908a51129a0f32078c05103e607b2033c16b189e23ac4e88067186902d601d81f30d1d02be0b589d104de12943294001949223644168207149a009c0b580010052295415f82bb056a0ac418788a3097609bc13b8133060a019c578805d000a258a013c1c5016a081c15f83370052378475782b10576000452680af13ae0c9c31d8d8f0c1a1c74176800b17a232ec3938d7b11d21cbc39a80271d02382c52a8a5711e2158c72e8e4b14922fac46b83891b9a1484078876f1342264422380f7066e275c15a82bf0052081c19380b517d6292446c88a5100e201452c8bd11986285c5808ac510fe033c2858c9f09ee293c1308a2c81ef17d42618d9b1b622cdc6f787450b7e12f451d8e031bee37e4156863519260fdc5ec858b0dba23d436240f18e3a0bb40058bd119761c9c10388e90e5e0afc15a80291bc231cc66180011c96292c62f8aaf107a285c2fa813f0162033c6498bd703fa0d5205ac2bf005200041038a4d066e02bc4eb83270c76363c306871d05da002c5e88cbb0e4e35ec474872f0e6a009c7408e0b14aa295c47885631cba330c7258a050b0632b4580853b0bea130c6cd8db10e7a29241c48a5d1b9a201459b8de11bde1d142df8763016a2ae432a88f10ede268430e8126816b2abc05886d11926382c6c786d70f0a366c6d88b371bde380c51d89811cce39e42a9852906da14241d78e751cc6394428b8dff1bd637541ba8d83136a35ea013c2bb057e00a415882b50002293419b832714ae2954154802701ee03bc52485e3016a21fc3f340b594922364452897d0bc60a3c2aa863b08ca292c25a835f0a16170405a8a490bc6195446c80f701de26843b78493098e049c0888957076502d627e80a702ee0cfc2ce8c570c71009e01380f901e6)) (q (ReplayFast.packedGroup 6 0x8940d082f5059a0d7c25a84bf010a18c404382f5034212fc1e18541044a0b341a38a550f5a1ab443689a1037e1bbc46389d911b22922043ca4b08ca06640dd8575079e316c1e58087013a1a52005ca570016294c4d9811914a9041e5ac87be8017294c0c780b514a60bd43068d8f1af6295c02e8a511b9a0b7c1868eaf14aa392c0b78a5714a60c3452a88f10ac6392c41e82df1d5e373405a834705ea37843068d8f1d02382c6bd8e5d149e2cb46398c5f05ee002c48887550e4e292446c89d901e6041c2cb81e913121c246618189088e1cbc4608735084a0a1c290873f0b7e1d8c44d8e791cce260451d8e031bde2ea457c85c719962d645d68bea831f0e24524416f907a37845298e811c161bbc2e489bf105e1f645da823503122fb40b78c5f05ee1cc463987550f8a1c745d687270e5e2d6439a87bf0a422be439f8ba90b7e37bc0c743478dda1ac45da430d94ae02d452587ad0d5a1bb43778a4f1832268452a42df8de2307452a41eb9996209205ac75b0169072e6e68ba883932d743b341b584f216b463540b5816a043c529414591861fd438b410f8fea1bca05ac0b514a6323452a40b5816a1e3452440b5821e294c17d805d14aa02d40da8a5702d630e408c8145088e09d20dac0b514aa043c52989b30231063e0c78563111605bc72e88ac823318ec61c882b16ed02d608c82fb00ba02d452b82bd09e105be315888b11e237dc6fc82ad19261fb41fb857912ba32245f281ea816b18346c78c7300162fac3988c7b0fd21d5c3938d7b0f8a1cbc39a81b5149620f462f8bad16b21efc57c8bbb00ba0bec4458e5d14aa158c7258119021e3a046f08a531c1605bc60e81891b9a3abc3158ba91bde1d142df87630eba0aac44d8e791cce260451d8e030fda28445c480b4836b29544788119021e1ab44d08b2d021223c43f38a5305f6017440282bd0f56089c64f8a4882ab278c43341459496268434085eb15aa23ec1e6411982321e345244119828a0bec5298189000204620a2c145036a10e452a810f14a61dac52586ad13421a0459685eb03de299c515830b100a07240d9834902aa0d1c2d285a70c5e18a464f830d1382293c28988fd127e250c49a854b14f209e40be87ba828b2954529876b14a2174c4f98819117a14cc16f83d10cfe1c2c0a281ca836b295452982fb00ba0ebc1df83bd07f61d740c4876b044a00042b680350f4201dc0da81ea87f7043c52982fb0ed6017452586ad044a245c00088ff008213c45f48a570f4201dc478807103dd0ebe52a82250a1613fc25e8500868b2ecc45f43219bee0fec6fc422f9b061e120b7c8bd05be1dac1c481cb068a05bc1d7410f8a8208ba085c10f0216167a117c1a10eba214c2178a57087a10ec23e843905f6017425a8085052e0d7c25f8bf114a22954529876b11fa000422c803504be0c841178a4f059a0b840dd840f0ade021c34a809c88b3292c533891714562684020867b04162fa41e5825f04c6293c22c823e90a7017425a835f17e2294452a8a5305f61dac2328c9b122e01040008a3710a61e34524485382b618c41128c1d0fb51ebe5ac88528f3b2d645c743cd94961a9c5f0434b94ae048c3ce4329996a1eba086c10d0695072e40c832907120f340e58346911705ac25d8274868b04141a247858ec21e12136c88b04d922b63b188ac8b2b18342ca48f59366279216fc10d02160b7a1a2c10b06890d2e085861e868b0d2c1a248e791ee2752471c3c319d923866558a52919f159c5fd48cb998614ec5b948c99046394245fc60d175122d629d886a915b261444d48539996209629d8af28b1b32b441245178b1a145a423c095108d1d7e358898a83e720240d688a480e707cc028807286eb360c3af42df8ed60dd20a3c53705bd003e0078229028d1a6652988e310a5175e6c285d68b1b1a642c648a994ae118c5678466913b292446c878d150d09160528244912b26c450746638b5a198a3d3ca4b031a126c3d348919cde25a4738487b8342293243ac28118751e165d4878513ee365a439c2f5019a1062438c02d03fd0dfe457837e835306a44394031949a06844508031153521b63408a5486b30d645908c7309f921a62bc8bc3047909d613a8a4c90b32a0c54284629097129428d86b89073145428c88ae906308fc3d4892e904b2e3c579853a9047145c6498dfe903b317461747f194922fac3f8480388ba291a3f8c8d70d911fa65b18887053d1b465ab88870da11f9e22384b513211f86218833b10e91f562fc8bc08fa70f0c16647cb8fd2292a3e2c75511d10f1652c854107891ad635a8895112208fa35ec51b04261af216eca53105e0b723e0c5e314911efe661853b0f5f332c2e3429f853e2c846398bac82831b2c5ac814118b9160e39285828e971c743aa872711d21d2a3d5c8f718990ad647982b4856f1cc415b47859b662cda3b3cdb316711cf66d9873c8a131e1428447618f0a3672261c4c30a111d7e2618d9c8beb338c2fa4309861232e23abc3091975002e184800a85db0bb465c475585da32ea38ec2ed00151b3645f86cc8da322fc36846cb917e32da1acc3590d9511b61ac871c853f0a7c365445988da089a04bc0ef012d0b461688a5283d31b940f4406780ce29321bbc18908b107f61bb81fc8ca3194452a468d986a293230cc61914b116062c08a5880ff) (ReplayFast.packedGroup 6 0x12ec52a8ab705ea23ac28d816b1742097c08b87f5100e1684151840d028e18346e68d7b19da3174488818f0f8a2da43ff8d8f15f22ea43a580750a422fac0d189a10d02392c7058e811cbe37846398bad03b221146ea86731cde2d9c052805107f331840f142a389a61b1a08bc1a31496268434088c70801020e3858a4914a6236452b85e705ea04dc04182b90aee0fe4130805d07e6182431c408380160bd420c8a510d6a35ec152840d0c1a002c0168a5702d604dc17a870b0a82294c52a81551492179c6e68c5d1222292c4d086811c96382c7408ab711b212ec72f8de119da068c0cd82a311fe0f3c12f808b031e051c0418beb0eaa214438c87ff100a201c5278d8f0b421ba44ea822118e61cd43908bad0a42045c5ac86350be61cfc5b485bf15f22ea44108a3b10021dc4278830308ca154c73c8b4700721c7238cca4b134221bc47d87188e3b29c407546b59492294c46c87f50d691c66525843313421a0446384008e2f1e2c3c98a648e17086400582f5026e08b42bb88da8e13392c41446f18ffe314a2d9cb67027616ca375c9b7103d08b60cd822d137511164d287f508891b8e525868111e204544c8861d0eea1df454945ef94ae05ac28d85ef138e2c7a366c8ff13751b2e527880e8cc7397464586630cd10d6e1fa835a8d6b19d445287f713890fd61f783f514c511e672f8a571cf239ec7378e71107e398c23c88c88017002c52a467b908a19ea358c579179a08f231fc5070c7d1a9e31883028d331f3c34c4695824613fa348c88709c51a16528809104f60f8233fc465060519ee6ea86738b9a37ac2df86050ce50ade14f8887056d19ce3b18a3b14f519b627888210606203423246279ca2189a31fc3031cf218c62a984d08c5f1c7c73b4387870e1d92315c3871cd118a64c087648c4f260473446059be238122e6cdef0e85160639287288a671c7439345298e4a1c9a283cead0ef11406756871889a33ab426844f19d5e1de2253ceaf0e31119675784d0887b026431f404d809a295a21ac9e9149908a625d8228878f306c1e341b58b6206d2211c43d149903ce2948226818b200c52c409781e6025a035ca2900d603120aac6eb02a90fe62788a4c87a7211c52843d1911629321d7c82d0b010da600684a683530da40d4421d8fc2295a0a5c21d02950e661bb86cc805b0034016438581ea0e621bbc3590d950d1e2118a4a862713fc5a64135874604d215bc2b716c50b363cf89370dc616b45ff4135826a29420cec5210e81051e52b816b0a3612ec5288c410116216209bca57086a1a4209ac3f90a0e14ca083c3a10709002e005810f14a503764e287c9044d021e52488d91105002e00586b314a61ac452488d913b21bbc64f400b94a629241c4800a80cb295c3cf869103fd002e5248627020e2014403887f00160b6c01e834705ea2024529855b14a210343b980650976216c0c4822880cb295c47880dd0312000411288fd01ee0f1c0b6823d00ca1cca005ca490c4e041c402880710fe1ffc1a38a5314961da434089a10f5a1f2c08a87910f12002c4f9881908ca17341e9828f0b422d9447e88b30366067409b8935127e29940438830801729240838805100e2024529800114fe00fc51b83470ab6084c17a88d914a210343b981350016037430282610c720c1418985b4826b292452589a10d021da452988d910fe156c28d84bb10b608a447f82bd04be0f441d78500820f31cc1a3862714a6156c7408d7b054a382c58b81070c4e2c5c529855b02d6146c3b582e1044a184c3048917149223640e282f50799041e52b8e5d0ac605bc4788c1913663abc60884a31892363c5258c5f05ee1c24306883d0e6a29245f588d9175a27d415082e1020e29446e6878315f214845d480271c9630dc1978dd5108a0a1c10c88e305b6062417a82cd01ee051c29e8c9506ee0fe4048813501d50d1e52983471491189e529855b0342150452982f500021f0a114c4f100ce015c11445f7881a216c3b9822900cd179646c86b1130e1acc4e288a4836b06d433441d9850e16d46428c8110a2076404ec09d15f516d6528840d079e1a12280c6a7044e23bc33686050b6a18e21a3c8d90f1a26e44df83471999013628d816b0452274405d80670f3e013442c443d89760624508436780ae222a06ec80501b907ae2ce8366801f10f400741e988da31ec28086c903d207aa2d3ca5513e62b743d485f687771ecc1dd45a5844e1a9c4d344ff90822b3427f459f91e217aa0a4c4370291165e62e85c4878f284422387bd1312189c1e342f1879601cc11e429185220bc2142ccd9050a335a2bac02300420ed22b6c01900360ed22adca590de23232299c6210f6d14065e7835889ff2b1c42843f994a229f4283857901220fe41f344d7894a156a25ec85b10e111963b6899d117511664d689970ce5103e31a890c87f707a466542dd9426179416e43d1887223e427a43cd80ba111c13a43af85ea002c05a805d176a068c27842cd85ea0b6c1e1822505990d2635b8dd4861b31ec3f4400b94a6043c00542df844a0662143ccc30f5d07a6365888716b106fe39887c5020e20f462e86cb0f7d06ee52a88f109ad063e14f8bea8017002c52b8a590de2302c529400b8016063c529419985ea0004166416f8de23072043c7510d69002e52880b50016017452983c30a82))))) (q (q (q (ReplayFast.packedGroup 6 0xd9e156890c80cb293452b836700c918ae02e81328b1b31cc5268a4911ae1362163c58d107a107a151ca59058e194a116ca5911f2194a0c2ca3b072e392c728862b05460a6c2b185071cbe08b20afc15f03090b1e58c8642828f37ac2a9855d0b7e28ec4008771058e051a149c575052500be0178a488bef2434615856c81bf1b9439d868901bd0a662e782988b6b157451d45038a06145421642fd85fa26e2090c79f0241166635987f9131515b63888c028abb2e6c30245539bc217320c2c14f03090f8e12483e7178a0f8a280c8e3031513a6169818905bd137e1e186aa89b7292446c87de88f311e452943b98cee16c2144c3b90aea0a221c2c677070903864ab89590e2e038226ccbd717d60d5436842938ada0a4c27443858d520e12269c705106a194a017c6470b31006e34c8a528033006400d802e897b05ac17a851b17410de61678378813b027411e435d86760d741cd435186a208f223cc82d14122dba22dc8ed1461107e6568c5d0732107a221c83509b1107e579853a883323643fa841910562ba220cc8d90fea2ba4417888c87d3236448d4073807601ca1dbcb61041a107a1c3c2ed0a650de616b88ae85cb2f5c5248beb05c90d96382881086ab2f5c3f8434d8b8e14ea0ecce7903b10b9646b834c85b7394c31542cd88b635ea163ce790ac611e2151c3870c7d0a6e31487710ac6397a14cc64505310a2610683b70ada28cc53b427b905a18ea005c00b14a508e601e86e08017002c52c8a5511f2278c32b86f70dea293c602422d9cc60c0c73d863083b318a455041c3929239447318e7b0a020c0c26885df1cea18bc5bd8b66836b10cc2dd41af91f230420c7ca59105a24141bc41478a0e1a9a09ac4d10605045e6428c871442214410083f4817b127c347409185f62f02041c79311be2252040c25f17d101fe348835880db3a042a9400b9492294c1c4800a804f1ffc637400b9492294c0058a5111b2020c040818905b6295401389f115960ef43ca82f5044a11c42ae853d0a6e139426d85770f4227d431688ab04c20594404878313b200f42f18523035e01fc4d084a3132e26741728b5b041602f40fb88af17420a6c509869700d901fe528803d0ee60bd452a88f1031232640fa81f10af206dc13d868504160cc41d188af04f20a24221406d8e2e115a013ca530106002c52a8a491bc202047258135004e201440384d30ffe202401e82f50aba033c705822512a23a0416d84710ac62fac0c4883d19da01b409a800b1492294c6f0808301022954725802705ea157406680cf137e293c13085b480db01fc528803d081a1dcc29b853d044a0bd40c480f700da2944206803d0386045a036cc9902ca15dc19685d5047a01b4048806907d101fe62f8731053e1f145b48dcd1af60a943068d8f0e6a14845288c73175a0a1c1168e5d097617da013ca51081a35ec17a855d019a033c16d822512a223c42b18beb0e62062441e88d919da229452e882f1056203c62f82f700fe31cc5d6875516b217cc5b481470946009c19683650aed051e6e682a5098614843068e0b1d0208940c48a511832264c0378c891b1e1fb457c873f175216fc4108a3b0c5213c418184650aa639e44008e5d059a12f209aca4914a6236448d4117826a082a040c08114a9022e271886a8103106411282f514a2045c016808109ca136c1de83bf079e23fc0b287a1047209da040ca4914a6020c0058a51149608944a8802d134223640408dcd1492294c041800b14a2292c1128951054635ec15286f11b1e183439a8521081a23c44d08e0b1c961a042b184191d0231746f08ced105e20b441584330d96241c40782611012063c5b48af9175217342df808b14a210347258a4b134223c435a85631d02257464586730ec637dc336408b9bf2208451d862909e20c0c23285531cf2200472e8c8b097a022c0da4081828e0c142f18081120e07644bd88a483b323c45258c11149e09842da41479492020c0058a4b044a25444788147100a20240ec8433058e0cc426f8738858f294420683d2845b35ec117867a831f24443e2818e83b3292c4d088f10d8e26420a3ca5311b2229208bc083001608944a882f5137608b40cf81a300fa292c37889a1028e202447884191c1616d46bd82a514a21034041800b044a254417a89bb034631cc116819f079e392c52586810ac63a0462e89111b9a37845298ced002a0334045818f022e0b1c0da8beb0f8a397408a86c112ba2eb45b486350ee607641aa46c794a201f42068a4b134223c452988d90a461b1c35ac2790662175435a46c7926224ca35aca4b13421a044788a510cd206d42d68091129e0fdc5b586739496268444b888f0dc61542151c8d900fa1aa415144d39566307220cca55001629240418a4b08360524529822512a223c44df86ca854718b422286af13890526529882b1431051e0d081a31831045e52a86810342066c47f8b25079e022c49b81b48107020c0c4870b156e292452988d914ae12ec08b82af019e03340b5851b18820194078826102920fcc11e8ba10bce0f4402e86090c71045e00580830aba0bd2052c05112e1020e5248a5307121c2c55b8a5701060bd409b88eb014a0ae40678cbd0aee08e43d040a580161c2c55b82f5014a0b5416540a58e16002c2a08a4b033e29440cd83cf010604dc47f808b14ae) (q (ReplayFast.packedGroup 6 0x39bc7388965112220fc4b58717194d08862938034843f16fc3b1834e81f32944524838914a5001e0038541028d01a61ba822f0392373442188bd1652363a003c00714a9019623682b70eaa14cc1bb872f16d2130c5f985211bee37e4156822f11320c4a003cbd708da292446b8beb056e1d540328c5d06ee292c0a38a53007635ec1c48dcd000e363c52b8c731c162adc33d885b0c1a142c0348ced16d22be45d480f9147615745a98843169a31fc4208c931bc2208207cca49028e294c1c48dcd0c1a00ec6bd80071b1e2f5c23688d717d60adc3aa806518ba0ddc52b867b10b62adc285806919da2da457c8ba90a661cbc39a8a4b134223646398e0b0a6e14f472f8de10a4213e4302815d137e070c3bd89d90b4203e4373822108e618d4725829082bb31746bd8d8f18e6293420f884316a615b46f58617121a24246fb82ad022d01a652585e70f1a0aac15e82b302ba06d43b787d502ce23ec50d825d012e170c0ff40659492051c52b8a4d0976294c2f388d90312024428980071b1e183401d8d7b17ae11b446b8beb056e1d542998c7306aa20f4270872f0e6a0e246e68e0b0a6e14f455b867b1cbe142c29382d31bc2019452685270a1606242f384bb0a6e14f442d878d057e0acc3ea80351182104404683bf043e07d40f883e500d20fd4358406599da2da457c8ba90b9a208451d83970c0a24346f58b5310862d3462f82f518fa108c42e806503ea06e41e7808d04a20f9455f83ef0acd144e5268a4919261fb407e88c100e60bec326863c86d735ec6c7860d1492235c0e3884316a637ac48687ed14210a4652488d717d6397c5eb88010c0a1dc448684f11bd60c0c5a984650ce639bc7388477107e25ac5a6859d16aa210c2898908836b1e341b54007828e292459488bd1b9a2f5c23688d717d60adc3aa8a531872280441581b518be0ddc33f8ced16d2230c6bd8a4d149620f46398b4d045e14cc39784c314ae179c46e818901221bac46288b70cfa00bc33d84bb1c1614dc29e8e5f05a637842908e4b0b7e1d8c278830308ca19cc4008a3b1042016c1908425000e0a44460467f949223741ab881516ed19f65248e6f1ce22594448883f12d61c5c43045538b7e28ec2a945998e221c3c2b6855d176218120a2c5990fea1d7c0a24073855a10941e580728cf72944524838914a516ae5268c730b5518165ba877109e20c0c232870900d90c6e41084f114760c6c18145ab907a24222a9c8010c5212de25386730cfd0d9e02e8638869f13c451d836d06372004339846485d337ac3028a3b10020a6c278836d08ca19cc03684b706ce20a20fcc34f0b56361418d41df83be07e42a9415788160ba40ab407f88da01fc526430d949a1cc4186406d9cf601b22efce7b0bbd129e73c84a68ce739e4036466d9ca21dfa32ecd850ec11896740862489e33a0427845079d02141a32bce810e2917365dd85cc8c7f1cf42e645218a421732318cbbb0e7d17ce5dd874086ef0ddc2f944e196b217ca26cc6b71bad134e5ae8dd682ef05dc526404d809a2932070c0e1149108461088a50845308a45264121824229620dfc2b7037d06162a0818481bf284c06f436989b22932185c4d314b10b763688a4c836324c40d841ed85ba294a007c017001d06ce010836882830adc63986c9028206cc52641b58b3616840da41b3971e221c1cc40819496268441688f9028e295c1e186fd0b0e1dbc3568c4703da08d42138191100a1e1c3c78a6503660c2c36286830cee010427080810d95109e4ee89fb13b510062858b4e87d723144ce865c8327064c43b420982d612ec07840bd88722ffa01dc8c307d5001e525805b06421fb40038209007602f2126c28d187a053c12643d594aa292c4d08147187218ec3ff882b086615044c68401102a269a151ca51103223e44f08269117106162178630828f2f5c23683d5195a0e1c1768a55030a294c52c8e5f1c1629144168cc3089a14ec5248beb11ae26d41c488d9056e35ec6e6898f196a1cbc66587bf098614842c68b9d045e195c31d88451baa051c52b8a4d14b220b425d88a3054605ac1c48a5114ba20244da887b043a0bd4627842700ae164c467863f08fa2d820a3ce811bc2392c0a3465794b220b449645bd94b227744fd864e8b4b293425d83a700a2313c1ae88fe8ab71fec2d2446394961dbc35689a1068e319c33e86d506150d1e525858b18d905de10682f502d6001457d88cf060a05da102c20b040a0d1a1f1c46301920f82108c08d04220f8a2a9c3df116e22c21eaca5514a6156c0c2435b8b9e0f52163c32f06b5079e25d84ca838f32b45268bd708da31cc03f8cb517d60d541634091949a12ec0f380910b7906165298185071229220e1ca4b0ef6071a0c2ce4b1c1637343368d8f0c1a33b45eb846d149a31cc03f87550a66294c52c8a49136a35ec25487350a422fac1aa88d7028217cc5b48af91752154c2df8a5d14ae12ec52a882d1cbe23e455c88050c32195c6618cad058e14ec2c688450b1e375430b855d0ada1c4451d818510023a043b88031174e070a336ca5304f6296232bca59156616a43cb41b5934206d2321c5e3149d18fe52b816b14b20a8c45189c7119d0ade15b8a4c8c630d7c43c4513933235ea166c345045e0b346c741c78d5e28aa0d8c1c70362144a317c689142625744d988f110bd) (ReplayFast.packedGroup 6 0x20f4071800714aa23c42b18e4b14a6063c705860d044a0bd4661815b14922fac1b788d707120a1c6e68375033a363c03784cd094631cc2e585d7017a397425d84bd11d608241e8868d07222d820cecd7b19da2f5c2368c5f06b21f145b48a53000e29241c48dcd149a292c41e836f050e08bc1ba88d717d61d2c26180e314aa158c7258e0b0c1a330c4218b53055615742df8a3b0c5213c418184650ce6189c2b6870d18e6172a071c00714aa294c4168c1d0dea1bdc52788a511b2292202cca53000e063c1128a5511e20afc4d08681149a016422f8b25033e056c0cd83cf033a33b45eb8c731af62af43a68d8f05ea1f8c62e84fd05b618340718a48833b198c52a40e3871237347058bd708da001c52a8c7300fe1d2c3e28b690986158c7258af901c62ea44218e4b050e320463f87ed033a37842df882114760a0a02ccced17ae11b415f800714aa31cc03f87c516d235ec5268cc31492235c5f581e906ea294c0ad818f05b6016472e874b0986268447885631c9618340378d8f1086038a18dc3a908b1038e0e48e0b0712038a02cc22505ea146c0b5885d00b20482189c61701ed0b6e529800714aa307437a86f7149e297452442bf949a294c003818f14960bd416440e39b9a038a149c5bf1476051a141ca551c96158c314880104a313c4339823b88ca0c0a06eca551c96158c06e41f585b629547258563053607d2115c78307e5087e0e485cd017a16fc6e687630bfa0c6a026c55d147617346f585bf0bee013209aca551c96158c3148627026907d6339866d07dd07c62eb834882b72924528838914a5051e4008629026b141c3398134826f37e4486404d8c52189c25b400794ae051c026842f000e056a099c22505ea274207bca3b0ada200406ec8291cea0372071cb530556157410f40dd8ee201b41a740bd83922d4c155855d0aa502ee6e68b5280cf293417a822514ae12ec09b8c3f11fe019a026ca53009a2952032c9ef07d5013652488d904a2019415e8a49028e0e2429b853d000e293417a822514ae05ac25d8133193202ec033805d09ca0014026846280cb29240a3825107122944003822514ae29340b5851b05ea09dc25e84bb00ca13941df8ca50b4a17ba032c14714920e2452882250456295c28580bd14ae08ac0038147044a2924128838914a2392c6f08a4d05ea21743068ced17ae11b446b8beb056e1d54474853318e60d5403281bf06e600ec6bd84c31b9a382c29b853d02d6146c13b84bd19860fec72f853b0a1608cc11d8af317fe0f9411783750f3e045c2e6825f0f3616fc0d18189149631744d085cb0b76185c06e83490b31013652b8a4d05ea217409b84bb14a208940b5851b04ee12f40c480f718fa08a402683cb03e207d419c832f080a038c53142518456295c52682f510ba051c5248389014a2942115ca53028e08ac0328007149229545268a57097623e42d4882d11b213b4273816b0a360bd425e88a501362ae40c88277017617bc4028a4f118a2acc0d1818900a219e42138c1f0bd2292c0f18a030ab108ae5298a5500ca29241158a57000e293417a885d028e08940b5851b04ee20b452488d9131e04dc25d88f913c616a455c8a5d07122764402846f0cf21bd41df8059009a1e040c4835b075908ae1c48a50828b267c0a2406594a6001c29d8bd717d6292446b8a4d198631cc1aa83fb195a0da45ce822b028e0e246e6846d056e1d5447485c7007635ec117837514a2084c52b816b0a360bd413b82830a6e0bcc29e82931c1612f4032853306e6142472f84bb026e21746f085cd04a20f5465284cd03120132128cd7b18e629346c7884316a615746f58a3b072e1814486856d1bee016c30b811712da165a115ca5300ca29240a38a4d14ae0bd442e80a507122942052c2130a3608ac1df812080cb294c032814709ce292441688d9000e084c52a8a57149a0bd4452809b071227443c18305026e30fc5528229067e062447f86591496097c26489cb13420cc43524081949a062452684bb042628441698b9480cb0204524882d11b2263c0a3850b14ae001c52682f510ba04dc25d851b042615a40b58277097a2954524827b15720e2403284ef0f3e013412f808d034606244ec8c2910b2292c33b805113420fe2040ca4907122942032ca4d05ea295c0b588570bde0efc2d2400794a62934003882d1412051c0328a57085e0c4a032ca55000e294c5268147105a292446c8855067e01942778aa480cb001c529882d149223640a382bf0802026c13d838914ba202410c8a0911da287c526815510aa0cfc23c8de1116e23142f3825118e6295c42d860d171a35ec6e68d8f0f06382c46b8beb1cbe2f5c0328a4d09762e140c480910796202c052839a80cb292c62e808119da071c0328291108628ec5a983971bd61d8c20f8b750ce6195c1b686251cea392c414441f921a15b46fb82ad0c2e0c046344401800e29240a384e714a6293441688d910aa0cfc55243fb856e0fea1f7c6571cea1894181434f8c4a195c181410d821a18e2189ca490d7e2d0a15fca5114920e2452940f99cea177a003c147043203e4003814714ae100452b8147000e03e452683bf05ea217409042ab9bc218fa06ec1c30bae2d546bd8d8f0cea0372148c46d056e1d541bb8b69045e20842ae8df71bf20ab45a9889909fe24242eb42519492))) (q (q (ReplayFast.packedGroup 6 0x397414141558c1a07241c48dcd16a615741558e0b14760e5c0038a5511e205142b186170ada03c67258116813b001c0178a5511e229240268a53028a35ec29d8bd708da32b4176844d19862fac46b82b70d46171c06b82dd173a0dd41c38373098618345268a4b18be20f4705838900d237340ba855d147602741cb8de10b9902765298a49071237347058c5f149602040178cad17ae330c5f588d7009a035c16e800714aa23c40a280dd149a14ec2b1817b1cba055428d816b05e612ec42d8a4b0a16084c28088e305ea02c414e8189044214f407883bf011a084404e83e5080a0ce41a982c70c42056a0aac1551c96045a0bdc0810506001a0bac1f118e617120adc49f0755055615b86a3173a35ec2c781f1170615b2099cde1026502060038a4914a6013432a8a5511e2161c41680811342309c356884f100a187424982350f12064415a4081800e00bc52a88f11492013452981451af614ec5eb846d195a0bb42268cc317d6235c15b86a30b8e035c16e8b9d06ea183446c81551b9a2ea406e882d131e0e1c1b984c3149a158c5258c5f107a382c452827b1012363c4218c7316a60aac1d9855d0c2e28ec1cb8e4b01ee397404083a1198905564168a55000e239445e870306c9050e42e80a4817720842ae85fd017504ce269855d1bd60e3a026c02f0a762f5c2368cad05da11346618beb1492235c15b86a30b8e0e1c1b98ced15e61424529860d000e2954478856301ae0b742c7865d1c160e2401d8dcd1af62ea40f885d70aba0aac51d8397009a30cc30b856d02aa00bc29d8bd708da32b4176844d19862fac52488d7056e1a8c2e38ced15e6035c16e858f0cba183452983891b9a2ea401d8d7b03e215741c383730a12175c1558e0b14760e5c0038a5511e2013461986170ada363c639882d140a04cc52682f501ba00bc0c48c2f028504ce62e813303e905567258116809b2924676802f0a7632b45eb8cc317d6235c06b82dd0b1e294c01d83891b9a35ec15b86a315e607c4705846d05da11342e3865d0c1a2ea42ae8a3b070e0dcc28485d705560e5c52682f5149602c40c481431bc2317c0038a550ac62e0c725804c828700bc06e850b042621d41e583891b9a00ec7058a4d000e29542b1827b14ba026c30b88090f06202c725832f01ee08f41048e5c8267378452488d911ae2fac0038bd701be07946e68b3f0d3d037e0f2870f19022b342128712818b29644788a05061626cc47a89931842224c22e80c5123e252a048ca3b012103765288a490712294a06bcc7306a900be0178a5480cb03ec4ff402f805e294c03289bf000e07045278a491076037c17e859d10561cb2032ca4d005e1dac032800711e2294c524865511b2050c5298a4907123734705860d01ae363c5eb8c7300fe11b43e287550a6629341aa8beb11ae06fc1b98735005e001c47881451af62be446c8cc31c96158c0b7818f107a037410d86ed0dde293c1f989d9165a1acc62f82f5162e07f442180bd1cba05ac28d83cd198e071206eca53149223640178c9f0eb200bc52682f5031214bc5248a53193e20f4306800711e205146bd80d71b1e31cc1aa8beb17ae235c0df8af9071237345d48e0b00fe11b43e287550a660dcc39a88d901ba392c0b7818f044a2b5c1e380b50fda17cc2df81330ce2239c0b6812d1cba0a0c51d8de1104104ce5298a4907123734705860d01ae363c5eb8c7300fe11b43e287550a6629341aa8beb11ae06fc1b98735005e001c47881451af62be446c8cc31c96158c0b7818f149e0fcc4ec8b2d1646317c30181fd0c72210c18280bd026639720a1ca4b03861ab430e81ef165a26843408805022a21fc64f823513b20e2c05a87890ce2239c4f58c67126a2994432866b116e05ec136412d9492216c28d82b10451035e00388f1005e294c3ff80d711ea133a06ec02f14a6294445e80dd149103860e48d7b0c2e136402640dd94a203845858a5114aa27cc00388f10caa174c3b5863302260cf432480dd0b3a192c2d387a902861cac3a940e1800e2954478865514a2174c3b5863302260cf432485710c96169c442875281bb29444f983ba81230e5c30240599bd6200448680dc805f016452989bf000e00bc20d8a4f0ef6292452a89a10d0229340a484330e8e16e40e185b70b12111c60b805d0d9e07dc2a6402f94a6016452a8155000e158c7258a4911ae2fac5eb846d056e1d5462f83770a6633b45b483731496179c46c89bf02b637845268c73031220f45a685090c1a06746e68e0b07d235ec11783750a4216fc0138d8f10862d4c10f855d1bd6397451d84bb0122045c289890c804f001c524814911e2179c46c8a1313661ffc3e78027005e18bc5948451116e038442f812d18ce05d440b419d94aa23644df8007142620640eb89f310362dbc5218679109225dc24a41178c52189c128405994a60fb402c40e3800e30e42cd85471865016602c800714aa23c40ce89a100de363c6bd8ced17ae11b4639807f0f8a2da457c860d0e961cd407185631c96294c0c78e0b0a6e14f41128a4d05ea330c0ad8a4917d6235c1c481e91b9a08bc4218b53055602f42ae85bf1cba28ec25d816b097a18a46f084f11bd60134181870d08ca19cc313890d1bee016c190811712da31742e5419d99da2f5c2368c5f06b21d2c6bd87c516d2130c5268a4b0312) (ReplayFast.packedGroup 6 0x29540038069149a01340398a5314920e2408c8de117ae11b465682ed17d6235c15b822311e206d46768b69038e37346c783450c1a236448d8d7b10862d4c2ae8387062e14245d982ab1c1628ec1cb84bb0ac606241b580f081af05747258116818b2f5c236802f195a0bb45f58a4911ae0adc1118a55000e23c40268069036a33b45b481c714a601c472e80730712373452881191b1e0d145d98a4d0c1a142c7058387062e142410c8c731426158c5a789f11bc204cc5cb85cd18ba230c6bd884305222d4c51d8deb01ba0e5c725811680e729540038069149a294c52488d9009a020c2f38a1300e239744788385105a2ae404d8191114a0a8c42d84bb13b22314134825f0886277447f84ab0c020bec3c58717123a14144d6805d052e10444aa855906362efa034cbd71492235c5f5802f195a317c1cc8a4b009a294c003846d05da0adc1118a550ac60e1c306812d1b9a382c0628137113a20ec08780d70c9a29341878b711af6363c03985f50e5e01a42618af9108617cc5a9855d14760e5c7258117121a37846f54137818a382c524860d17ae317c5258a53000e11b40178cad05da2fac46b82b7044629542b1838719da2da418b830f0a12392c6f080271b1e2ecc1f48d7b108616ac07041338a4e12ec14e82d30432142c5a782c913e20f3c17f86bf00ae09345e440c59c1600bc0968dcd14a6292446c8007009a18345eb8c5f1496179c0388e5d08da32b41768beb11ae0adc111838704f62e340628d8f1af633b43978b69061e1cd41668af910860aac5a98a4d0b56157425d81890c2e28ec289856d072e07d43898de10e1d04b65298389149101c6524804d000e294c0388a591572302c0a4848081c70e1447881490d95037620f813680e30374524804d000e295447881b501ba294c5eb846d005e32b41768beb1492235c15b8223000e29542b1838719da2da418b8e0b11b2071c28480f71236038c6bd8d8f06ea210c6f080708233292452a89a1009a001c2cd874d0d52271400d40f797ae11b40178cad05da2fac52488d7056e088c6768b69070e0c5c52a8007038e14241c48a510a1629346e688d9009a020c70582191342179c478838518a220b45c68ab9013629741668d8f045606446bd89d9118a23b4134860d1766210c1c68427087a2d4c15584ab1446157417d878b0e2e28ec3eb861d072e03dc16982c904921aec56984eb1846046433540f7800e31443068dcd1b1e292446b802f14aa071c6bd884316a631cc5f5856317ae317448486171c9603da08cc331014503765298bd71492235c5f5802f195a317c1cc8a4b08da0bb415b8223009a001c52a8563070e382c06e810f1af61cbc06280d71b1e183439a830f16e2210c2fa8af91bc201c206eca531492382c0178bd708da32b41768beb11ae0adc111800714aa158c1c38ced16d20c5c187850907d235ec1ba80dd14a629241c48dcd005e2fac5eb88d718be33b4187846d195a0bb415b822316d20fa46bd822f06ea0e1c18b8509000e382c5258a550ac609ec6c7860d1086392c1558b530b7e15742d5831281bb009c6c788431bc201c206bca55000e26cc08c40c594921e3446c85e714ba026c40284870956112c20e4027809a295461c80268103392c10f40718c1a392c10f404d94a601c40178cad19862f5c5f58a4911ae0adc351853b009a296406b82dd173a11b4176844d0b8e001c52a88f1171a16446bd8dcd045e0204619809d1b1e33b430688430b1e185c0994081805e32b46618bd717d6292446b82b70d4614ec0268a5901ae0b745ce8b8d1af611b4176844d0b8e295400385911b9a08bc0388081149a292c41e8c5f005e32b46618bd717d6292446b82b70d4614ec0268a5901ae0b745ce8b8d1af611b4176844d0b8e295400385911b9a08bc03888f10aaa15845278c73018a0ecc6c78b550c2e1834099408199da163c70581f10b6901c6017853b17ae11b465682ed089a330c5f58a4911ae0adc35185c7070e0dcc0268a5901ae0b745ce8509000e295447880711866363c3068bb301ba294c5c685911af63734421822f16a6020206ec007005e2954478804d14b201c4619860d1b1e29246568cc317ae2fac46b82b70d4614ec06b82dd173a294c5c685911af637344218b53013a33b42c78e0b0c2e1c442fb8134813b26844788c270aaa158440286ca80e300bc29d8bd708da32b4176844d19862fac52488d7056e1a8c2e3838706e6013452c80d705ba2e742848a4d14aa001c5258c5f107a01c45298b8d0b2235ec6e68c7306ea08bc1d985d703e20206155855d072d01c6524804d14b2001c0388a5318162364416892c80e300bc6568cc317ae2fac52488d7056e1a8c29d804d14b2035c16e8b9d000e2954676858f1c16294c4da859104f635ec6e686170bae0d242b68134809b293417a8a4914a601340178cad17ae330c5f588d701ae0b7429d846d05da113415b86a30b8e0e1c1b9800714aa23c40a28d7b09862e741ba8081013a28946c7884302aa317406e860d03920e246e68b530aba0aac7058a3b072e31cc0f788d90426158c7258283022e39742b6816b0286185c15e85c500e22104096415581ba18340e483891b9a2d4c2ae82ab1c1628ec1cb8007005e295447889a10d5a31d45128a4d0a7605542c788e302b60b4c285885b18fa08840dc852482b7)) (q (ReplayFast.packedGroup 6 0x295445289051816132c4d08a2f130e1fd44be88ed14a2263c5b088510782098c0bbc17702f9032e08182d50356031c0d6854114b2121423f8491091614fc29c8a2118fe320452984cb02be193c32985ad0436131c0478abf019618b45b041ab8a8229644168a52818f150452c80c7105a294a063c491035629246428485072a077402e839f0a822964245883d14962b3464380630206294c26588d902be031c29a8a51038206d43e38c66818f296452984cb000e119c16a80c7037629520e0c5410ca6086c29f853905aa0a3426341ab8a82296452a88f903560cfc6428c87107a292c36f86d914a606d42de82d503820b545298a59107a292c6408339078206ec08081bf02ed070652b8a05148e06ec4ef802107be1a520dfc8d9149106ee0818c7f190228bc11687f314a2086c2d68a76836b294c2a08a59190a321c41e8a4b0dbe2b3436c8c81000e29544828a05148e302c4ef89dd07be229409188ed12fa2f9c0bb834a8357150452c882d14a5067e16a84df1521006e4f8801a833306840cc88cc809b128c026419d8d260fd20cbc8d914a5063e118821680cb294c013826309b6019409182fb00ba065a0beca55000e1ea452986b9161e209a0b7ca5902023032089c35f09360eda078c53b198632b439882ed089a03c2086c23707c1041648280068207002c00741019412294a07fca0914a503f6005809505aa0f5c07dc4a3133e01364d08c49009903e66bd860d054a1cd2079c20d192d03c614f832880db2dd43b8850700da0c0a06bc021003a29547258b67028d02165258a6314fa127c0e8404d94960df41e5814f039e06ac127404184060432017c1ed000d00a6003868b0ab5003e0c7802700821504526800f05a611c2007ca4b001e29544f985d30ef622f46098113009a1914524400f94a2009c52684b50342295452589a10d021dec003835f14a6292446c800f04c6173c26d82990c8a0cf403282fb0c3e1a743c1805d020a1dcc04284bf18c20f2c2b78881066219443838c9f01c5003e5298a4911b2063c528850b004e295452589a10d021dec00388f10386003c07e80ff022a035c2c5802f08e612b44c386a901e602643c189f50f61003e5288027149a063c02085410342295452589a1000e23c43d4827906621a044688a5311b2086458e88cd039a204c16b8241001e00a40138a4d031e01042a08219119a0bd452984b50342295452589a1000e23c434087a90cd21c1c64f8279038623641af80f113b2038c47e866f02da08fc11984a502f900a627a87db005220e40128881115502d640080f880830104526810301f6040452984db016a294c52488d918cd01060c780270a820104526818f09d2294a020c027031e15040208a5117e10106526818f1496009c436842b0d5a1dac1af8a53000e089400081a105be29544d082cf04820b5c4788a7f02de045400780410f5228dc13c89130fb60cc428c851508fa0dfa0cbc085175505f65298007000a1f1c0be826f0a96313c18285e715f5063e529818f000d0196529810100c9062e306863081f3129c41480f90315055652a8e4b0ac605520c5c465060505ee5aa860d16a502060618b6b0c4501b6268808100d905d652a89010e4505862818a588017002c5264145975205120afc98314b905760b18be282b7002c52641559052129c07c823a828b0aac5a9855d0525050e46c862c826f392c2df8a550aba0ba46f58091020203ec207413394b208940e6412d94b2142c10c8b4e824b0bec0c1411996da2eb2045cc5d1222292c41080bb1bee37e41568843113213fc045410d83f608f207bc2d3032e1f4c2c240f194961dec52988d9137e001c5098439004e11f40e1841b044e271452787cd0d861a1c3968111066211540f540e394a61aa44ec40d79492191c52985c90bc60432062c8c3024902c60af823c8103392c414406985ea16141e1818a809b06ec003402f8b16035a013c069004e382c3068d8f01c637345248a5311b22f5c236802f195a0bb446b8beb056e088c404804d000e29544788563070e246c4528d7b105e20ac397880f0e6a05041878843069a2d4c5d9822f0aba0aac51d83971b9a18345a98809149223645258a4d14ba382c2f380b1031237846f580811cba12ec28980c4804f009c52940e394920e2452940c5921a03c2034c04d000e29544788069018a29645038a53181620b447687f30b7a277c52680b114e626b44d88a490bce2bb446c81df0e2e18f2062c069018a01340038a5511e229240da80b11499035e323861e818b292403480d7149a294c6768bd708da00bc65682ed17d6235c15b822316d2295400380b1038e31cc062865d0b0614244788563186610646c7860d16aa038c6f08e0b1c960382071c069149a294c05880e31cba03da071c82d009a001c52a8069016223c452485e711b2284c132816108ae0a2c10782fb0b3a251448e8b250c55035e5248a510712294a062ca4911ae2fac63f8bd712122072039c8bd103222aa038c79d104901a60268a55000e2924529806900e22964605870101c501c60178a55000e01a4026807314a629241c48a51023237845eb846d195a0bb45f588d7056e088c47881b519da2da40e38dcd1b1e0d1430688d9018a246c6bd884316a615741c383170a122ecc1558e0b14760e5c29e85370ac6035c01780711cba) (ReplayFast.packedGroup 6 0xb5404a8c2d0a16086408a83e70132287411e804701361b5c01b86a10aee03ac0158129149a06ac00480270a16025443e81890111026e0d58009004e29245348151149629544d08a531496009c52e809b100a1854308861313461ff2023c1ab0012009c08a83d3066229a40a88a4914aa04d40d58009004e142c08a809501320b54616821907ce287411e83c3007203ac015804710fa1a8436b8129001a0854129825916fa326209aca4b13421ab423a876f139a1984309828f14a504a62148195135104561df84f3157613ac41b8a4d14a6002401388ff1492297404d861110e2098452787c105ea17044dd40898012009c16a80cd058610541298088813302641f3410b881a0b9c094408381720f82032c213074e0e8409a40099492002452b808314a620b450288d9149a06840858c45096a0d7c032410b8106294c10c8541149a066417580691496002452b8a5511e628144d08177149629544d08a530c8e292c46c8a5d130e045408586770c8618e20bbca5d130e25f40be408385aa150404186ab1499020e10c83c312a22932004c5410426294c00482d503322932004c54117e2294435e83bf1576064c525800714aa23c441b842f14a612bc0d381910106326c0bb876f0b0e29240cb8009125a109c450885d0ab21a0c10b40838a822fc452886bd077e2aec04181a7042610bc5268a9b119a0bd44758057031d020e5f88a510d7a2aec41b854114a60efc25781931496020c0d58bf114a2025435e8abb0a82084c1df850b034e1ddc12b89bb07861f0a041c00714aa23c44d081a703220e145248a5d172e020c1348987149e23b446289dd13462284307860b18e106ae005800e834723b45584177949a0bd20b9ca57043a29ba0b7c4990551058652c8409148d053e2498a58828f0b9c0a78c4b0a1a2a3209ac56705ce157c047412990ea0caa091ca531056105a086c64d01d5031e0638a58820b296447c816e80db06840d18189035e292a024c06d026a397a022c045009203aa07fca51079e1742049c093149902fe54780bf05750396528850f049603941f34099817e0f4a049c093004e294c07f8a59020a026440c89f114a20254285810d017e10341e94099907a024c0138123012a294452a809914962b345298c87190a018c1ed88bd0ae1048e63f8c87190a018c41e8a4b159a024c01380ff14b2041401084ff0252048c0a38a53149223644524147820629a4285802114a620243ff832f005a0f2c20683d307c20f3c2a880b90192098403d8573149e176420984d70cb5048e082883d1496008427f8123167e2922094c83d14a2292c082802109fe048c59f8a4882470bd408280ff14b220f45258a551342294c5668c8114ae30fc42e84bb067205ac52484390f3e22a446c82a104be2cc41dc8a4e820b040c07f8a59107a292c0498a551342009c6428c87159a018c42883c1020a086452982d50a3e0a0454f815116be16b4528817307b620640df8530821b20644f883e4820b040c10c8a55097a147c54f8a5702a216b4478817e81ff024c013883d1496040c08280ff149226d452940ff94a620b45a0809314aa23e4529882d0206009c16a883d14962b346438c8500c62924106812302c211e407f8a510aa2131c5d78095065e10340864123907a31740108c7f17d6294c52584ff149217740498027005a363c07c8d7b020615d44168a5508ee392c64087ed1bc2382c5668c87190a018c0788af90c6205dc2df88211476048c35682a710e604a40d58c408253051c72e8e5f0976148c0948a4911b231fc6408a5d10120d9c1a8412385ea294c0108c7f149223640498027005a20f452584ff14aa23e441689a1159a321c6428063190206bc63a89911012048c06b81ab14ae310461f8351019a139c0ed87c2820b214410681048357294c2ee8b3f0a4629442a880950a160cbc4fc41239cba397c4a28941024505de5248ba9071237320b0ca5307b611e2099ca590c9e1cdc265833914ad041616a8c7f1902008428f83c1011e29540a885ad134223e40bf40cb905a2962063c82d0e6d024e06580931032294a049c0cb13e2031c528810514b2086428584fb0a32041452c80cb13e229444f6848d08fa08642858a530076321c64282011442024c202840b14c60582049ca51020628845b08851012601ac49383e507e228ca082c0cb105a294a065c0c714a6032c10c810505aa0662082ca53034218ec25a835f020a294c0038a13107a292c52488d9051601945f3410594a60644003883d149604144fe8a0d144623145cb8a48820b0414529863b06be12d441e8a4b14aa268400388f10342031c5668a4911b2296c452806514a2261c4be813302f90416529863b06be12d441e8a4b14aa268400388f10342281452488d914ba01944c3897d02ed032e52980c703423214643883d14961b7c36c8a59019612d40828a5305aa06aa082c00714aa04141af8a470b4628144d085bd13be0f7c452898712fa23b40328177907a292c5668c8102ee2f9a0d5c20d0331032e31d8a52818f150452c80c70ffe0c7c52940c7907a292c5668c87190a018c06381ad0356032c19f839314a6150452c848503420bd454d83150aae05b42278482819706ac06381ad0a822964242847f0922122c41e8a4b159a32040da8a49019629440d580c7035a296a0dac00714a6)))) (q (q (ReplayFast.packedGroup 6 0x26e4868116810b006420680950a1602644f883bd077e294c19783e10186032418080b9010a06b40f988a50c5a0e0401981ff04c20b8c52784130bc62922042c019081a0254285832f07c202e4061808510120e7452640858032103404a850b0132294c4fa88d9149101e600c87ff11aa0c7459389f514a21e0c28580950131015651d8deb121a02d200cca4d00160154013801900ba2a0402b80511492294c06588d9026a068c1ab82d505ea01dc3cc8a5480ef302c52b816b0196009c52880950412295411688a3020a070407d8593048a1a8405981268033294c10682f501960154013804d1496002c356807714aa02240d789a1148a027400c8809100e201463a8a57035a068c5fa814f02d602bc2d6818105aa28a404f83510072000438e401981961ab404481af134202744048807100a31d452b80b7029e00640e0822c80ab01e452980cb00aa04d446c8a4880f3294c04280cb026a2aa202aca53019601540058bf114a2025425a82d50412302c52b8079021e294a03cc40d14aa08b425282f502d60834082809f038200e42b7847f033d01565f88a510016294c0658a4902be236409a82d50a1a08342a7404d80aa013404d8a4f14a606fc524405580aa302c5294055949a040c058808505ce01e452b84bb02d6295404487991146190452885ad0302103407f8055162a2844082808f047a02fc196859300ae0bd413a40bf810a1e64528840d011219040c085ad07c20bd41384055820629442d68a8d029a10340c08a5702d60b9c01e82f507a22a6402b805100aa295c0b5818d06be126c44f8173020e06cc2bc4055834e03ec3b980bf00aa10a2082ca5114ae0cbc19c83e281f72944206808f047a164c138832d07c102c603c810514a902160038c0b14a501e60658a5280ef294c3ff811480c7257c058404b94a2294c28580110356025404f8cb30a9e2d7c0a8840d01f6012c01f8039007a00cc0478b0514960f3c002832f13e2098403d807700f20f8452681910c0e0fdc05c815b010a09541b18665149e32642b986dd00c62e7c32d40858bf227d2025ca5114a6103404a850b009602643b989f103c1012e52881ab012a1034285854f01f637845298cc3195a14ec2c0861b11e2027c5af8dcd14ee21440258a510aca142c04a80110356027c0428a51002201dc0d58b5f149a096c0f68870810b021417a8a4c810b054411e88f1149a056c02886ad0fce31840f1404b9496317c48882ed17d61134078829f06e61a8c0bd81ab14a2292c36d801104aa07b40ff804b149a0c1c08180950a16084c525818710ea055c03282490afa21a413e808482f7090c5268c731b1e01d40288501175a0f4457988cb1cba0d140bd85211c1604da0f0c5db1491056e46d82f5019a1b320a3ca510a16078461140dd83b6037452940ff812a051c52c4069841a01a2008c011002e03fa0a2c2d50016323a05ec15b001d022e0458a528013051400480bc8227002c08940e38d5e038a10fcb8514a108760058288843716cc0e7410182020b6205fc181017e29620ccc20d0331073608081cc833f08340cf421791ee14b210ac0090961084628d8a388413142c5458a5881030ff4040412d801204b205dc0bb14a5080e21780090789080600489ec83fb002c54f41fb80161dda0fbc219001228fa0fac00b135d07be00487dc83db0efc00487a283d7002c28f41e9801630ba0f3c00b14d100ae105802b070107962c1807483bf31cc08186f883bb31cc0818cad0611002e005800e83b7002c00741d7801e32b45eb846d05d9073e003856314a901b60368a58816b002405a41cd88b62962080c10114b10556004815482bf057c52c4137801204da0d7c1af14b102460048090814b002405240e18012038208bc009022d071e0f38a588243002409041c5936a29620e1c27b14b107064678a58837f297452c41bb801207320dac0090859069e4d58a5883470c9c52c419580122d3a0c9c44914b1064600484f482e305c452c418f80122ffa0c5c47514b106065958a5882fb2cbc52c4177957229620baca5d14b105760048a40826b24b452c41298012244a093c5f114b1047e2958a588233114c52c4115863e296207ec6ff14b1028e3808a5881371c1452c408991f2296202cc00909ed01363818a58808f295c444883302ba11aa015c33117710026524800914a217fc0c088bd115500260048027005606ac004802702a229a2015c40d0056002452a89e1008e292c23a88491bf2009c47c87b51af60a9419889a10b6205d40d58cad18ba244417685ff012a142c725809304320b5443e8c2d1c16013440487ff100e363c30685d50e6a294c6f081a31986113429d854f196629dc44483810066022450288e518e6138c08c86a316ae016472e8c8b127a047c483405997320d345ce8ced15f2062c42188cb0b7e072405d870d1476136402c4089804e0b5452b885b06720b8c1e7857703fe03cc10a8c7504b222a2026ca5511f2268442688a6808f0024013802b14aa23e44f081ab14d205443da840d04320b9c04a850b0a9e011c01585ff101222942fd4047814601340934037813e2ef2015ca49022a00240d5802714d2054401589cf081a0f4c19884751496002401381ab022a295447c840d07a6142c10c809507ca2e1407e880914ba294a015c009004e10340d58009004e) (q (ReplayFast.packedGroup 6 0x2244278e0b149a01b44048c7513222a9c0cd802705aa29442068011012a00b400180450baa00e40288067065a294c5f480eb073606b412f8a71067e05b40b5811f14ae24c45bf402d841a2934004806d100a00d452589a1054e02244278c75154e07740818cad18e63174488809309c6088c0088027005a0b543068a51081a363c07c8d7b012a373429d804b14a6378430c8cc30d46171c03b8af9029e2ea4676852115e6022c4218a3b16a60e5c6f58049121a37dc3f683c9013d012e106802705aa2944206804b14a5016640280590399019e0228bd48097009c5288a4d020602540048b050b5a1fcc06384a50382295c0b588588077009c16a8a4d0012083417a80190595004601a8a4b0012268404485bb0d52064c5a04009806a292c00486ad1342009c528801103ce05443b780970cc2184c01d880501aa292201dc2e114a500465288a4d0a16009c04a80351496002435689a1042600ec16a814503ce0bd40fe8151081a00440168067165a31d4404806f00960af40358c9c80df293417a8a510a16295c28d816b014a041415e822880d72944013808480cf084c285843911e202a41df80668077167c2f58a5708721ffc285821311c2063a004c02714a202f410c82d5012a142c059806f14ae01f4526840d00220f9404c803700120abc15c857700a2059a004cced14a202f4656803518ba24441768529007635ec254821900fa142c013809507ca103404c8beb053e088c5b484c3028a0b5401b803900d60ed4725806f1cbe295c05985370a7a382c0498dcd01d604e410d8009004e294401a8a4903ce054452589a1165228042cd86130c2a198435489c514a500266c78af90012210c0388c73175900ee01d8a5281230fa4524407d9c96183452989f1006a317448880bd195a0bb40498ced14922fac14f82230b062da403e8c5d17d60a7c656807118e62eb203ecca50a12363c03e81431af501f66f08a5300de397c5288e0b004e05146e68af917521484421800916a602ec41f8deb10460242037c03518ba244405e8cad05da382c0498ced149626846e6856311e201bc6398d8f09c6088c0f28b690136294c03e8d7b0c1a2be47258009108601c45d68bea8137294c72e809b006a292c4d08a5111e201bc2b180b3017a142c013809503ce0544705814505aa08646768c5d081a01ac1f2809907a608f41988a490006004405888d91cba29d43358623191624f4343882f120d02c64888cad05da024c63984e304462da40f28d8f0a7a142c0138095028a0b5410c8cc30a7615ec0c7821d0d462fac725843715e62eb42bb8bb3119603cc6f08b55088a038203ec07d0d521abc0588a48813733b401a8c5d1222294405e8cad05da024c5258c7309c6088c5b489a111e201bc0f28d8f0ac602cc29e850b004e0254705814505aa08644f88a531bc229245f588d9175a01c45d980b7006a292c4d08a5111e201bc6768c5d122202f465682ed012631cc27181e51bc237346c7822316d2293410c802717d62eb403883450a42294c25d8563016614dc29e82d516be382c0a2833f128a081c5398d7b101218341468843073602ec5a98e4b00a228ec1b88deb0fda026a05bc20f119615ec10e8b550c5a392c07040b3806a31744888a51017a32b4176809319da009c63984e304462da405b8a4d016502de5288035149602f46568c5d12220bb42948ced062e02dc26180751af61fbc6298b4114ae27c409640b794a2024c01a8c5d1222392c05b8a57025a27c46f08b411b1e31cc05f8d7b07da294a05fc4e315f202fc5d68bea817f294c05e8cad1c16024c6768dcd00e222fc4218521026e18345a940b794a602f46568e0b012633b401a8a4b13423174488856311e201bc6398d8f09c629245f588d9175a01c45d980b71af61fd42f0862d105e203a05bcdcd1086183400440b384320b540e980cf019a397409040b1938a050a054c43911e202a201aca53006a1fd437940a9831e295a02cc0f501de040201aca51004e103401e80a90ee6076c01a820d14aa0224173809500b20cb41bd880b124a175425083a3016e07d42b382f9098e07045264059804e076c0588a51041a0164206803d01521dcc05940b78196294a059ca4d10e20bd40a6816515fe0752054c035101229240ba8a5280b3009c01a8019016221cc5264035804e29440a28219149a009c0ed8a510db6004405882e7006a076c528850b004e30940a88a55149a1b6c00880b105ce0254206803d01660f4c1f3809901ca01ac198823d00061e940548059032a10e421f8a570cd611044ae84030c460bc409d83fe806b15dc16582fb03b62944173803d012a103400886db0aee29240868035077e2f2c182863d11b2294a054c02714a2076c04a82e7081a142c059809900d60394058823d149a15e40ed802714aa0b9c5af803d05e204ec05480b70942074458486ad027e111c50840b7816e293402882b3086902de52684c101d22302059c1db14a2142c0138c2505ce2d7c52686db0162103401e83bf079e02cc0a383cb0852015c1058773093e12840db82f117ba13042a640b383b629440ab89f114a6009c36d83cf077e29542858c2505ce2d7c52680b1081a00f4524828f0852015c3b986091076012c5ca806510ea186c13e8a57142221a425c40b183122932057c5ad0d4902765ce809316ad) (ReplayFast.packedGroup 6 0x10f42b3826714290096006804917e22944285800114921e3410c81b514a623642f3863700ba293413582f512fd008e5f88a51009210ec1de8200803b012425a8a4c802b295c5f88a51009210bc28581f7001a001c4f88a530002292441d8609051d004e5258013002a32945f88a510356142c10c821e802b292c024849b149a1e9c0c68005047a0b4c2bf401383be06ac65681dd05ee088c14285c706e601d45298bf11b9a392c705810f00d600d42df800d14a629345258015021e35ec5eb860d03562fc402487a71b1e20f462f80011b9a31cc7058a4917d6227446b8545084a210c5a9855d1bc228ec6f5890d030a004a00ac00d149601241af8a5317e229440d5803d008a29241f48c5a8027295472586270536295c72e8154800b294c000800d14921e342f38005002a1f540094015800a01e40064005800229242f3800d0f1a00140108023003a01245268a55000e284c0148a49004a292c024849b002900a625a83cb06be1f5441d8bbf06a204442ce40258002001c50985e711b200a409180248053003452a800700021a2c50985e70f1a2364010802317e229442858049149a12d41e5835f0faa2efc1cd81490cb2029c05c822713e208642a0825d00de0f92012c001001a001c0178a550d162a240148a54802b23545f88049021e2c9c652878306be248a009cbf114a2025401080230a160124526840d065e0d7c0418ac2800300040248a4d0a82067a000c025002a397452a8a570ac6392c7058bf103be06ac0ee844d0a76330c6568c7317ae01fc35185c706e6004c03a8dcd1b1e0034528804914a6043c02680350b7e1d8c6bd860d1bc2293401b80010a0206645258c5d05d6268435684fd0022210c0328b53147637ac05a890d1bee37e4156805b06420fdc62c8041068e28cc212851900cd00de00a8e5d14aa295c2b18e4b1c162fc40ef81ab03ba113429d8cc3195a31cc5eb807f0d46171c1b9801300ea37346c7804d006a16fc3b18d7b0c1a00b4421806516a628ec05a85170e1a163c2c640258a82012200acbf114a20124101401397e22944024801314ae1af44f887eb1491004e524800d17e2294402481ab14a61f3c109850b149a295459487ff0bca28944d988f10fd61e0c1b08a4b132a0ebc5778875093a212c1af8b6100c50036529800d14a20e24524400d810a15045268a53043206ac0d08b1d096a142c012800d0026097c04683bf042a11f4524838907ca00542a08197149a0d7c25a81a1074e01443d380e300d2153458980430409005629d801518ba317c14e82d301ee015c1248247006e0bfc56f81b9033900560428541004a0efc096808b14a60234526801514920e24306819703da295400388f1034200ec02e850b07ca036c2a084a506be293417a81990a32013c1bc83250632024426a403b9cba073c7258e0b19da06ac65681dd18e62f5c03f822316d2160c049835500e2142452488d717d6242432e803b0b7e1d8c52983891b9a2ea46f0825f0432293417a82c90582292c02980e309ba01545248a53000e295424b81490e36085c1134055998610840fc87ed00ca2d4c02a4025810a009402b8c5d14960e9c1d08295011618340368085004a15045268a530432068458e850b036a066416b883880db37844f88ced035632b40ee8c7317ae01fc1118b690b06024c27e80710a12073c52980071c96382c5248beb0712235c5cb8dcd1212230c32e8d7b00760a440f885bf147637ac314806d0036037405a8e5d040501b6676809318e62f5c03f81ab195a13f40388beb1492235c48481f1039e150410c8e4b1c16330c0dd806c80af15040d5850b0432293414e82d301ee0bfc126402594aa022c00380850a822934529835f096a183428582191552025c17582d31496268401280850116294c6f08ced035632b40ee8c7317ae01fc1118b690b06024c526809705a6317427e80710a12292c2a08aa900e637340e7860d0a1608647258e0b00a2015c094815d14922fac4f883cf11ae22ac0a5890911861fb46bd8bf303e20a442df8deb1476243431480b51cba146a012cbbf004a3784676809318e62f5c03f81ab195a317427e80711496150452980731b9a07741118b690b06073c00382191c96382c4f888ab118635ec03b85bf14922fac46b820f12120a4466181f1147614ec0dd862900d900960f781b502ba11f42528a49014e038c52684b5000e294c5df8a4b0a82068410c8a5505ea14742a6897f004a0d1c137820b018a1ea2036c2e51cba01b204bca4d0a822b92048c5410a1608640da812d07ca03b405c80d106820d0c191408b810a293410c8950810b00245f8407d894631241be407789860dd401d40659bc20192037c08d02b901b628b80b4802332b4661853b002101ae6c7804c80cf06a40944001800233b2032c60d017501366bd85948097294c46c8a488093294c0048389149100ee5298de1007501160268a510a16019201dc6310b9a17f40e540359b9a3784290402d998622d2008c6a30139002652a800914a60242004c0110c1a363c07c8d7b020632b40ee8c730012022401a8c5d1222373404984e3044600b44718b691c1629245f58af9175a2ea4038884305562d4c2ae8a3b072e00ec0248a530ada05d430b8059119500ee00480cb14a500b6004802d0196294a016c0351496268401d82a70012))) (q (q (ReplayFast.packedGroup 5 0x11f40198c5d14922fac004829f01e223640168af900ee210c0e4806506e200440358e0b1475004600882650b5e1f4417d805d10c6008c1cd40118002097c106823d03d601ec0ff815306ba056402e8061010e017c17d8054801f295452b8a53001e0ce453080c90182009c0378a4c801f295452b80110002295452b825f14a6002c10682d5007200f40198c490ace0034252800f011e08f452485ad04c607ac46c85e302a219a4018801706760d740a98067156a017a018c1ff02d204944b3401187020df419884a30022012c00180130062002201ac07d0001008e19f8022804f00042d6803700260f82001c0010006128c19880f514a6002c10682d5009a197c3f2856b023a046c0a88179047e014404a824707ba00c400440198b5a00dc125401180022954005820d05aa159c006800f011e08f42d687b903d5003e00084a514ae294c10682d5001609940b1827708d211841398a4905f6028419f830511b2297c011886314a10036000820d05aa002c263804114a1001e00a8a54800b002429c80010012294416a816e80032924000805b14a500065f581cf1c96295452980070076003c65681d70a52003422680050a76171c1b98bd718e601fc0138c5d09fa00442848dcd1b1e0d1401a8e0b0b7e18340318d7b10862d4c2ae8a3b1496330c46b80190c2e145c31380570cda00046768de101bd009e0138a5514a6001c01d8a5100c6006c46c898f00e216b4089401998ba31cc007800d1986235c5eb809307650006000801880eb000420340738002006202cc00100b101c600080c680df0004099406d80020582035c00101ad01a600085bc80cf00040e340638002071202dc0010385015e00081d880ab00040e0405380022aaa028c00102e1013e0008542809b000460740498002302a022c00117ed010e000818a80830004517403b8002164201bc001030100be000817c805300040ba402580021fca011c00102310076000831080370004065401580020222009c001147900360008a5514a623640658007080e08b40bb80a301fa2762002c00d000a2fb4000800714a6295406385ad0b22294406588d9131e07140138112801b003c6568bd718ba0d64049879d18e613f2002ca49001e32b45eb88d7028100060d58cad000229245f5800d17e2294402481ab000232b46398beb061a084c002835f0a16042c62e8bad01261e72006cbd711ae0502002c10f14a50006011800d1492294c46c80010bce1e3431b805d002a052444e883b14aa004c3458a13000a2fc45288049149a00944f883bf003627d4168801d0826083c0d288090212099419f8bbf044e1bec56183a70102) (ReplayFast.packedGroup 4 0x29541d0800b074e159c00683a3074a083416a8a51000a186c17c80551499001e0008a550006293c40387f51012002c10682d5006a005c0008a55006a0074529806900a60104009812f02561294098866902fe0cc42ea83830702202c01f8667037a04f40038889008e25bc23e84c5132226f40d8401794a2002404a800f16c217b41be8331007200f42b38a4b015e092a008c001081a2d8419b400f8002294c16a847f03322932003c20d0042293417a80548007294c001878317162922001c0010016083416a8003074e0e842b38a550032001c5298003074e0e842b3800f05ea2932007c0451499000e00380590fea201c40480030002202452980750092047452488d9014e2efc02e86390c122e2a001c00100e6083416a8a5714aa003c0018013005e002403d848b091e10c416240038002295401a8e5f14ae03d41088025009a04740088331015a15ac0a881eb002e00e41be804b0005005e52b801717a605ac52640178ace08f40008a53149223641988a5504be083400f81630b5e09cc17d869b030602ac00b8335094631241058332802f000452a820d05aa002c00c800101ea294c10682d50016013432f87e50ad6047408d817902a208fc52f8050802300047258d7b054a18345298d8f00e6002c656820d19da17541c183811016)) (q (ReplayFast.packedGroup 3 0x7a43b98b0314a60544524884d1715003e000840d00120f742ea800b0a220b54106861b16c217b406c83a305f20154526400d83f6027c1238cb302a20044015803d1496001c59280e70e9d001e00080d314aa00542238073041a292c1ec8b25076229342a482f50982013c4dd4005800201cc16a800b041a186c04a8003101212143fa848908f626ec259840d055229541778749115e08e419880111496092c46985ad0085000e3ff800114a62024005820d05aa201c3fa8003003a2954002807500da00ec00685ad14a2002413f8cb3001e0042002c00514a61e0c5cb8a48800b201c001801d14a6001c52483890002) (ReplayFast.packedGroup 2 0x1149200a452940018002006c529400180022944001800509762932002ca5514ae00ec5294001800a000c40487f500021034004807300160254223820d05aa295400a8013001a00040048a550082005420682d50016083428883dd0da617540078007007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080000000000400024000000000000100440a00008a0000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080000000000400024000000000000100440a00008a0000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080000000000400024000000000000100440a00008a0000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 55, 59, 77, 79, 86, 90, 100, 154, 157, 174, 219, 235, 250] 0x4000800080000000000400024000000000000100440a00008a0000040000000 hsat ?_ (by rfl)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
