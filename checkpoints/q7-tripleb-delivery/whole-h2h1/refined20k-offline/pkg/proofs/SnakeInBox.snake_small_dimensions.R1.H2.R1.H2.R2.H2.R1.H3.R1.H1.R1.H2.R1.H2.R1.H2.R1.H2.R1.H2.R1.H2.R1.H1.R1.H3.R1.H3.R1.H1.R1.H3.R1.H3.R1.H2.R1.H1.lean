import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ce1dc37867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3ac738af)) (.fork (leaf 0xee1cc33837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea39471865)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb5563234)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x12223c46889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeddd4254)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61b43584b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be36c4f89b)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23d4798b5)) (.fork (leaf 0x18624c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe0dba372)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61cc31833) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11f88e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfcdf225c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xd219c32863)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61d439853) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11d80a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10615d) (leaf 0xf55e3258)) (leaf 0x1de37c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1b435865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de39c678c7)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe6dc6250)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0xea1cc32835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xcd593242)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1025fd3f8)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722c454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021e43b859) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0xd85a9248)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021c436851) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb956b236)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x13625c49883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d61ec35863) (leaf 0x115623444))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1722dc5a8b3)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13623445883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xe3dc037e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13466127c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x120890)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x19222424809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xff5f73ec)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21a432849) (leaf 0x110619430))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdedb624c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61cc31853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10413f) (leaf 0x11e88c)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x6b056)) (.fork (leaf 0x1722644a889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf95eb25a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21bc3382f) (leaf 0x138840))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb155b2b4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1478de))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe9dcc252)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1d42a835) (leaf 0x1408d0))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd159b244)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1318b2)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x720dc1a833)) (.fork (leaf 0x1722a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de3ac678af)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd65a5348)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea39462865)) (.fork (leaf 0x1de1bc3382f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11b806)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1a228448889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12b826)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1d61b43582b) (leaf 0x114621440))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x17a2ec568ab)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xe2dbe37a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc758730c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfe5f525e)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a433829) (leaf 0x134838))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x143856))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdcdb2362)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61dc39863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc05792f0)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf75e725a)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e2444788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe7dc838e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21d432835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xcf597242)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1f23646b859)) (.fork (leaf 0xd219c32849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1161ef)) (.fork (leaf 0x1021e42c839) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12581a)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ee39c63867)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbc5712e0)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12c8a8)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1288a0)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1d439865) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcb58f240)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c629c51883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x130830)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d21a432829) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12622c41803) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdfdb836e)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4e89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfb5ef3dc)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb355f2bc)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x10d18f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12a824)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23bc738af)) (.fork (leaf 0xf21dc39867) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x106605262)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4246)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xde19c2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb6565234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x112a23)) (.fork (leaf 0x1a224447889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee5d53a8)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d61ec3686b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c578a7)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13224444809) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe25bd24e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23a472869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc6d8623e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12f82e)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xdc5b1360)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61dc39833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbf57723a)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12d82a)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e18d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe75c738c)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4728cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xce595242)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0xd219422825) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xea1942a845)) (.fork (leaf 0x1d22e454889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1021e434859) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd95ab248)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021c434851) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba56d236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2644a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf25dd256)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61ac2582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15623c45883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x101153) (leaf 0xe45c1380)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21d439855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xca58d240)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xffdf83ee)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 22 6 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d21e434865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdf5b736c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc357f23c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x79072)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb255d2b8)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xeadce252)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x104147) (leaf 0xd1d9c336)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc548a7) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105e04262)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10a177) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x124898)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca31452865)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb8569236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x10ea1b)) (.fork (leaf 0x12e25449883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf05d9256)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d61ec3786b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x17e2ec578ab)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe35bf37c)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc8589310)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4681d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfedf63ea)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a432829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10317b) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdd5b3364)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc157b2f4)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x6704e)) (.fork (leaf 0x1722644b889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10815f) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe21bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ee3cc738e3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1298a2)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1d432855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x122894)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d21a433865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdb5af24a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61d439853) (leaf 0x13b846))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbd5732e4)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf45e1258)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba15429845) (leaf 0xe65c5250)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1d439835) (leaf 0x13666527e))) (.fork (.fork (leaf 0x103145) (leaf 0x121812)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x101dfc260)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2b45288d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23d4798e5)) (.fork (leaf 0x18622c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d239c64869)) (.fork (leaf 0xe618c29833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfbdf03de)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e63ac71863)) (.fork (leaf 0xde1ac2782f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb4561234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x11218f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xecdd2254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb212423809) (leaf 0x123896)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x107607262)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee19c23827) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2bc53827) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd55a3246)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb5d64234)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16224447889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61b43582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2dc578a7)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x18628c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12789e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1e61cc29833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfcdf23e2)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xea1cc32863)) (.fork (leaf 0x1762b45588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61dc39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11d88a)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x85)) (.fork (leaf 0x16e27c4b893) (leaf 0x14b866))) (.fork (.fork (leaf 0x10815d) (leaf 0xf5de4258)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d6394718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x13783e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe75c7250)) (leaf 0x38c3986b0ce19031c43046)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ea1d439865) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xcdd94242)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x102dfe260)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 15 6 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x133836))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x20230440841)) (.fork (leaf 0x1d22c454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021e43b839) (leaf 0x142854))) (.fork (.fork (leaf 0x10714b) (leaf 0xd8daa248)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1de39c71867)) (.fork (leaf 0x1021c436831) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb9d6c236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf1ddc256)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x116a2b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13623c45883) (leaf 0x14585a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xe45c124e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf21d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc9d8c240)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xffdf825e)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21a432829) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdf5b724c)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c72869)) (.fork (leaf 0xf61cc31833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc2d7e23c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x73066)) (.fork (leaf 0x1b22644a889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb1d5c2b6)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea5cd252)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc758cf)) (.fork (leaf 0xea1942a835) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101147) (leaf 0xd1d9c244)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x105603262)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d22a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x106a0b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124818)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea39452865)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb7d68236)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a22c448889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61bc3582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac568ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19226444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x104151) (leaf 0xe35bf24e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfedf625e)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a432849) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023e440879)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x102a03) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xee1cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc0d7a2f2)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x5b036)) (.fork (leaf 0x13225c4a889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xf7de825a)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3ac738e3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x129822)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf21d42a835) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x122814)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x103e00260)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c4c859)) (.fork (leaf 0xd219c32829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45588b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4778ed)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12589a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbcd722e2)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa25449815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf3de0258)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba354668c5)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19a2444688b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe5dc4250)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1d439855) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x102145) (leaf 0xcbd9031e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xde13c1780f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1308b0)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61bc3686b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14622c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe05b924c)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec39833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc4581300)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62744d893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfbdf025c)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11a804)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x11018f) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12a8a4)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e23bc678af)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xa212423809) (leaf 0x123816)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152874))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x106e06262)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd5da4346)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3b472865)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb6d66234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1a224446889) (leaf 0x149862))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61b43584b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15224444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe2dbe24e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc758723e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12f8ae)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21a433849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xf61cc35863)) (.fork (leaf 0x1762b45582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc71873)) (.fork (leaf 0xf61cc3583b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61ec3b873) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbfd782ee)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x87)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12d8aa)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d639471863)) (.fork (leaf 0xe21b43282d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10f18d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe7dc8250)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21d432855) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xced96242)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1035ff260)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xde19c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1101ef)) (.fork (leaf 0x1021e434839) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd9dac248)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1de39c63867)) (.fork (leaf 0x1021c434831) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbbd702de)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2644a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x102159) (leaf 0x12c828)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d61ec3584b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17e2ec5b8b3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15626c45883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x10c153) (leaf 0x128820)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21d439835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xcad8e240)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15629c51883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1005f93f0)) (leaf 0x1101d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 11 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d21a432849) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043f871) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdfdb824c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc29833) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc357f2fc)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4e89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfb5ef25c)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e639c718a3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb2d5e2ba)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeb5cf252)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x107147) (leaf 0xd259d338)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105e04406)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e43b869) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd7da8248)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x108a0f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb8d6a236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x110a1f)) (.fork (leaf 0x13625449883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf0dda256)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61ac3184b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac578ab)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11e23445883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe3dc024e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133e604be))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x120810)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xff5f725e)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d21c434865) (leaf 0x110619268))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e638c59873)) (.fork (leaf 0x104a07) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12689c)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x12be50278))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x6a054)) (.fork (leaf 0x1b22644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf8dea25a)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d639c718c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb0d5a2b2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe95cb252)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfa1d432835) (leaf 0x140850))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd0d9a244)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x151872))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x131832)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x20238440861)) (.fork (leaf 0x1762b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdbdb024a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbdd742e6)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2644b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf4de2258)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b43582d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be35c678c7)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3545a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe65c5388)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xea1cc32855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x105145) (leaf 0x121892)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xba1540e815)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1025fd260)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61b435863) (leaf 0x13583a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba36c4e89b)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14624c41803) (leaf 0x144858))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61cc31853) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfc5f13e0)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da39471865)) (.fork (leaf 0x1de1bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb4d62234)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x11518f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd45a1246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1328b4)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ee43dd89c085eb0bd44d9443192c625b44e0442f8eaa1eaa215c3f3142a0fd2212c9b503ba1092214c13508ee06e2213c7ab1359087610e89ae884b1384266442193660ed417f4405908620a2201c7250df11006470861d07ff24244684333866626b2047c08f13550ff626489b487f30fbc1fb809b083209921f5c9a9026a11dc16443e9826a101a1f3c9b50d0a0f8e4a6893287c309fc2f186210bb50f7e4d887590ff90f760d889a887b71eb453087b0876f021413d80cc876b21d443b826287671ef43db826a8763210442289c0875f20341d7421d843a1fa41d7c81104d50e864d58501011a08ca1c8c0f101e609921c5c95f129a13321c4c9ab047a27fc11c4383811a26aa1b9c7af135908764d787e5043a1fa21b3c34f069a09621b1c3a910490d7e7168e3c85df0bbc645435b85de32221acc2ef190d0d5e1778c8485670acc5d1435585662e821a9c2b3173d0d461598b9c86970acc5cd413b82762e521a4c13b17250d1609d8b90868304ec5c7433782762e3215bc2b716ed0ca615b8b74864f0adc5b94323856e2dc218fc2b716dd0c6e0058b6686270b2c58a431185962c4a185c2cb16210c261658b0e860f072457942c5858a2b8a182c2c515c10b1e1638ad485bf0b1c56942bb958a0b7c15d8ab686070b7c55943019346158a178c9a505e10bb64d282ec827f269409f42ff936625bc17ec75d11390bee421881e85f3327464f82f58ec226c2177cc7f00023202164c1ad13510b0e48088ff13520b0602589ac857b01ec03942b990f221ec13142b796d609fc5b6413b97122e2c09bc1370c0a26ac09d89b2826f26a409b89aa856b2de44fb8b7a85672e5c1478b9881c32d645ab89ef165d035e06b8b428017002c5a98b430566002c15f82cb16a603845828b15164e002c16581c916a603845aa8b3b167a2cbc5918b1305de2c0a159cb1913da2c6a070cb4315f6279c57e400b85ea03841658b17057e2c241648af9058a2ba415b82b505720af416082b3001638ec71c8a788017002c54342b385662a52160c2c1153d0af615e8aac85730ae455e42b5856a2b3215bc2c315b5038616582bf03920b141638b2b165a2c6458d8b15160a2c1c57d8af515c62b5407082bb056e2ad455b8ab1154a073455140e1958a038455f42f585960afc0e48b3f16822cbc1718b27162a2c1c177caf315d6278457642e3965e2c644f58b1a85bf0b7c550826d15450b7e15b8aa485972c2c1408b0c857f07241648af683930b2c16f82bf05760adc5638ac915822ad455b8ab1154a072455142df858e2b5a165c2c515c90b2616482c705862b62164c2c515cd0b1e567800315a10b1656e826f15bd0b0e15a82bf15950ad615c82b515750ae615e82b915550af616082bd15390b0616082c31c7238dc53b42c380162a12160c2b315250afe15a82bb15710ad615c82b515510ae615e82b915350af615e82bf1c6e38d453a42bf80162a0a15ec2b315210aee15a82b7154d0ad615c82b515310ae615c82bb1c6a38cc53942bb80162a0215cc2b3151d0ade15a8a97056e0ae47188e2f14dd0ae60058a7c856f0acc54542b5856a0adc7198e3114e10ade0058a7e856b2a34159c9a51511002e4d08a7a80130024517800a85470024516800a853f0024515800a85270024514800a8523002450f800a800f0024509800a800b00144e88006851f00144e78006850300144e68006800700144e58006800300044e4800284ff00044e3800284df00044e2800284db00044e1800284d7269c4d189bc84cb26944d089ba84c7268c4d389b884b326844d289b684a7002c4ce800884632664005422f932e002a115c987001508a648f800a844f215c005422590aa002a10fc773000d08763b7800684371da400342198e6a000a10bc60f000d0856305800684271764001420f8b66001a0fcc5af000d07de2c7800283ab161c00341d18b0a001a0e7c557000507362a880028393153c00141c7800e153400241c5800e152c00241ab8006150c0004199800615040004195800614fc0004193800614f4000418f800614ec0004187800614e400041558a3200220a9c5170011054628a8008829f125c004414d892a00220a5c3b7001105261da8008828f0ecc0044145876200220a1c30b000904f6184800482730c1c002410f860a0012085c303000904261808004820f0bfc002410585fa001207ec2fb0009038e17c800481bf0b2c00040db8592000206cc2c7000102b6162800081570b0c00040a985820002053c2bb0011029615b800881470ad400440a182aa001204fc153000902760a880048137053c0024099829a001204bc14b000902560a480048127051c0024091828a001203bc143000901c6084800080df0414000406d815a0012035c0ab000901a6054800480cf029c0024065814a0012030c0a30009017e050800480bb027c002405b813a001202cc09b0009015e038800080ab0184002405380be0012028c05d0009012602c8004807b015c002402f80aa0012016c053000900ae0288004805300b4000402780560002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x11fa326c27f077e0454086464b84de02c404680728aef090408c85770ae9152e20d854a8c8f09fc0b6813102190026004899a8a3b14744d6464592de26cc4ba83e913550abe15682ae8c8726d44a58869126519064108a411051055e147841b025606ec08d81568c7f067c4f981a08a1b1434076445f88be26b2057c281015d131626289b4899f133c4da4407880e26ca1bcc379135d18f600087368c77227c4d9462b914e26ca310c8a113650a7e14f898a8c2f22744d94615914a26ca299c7ab13590a8e15185328c271fac4d74611900e26c209fc137027d0b3600082cc8c1f1fa44d743db87b626b2306c7b31359182e3d889ac8c131eb44d6460784fe04321bbc377135d0dee1bd89ae86fb0df44d74381870226ba1bfc37f135d18161378072806309b401841b3836626a2301c4091365104620889b2881f103c4d9440d881a26ca24cc28f02ad0a4e1498498835f06bc4d446018006018a2edc27f0bb508de11b89aa847308e44d54235846a26aa11dc23b13550cb619689ac8bff0a8c4ca4335866a26b2195c32b135917ee40189b08bf31ff44d845f58012266a2f8c931136917b649c89b48b2724d44da4535926626d2263c4c71369107e1378592864f002429a430b883e108c4df42c7864e0b1c5b08b5901f22d5a163c5f1061617b41638b35163a0c240d88591060a0b7c2cf8303155e275455845f186162cbc59982c70bdb2c6405b8b1a8bd7075c2f4c29d04ed179669f853b1a81178637b8a4d0df51776186830f04b117664d4816f025e0b222ebc9a9025206ec0db45d397b219a45ed43c5878a0962214c055005e10a22acc26d0ada15622e8c9011199167e2cf8ac28923124470045cf892237fa185c30b169916462c88aee836306c457f45b79bb637742d98487136516d610089f9040916ce6ed89031bb916c669f88131a8116be2e980e68b5b19bc0e9826b0b57001413245a998ca0ab463145a79872307460a45a599de1efc67845a3819227a406345a18e4a1bd223fc5c50de911e638386f6881711fc4d6891108f226ca198c135081d06d60da89a8863704cc4d54311928e25044e0430792122332171c80f10162702165c9ab047e08ea15fc47d02be116a156c2ad0e5226a215bc1210a990ad61c68813135d0ace19889ac839318dc31c82628277102c4d940d784da156206ac6330c56098a05fccef068e33c2005c2b50b420acc09d82c5170e0adc18883070016072415f82cb16ce2d5c5b48b1905c6035458c8b57017e2baa06acaf3160e035c58c8b5701aa2bea06bcb1516062c4c5948b3b01ae2d3a183c30716460c6c0708b3686230c6c070831116762d440058b688b43163c5d842b597862f042d082b5176516861628b8306920d54194c58f175d0b1619485a106162d441628311167916865b2830b16962d0c5b18b5913e22d5a185c2c516722cdc17182c785762c7a162c2bb060e2c9215dc30b0b42168c16282c70b3e0aea2d1c59115e116860d88b008b3f2afc0268ac0800f31c40038c728b3732ac0028cac8a7b35c429e8d6e89c737444718dd2892312446fe84e31bf5124624889b48b3338741518e1e862738940048e2686230c1c594831303620afc5824307862216642c883068b3306c4581459195d6021c576458f974a18ec5d342f99362163c64f8c9d05f20bac4d9458f935a32743af8c9e846708cc4d5458d935206fc01f83dc83632bec0478afc835b26a40d680910361162e14082648af315e44da4589826e023c119458793660eec20e840a8b0b1fac4d74583926226d211ec23d135516064678a4f11a9132e26589b48aff26d44b7886d126115f6431886504c515ee0ec81db04b115e64a4885b127115de4f182028aeb090408c820489d713ac1228200809f076c039404d809e01344d4457388c60f0c1f745718832106c13240b9817202ec12c43d787b20f5c12c4569935a0cc44ec83348acb1f243e9826a8ac726bc3a488311292157a2b0c9b301260284206455f8fca26ba2adc4df078213422abc2330472024c2aac24304c9154e04280c88aa336d44598db68a9f236c467454d83fe2774101454b823610aa2a4c6631351151e20d811b07e9151620889fd0815013e02785711359150e2e3881e8a8326a44d684f108fa125419581ad01fa0244132453f92de26cc1f589aa892337ec6fe8491129e26ba29ec849136114ee40d881704d514e643c88ce8a6f1d644d9453193f606ca296c87110de098a197c32f135914a65ef8bf4848f30a41238c2a8a471fb44d744258782109228ec75d121e109a28cc9a9036e27f41ee45179142298445245159bca0a4c6f345139b6a36dc45e88bf04d5144615280ee8a1f09ac3a287ec8a1b2794074450b8c3a234a284cd111a490a466bd82911af913a670384e88a0b0a8407444cd943a1332247c3c1098d0bde24782f68a0716fc37d44f1935a11f41974447888e3842274c4471c1d126e24d89ae89af22b445589c0899325ac4b089c089570eec25544bd914626ca224c96f089112c633f85da895726d428084248283123c0a044a38b7e209224dc37d142a0dfa24bc90911a112564d4847d07b9124e6da841d1b6d12466fd84f51bf9117e3d98a350f6111263ae87fc888f382c14f8e0c887b11d44d9443b8d2a1a4c1314221844226aa21ac61d11ad06de0db89a88867)) (q (ReplayFast.packedGroup 6 0x1d74454476985a61f022f7c26301aa17bc3b447c185ce0b323dbc143072609923d9c09f04c91ec619e826488bb1404268421f88ba26fa004c96d001107e62fc821f0c2207e4135435f9b7a36fc2498da31b510b7e042879e857713b415140e18576038416f41b186be00e40d847af999a338a3d6c15b0f5500f6066803d0191070e5ec81c317b51eae13286ff006e1ce23b2c76513591da615c87688f5326cc09d8a17081d1e9e6cb8da885b326bc3a589a105b11e9647187948f472f643378bda8f3f047c0fe479d90f21e2a3cac11f07e9002648280088f1f2384467420f8a46083c2af478b8e7e18f23c3c489135107be0f681ef04b11df60f081e304b11de604580ae86e726b43048a5f06e51dde5ec866b17b51dd664682d7191d1dce4b7850713651dc61c880ce8edf358c3728d648edb32343a58c8e8ec3105c3b041038c2207e42fc410196b22d5c080810304c91dae2ed82628ed3098c2ef85da8ecf34dc6a5407580ea18123a8cd4b1ab50ba617482cc843f26b44d887510c22087c30647658eba23fc30642b5856a09923b1cddb091237723b0c415137d1d5e3aa874110c618f2287c50f13651d4e470861d120223423a7cc07183916763bd845e8adf15bc28e450f882a11c420741d58f1207543c8421d935e08741d7859d0a1d1d3627284c68e8f118c15f473d846e27ec11c473b84c618b406b43c589be0f1239cc19f13ea069239bc6f514921bea316c62d0c52098a39ac16504b1145e28b89b28e670a6c13b47318c46187c131472f8aba035a396c3bf077a09621eac87d136a0f5443989b28e57044c394c1310c0d1c8e317890911991c864d787490da91c7e3a0863c8aa71c1c312870089eb13d426f85928a6326a429883dc878b13d429a43c387860f12153c2850aa50a5614a82a7137d1c6e0fa81f304b11c66142807901911c5e16982cc8e2b04bc303471187a60f4412c4705833628040ce46ff837606fc13246eb810a0de2373c29b04fa056c13b45458a8a26ca372c39d107e26ba371ca31007220ec41880c90dbb02144d746db90d221ac13146d990d21b5e3aa863c8dab26bc418855e8da7186438386fc8da318b42e486f48d9f03444ef80ca8d9b04cc20346cb81020332364cd951b551b1e6ca8da686a3362c6b383508d8b350c6aa46c39a3234d2360cd191a5d1afe67a8d088d7b332466f430599923392177c30505dd1aee6178c428d7330bc62446798b223062339cc031831199e6018c1e862f0c5c5fa431f863e2f42332cbb717a116b618f8bca8b532edc5e5459f8b361994622459b8b3216a461845998b22167c60d45918b22166c6024591862e16645fb458f800226b43ab87b30efa1cda18bc34b0b1e2f82031c01b003a000c1c8804101da0c5c031434b863e0d2c5e642bd84de004c1b382bc863f0cdc18f8bb887570ea41d5452f8cd6072c2d644b18c52217c13f85fd0bce12c2295c98f122d14564c787d6856314bc15843978a560e5a16dc52b05b50aee15d867885bf0aec5a382df0b222d7a19bc2bb066e14545a444918cce1242271c4e30ce51ade33386728d6b36cc6e146b39b62370a358cdb31b811abe6d88dc08d5336446d046a39b22367a350cd5f06ad1a7669d8d508d3734f46a746999a76353a34bcd111a4d1a466758d008d1f33b4680468d99da340a345c2f919a9001e62780068d1331440034687984a30ea342cc27187919f65fe8c0e8017002c5f6467b80162faa33ccb47066d0aee33c82bb164119e658e8b348627385418943559c260c4a1a4ce151c310ca67098e18858b0b145ea4303858a2f4a005c2c500162f5a163c30317750b1633c832906aa0d2416382c5170919e61818bbe8cef0c0c5de43139c2e0c4a223ce09088d12466fc84908ce737dc24845cf9bea173a334cdf30b9d138e6e784e28ccf3734271435b9b960d6a29ecdc906b50d666e3835886af35b41ab43539ad60d4a148cd69052214f46ba42918522360217ccc9b05f10d1664c83448683325c1a042ef99260bba003cc61000d0c8e62f832286133174184430598b20c12332cc2d0b53305c2cfcc010b372fcc2cccbdd0b1f2f241a5c31f17690cde5ae82de863f16442c7834b066e2df45ad831e8b1f163c5d44591968a145658e8b3083632ac40d8435f955e06c2189c35f062616647114313862638aa1afc35f0a2a16647104515862638a2271c5151bc6138c6ec45158a2a37b21adc35b1bc2138c6eb435b8a2a37aa1acc3591bbe138c6ea43598a2a37a21abc3570a7a35e21abc2911b090d4e1a9853d1aed0d4e1488d8286a30d4429e8d7286a30a446bf42f986a20d4c17c8ca886a7166c65b43519972330a1a2c34506a20be465343518b3632d21a2ccb919810d061a0834505f232921a2c59b19650d0665c8cbe85df0bbc1a082f919450d062cd8cb085df32e465e400785de001c2d48c6e800f001c63e432386b60c8c2d48c6c8647001c63d430986b20c242d48c6a8613001c63c430586ae0c142d48c68860b001c63b430386060d4c1638b8106890c0e2c78bac85bf0b7c1a8834106462dfa16fc58f175506c618481b10b220c1416f83030b3d198e43585e70d0a176a1d4c3a9135a21444d845578aae26aa027c26f011a013a086c27f02de04bc086465984f2047c101465780021d5c39b407384de01e4039447f8e4a) (q (ReplayFast.packedGroup 6 0xfbc1fa82d707f626cc1da871e8e6f044c30344798146112c23180850a4e127c25a84bb024e1cdc23c89a908fa26b417d89b08e6f044c303471f93621c4e3ac863c8d9b1b643ac843d135911e634185e111961c3446040a388c60214293851b0a42127c25a84a7097612e4051845508f117ee383811705951476421851c8ad321a438f43858eb20e1211bc9ab0476279411b4537935206cc4eb81b488f326c423c812702260f7c3418607110622b41f788af06d2052c39b88cb055a163223cc4790b7e172c09381130c0e220c46083ef07ea274c1b4810b012a1dc223cc821107620c41bc810b0226049c34186071106230446183f513a6025443e82648297172c0798808824f044c053c28503f9028e051847902ca26c4341856906d2042c16b80a704fe16fc2e585c90b8e202413182b9072218f408981270a6d029e05388c30295029e40f82fb135a0ea40b286fb0bc2029c1568145135115a6341889e88f3044c14281fc87bf16fc41c88208297044c303414580961502053c01b02ca0bec37d85e110fa234c4d682ad00561252051c0a30ad2029c38381170595029e05185c904fe171c13185bf0b8a172c31289b10dfa0ab405389b102ca0514037888307de22ca0a2c1150c0d029e05386db08f21c7a053c9b1022e07fc0fe83ef07ea055405383690216028413283910296033c01580e901de05140478761136625bc1ef45698b9209fc2e38263136224bc4d585690e3e18f416b811707dd15a63ac875b0d9a26ca23cc7590eb626cc18d8406870b1d6c20340a38c4a028c34184788147028c389811703f9028e46e88c70bc226ac30c86f9055a24b44d88071014620fc11981550482023c2b483851362207c4538843068626b22b4c265020a04e41c685fb108615a2463c8c7022e181a46ec9a902de231c08b860682970ea442189ad00820cbc0a58343137d234e02a88a691971a0c38385e0919324043e248c780de189437b831b125e26cc4d5810d135224043e248c591c2235a460c07100de2302461c07100de0b2c383870d118305c40d18091115d0b2e14581fc81471a0c4d582cb047e028c10048b9854a26aa17fc90f05fd100e4d5810d1352186420148a7903e0ea442189ad065e228402088a6870b26fc4d8814b028a0e14132881f108626b4020832e916b20ec418837891671c1c341806f04fe0b5c4d5810d102e26a44d985e10b92171c458c263076a1d6431e48af80de09944d8810b0286220c1f848ad824a26aa455c5bf0b9603cc068488380de252c34188831276216c4d9831a91531c242e580f31101229e0828264914b00fc451c2a5059122864d682b313b20cd244fc165022a0fbc4a5889f1276059444189b0913f181c42d89b30635220e4b78882913b216c44dc96f127522462f086fb055a06da441c9b3102e26aa440c70d006e032a43ec5e10df626a415681bf034201bc0da48738e0e1c340cf45038a0616cc15683dc824f049c0b2860680b703a402d80e490cf03ac286808b008215c242fc62f1351215e4da880d0b25108e1c8842310a1074e06480610195072e5ec8bdb0396074c1324855833a025c0cf48539072208a04cc1fd01320802428c0f501ee26fa247c9b509be123a425c06900c207ea3afc16703390e761ce882885d71d7c17589ac909303e419b445d89c2117241fc2ad047520f642585c5103d1dbe41d83a91051100e2e284028ec726a409581bb03651a8636d871e8cef26b447d87bb06e516ce2df85e0892316cc24845b78ede1a821a8c7630ede0d421acc5b306b10a463b782908b3716dc33b42ef8eda0bba1a0c76d068106c62db81b10b3631221a2c76d06891a2e3b6868a860716dc18142c78b6e0b1a18fc1b10b6e0c7a162c5b7058919e62db81b10cf116662db81b10b3116b60d885b70b59167e2db81b10b3d0c5e2db81b1062d0d2e2db81b106950cde2db81b1066d03862db81b101c116462db81b10b22307a33ec00b0cf91ade2d986b689c716cc271435b8b660d6a29ec5b30a791aa63b186a88d471d8c35143538ede0d4a1abc76f1ac20d5a419c7631b1920b63b18d8e85af1d2c16b89ae903703cc01b80d0902f04cc303480f84ca15c416a83f082e3067402481a282db05b40b88258901b1dcc4d8417b936604d411d417982f205ec12c480b848e30da36fc6e10dbe09aa404c0cf13a60332403c10b04c9201648089b2900726bc04284f306ed17565ac85d516ad16f641a85bd10412006421882a8fff0214043855e8ffb20c441047fb81962774067420580fe090c10247f5826a06d216fc4f305bd1fb66718cc519991fae3b1876f1b26336c6678ce319fe343c6908d371a96356c1a98d8f1b361fa46cb8d8d0522355c6a38d331a3a343467d8cc50d791fa62d98daf06be1ad4271853d0eeb111c33484e90fd119ee46d88d4801716dc33d800b03862f12005c30300151d8e6c383d51b1116de5bc812116f516ce2db89ad0b6626cc6ee87630f8d1db63b68775135d1fa670d83128fcf11d422d47e58ba62eca3f0c475080d1f7e01a84630fbb047c0ce47db82ce1f2a3ecccdb19c51226244847711a11f5e41d864083ef122423b88d481f32d6407c8b56839b07dc0e68262817b02f441047d3808e1f2a3e7c9090a651f2e01a80308f9311dc22d47a591b61e923e3c90913511f1647084348f87) (ReplayFast.packedGroup 6 0x237c4b883b092e721ec05680d901be235c467848d080e04dc2ed81210ae525c6381871d0df925ae46c88f511ad1c06381871d0e011596677856519e125a64d6848500960caa4b3c475091a2344471811f07dd258605680df023e0fbc2b9895f91c6233a4aec5c70391254e4a989b2856f176c2aa82b690cf03c44334953890a0fa23b6cc550516314a162c76d058a253c5e742c5858a2f9a4a7cbd917b62f1c5038bc4891b123424389ad11fe26ca40bc6db0ed50f3e0ec83cf102d250e042828503fa1e3650481fa8dc71e3437187908817102c23a8614926f038c082837e821720c441d842302160de21f4c9b30a020fa249ac8590fa7240446d88d68e9b26d41b3874c884b05ac3e942bd86360af20e0c425136906f60e081bd137d24ce430843b1275020e1328555010602be03088f911fa02ba489c8d514962332488cd371b5a352c1a9821891d72ecc3328be317ca070c5e285a891831cfc31e473383ae1cca440cd471a9216c469586c0886b242421a42eb85d626c243ec2c3059120b604281fc8d0b1a146108c148fa3079413b46a9816e1bda323c1170c8d0d5e67787d119e10d061ab86a886130c241a0430386062f9a3b6c2c517d11aa641686a8868b20b46ce42f9868a1db417c8cd690af0d146694787868a3342246c4871366240424689a88a0f141c4d54487890e26b448987868a8321f42a0484d833223aa0c3c193030e23023bcc0210ef11a860cc86a085fb0bf44d946eb935e13cc37547db8e1222023b9c50110ad05ee4d5896f0ee605ea3e9c0b30fa51da61de87688e570564395461f9366140419842bd801a0af230dc045122115762ae861a850f10e414340bb81761f6a004c84d001110264d980fd027a10222f1c67f0bc6187c2ed46658b361992075c08b01d524c613f8258925f25bc2f640e78542039a496c74911b61e22495c6830a69248e4da8527098d24861eb82cc923f25244da47518ea2366a1a9cd5b06a50f9e4da887b07cd247615c85f092371c5c12c45ff92b617fa48cc3c70792096248bc0eb13ae03b2351c57d0b0116de2db86a2893b12744104911816605743e5490b8aa226ca473c34b062e14a40e18bc4893b12dc24e88e713e60184089883b00fe20e4063803506ce20c44d748ef91de26c42d889ae920b20d4412490381d6276407748fd80b2017410048339a8e0a464198d57052123ee41888208a0b012c282473d8e7a26aa47cc06700da0802030c06100d20802479c021003226ac14e855691e3008400f80190aaa1de2477cd3f07263502476c81f108626c23a8c82d1a6e1d441a948eb8afa1d0c31e48e98b4a26b2362ccef143633c21a8c6c506a1239e03f84b7093a0a140fe40e78096039a46ec5c90b8e14b2469c63710e22332463c8e311a9230e4d9841b025a1ea217ec8ff05f9059e0b1816704b1230648080d5119922ce09c8264840707f40328202915f307461948ad89e602141034849965e2122452c2fb147e101244dc037037e069a441c829147e207a42dc2b90c791de61c887788aab09042aa481d880e041c207474b84c610ec2e386f4861703d407b830b072111862e2870c843f118410f473790622082386c847103d13ae0eb84ea8dbf0ea440f461b8c36156236ec83510410bd661486df1855067e13e819e85d70bac17a4403876a226a1fdc6cf063702c40598258850f107421b89b304ca22f41fd4219905a366a091c70b11d217fa051c8310dba108a048c9b308ee103a038c4b9097612d424f8527014601c408b892f124e08640b284630c0e100c09182870636118c38681710346024413285cb1062208218dc1fd0e960b7c043856307dd048e2f089a90636048c4d9885b07ea0fbc08782650dfe00dc0d045fb8b92171c13145cb935e0b5444f440382ca17242e383b51366205c4d54219925e24ac49380a30a4e146c290849f096a129c25d84b90bf608642e388cb135204344d54219882a1c1c13f8263076a08644d987370b9626a43698403055a0c6c40e872904651cde37b86270e6d17ee44185fb114a229c09345fb8bc217ec04287fd135d229e04280870da9220e4d4810d135520fe07289e901cd1ca604785f88b9705bc3944423907620c41be44158b9220fa201c7070806178436985cb0b9226ac15683b50db626cc41488170752110c4d883f51086106c20a842310ce26b21c2c8430bf101c625c84a7014609fc44185c90b8e098c25a849f114a229c4d684bb115a26c445783850eb201c44d98817135522be25c849f014609fc44185c90b8e098c452863c915b09fc13188a7135a01bc1c2863c887b102c23a89b312de18aa1c2c9b1070a1d6421e48a78c7a1d544d848a58b9209fc2e3826305ae1cfc44f474b824e021404389af0e961b5244fc9af0702277c1bd48838146127c25c8883010a1ff4366837c91071ff44d7483f8326061c41f44f1809613c2366c83b1041028e36680a3135e20c441041459352051443ec9ad1352010c23e832f00aa1252434c0410a1920fe38387310ded1dc6341894d12751d6e45289a88e6f205c4d546cd814626bc13f85c90b8e098c36683b50e7e18f43ac89b08e3f010407646cd896a12ec4d9831b022e05943034479822e07f21fdc00304d5028e24f84b50976118c051844b08f2172413f85c704c61cdc03783fb0e821a8436689b087f7)))) (q (q (ReplayFast.packedGroup 6 0x28c2520c9b5057224aa51fc3d5077624aa2f4c1670bd128f62b88a2387ee27d41f8478b8f1607224bcc52d11991dd614780be8b17288c17745139b6a36dc2898439086e162a38ac1590e29039615280e48d6b25e44d545a7886e0fda2a8cdad0b4e1ad46cb8d930aa21dd2352c6a50d4e183a51dc3451b59288e27486ba87db0fcc51183ec850f22fc1434a3999c6289251ac5fb0ff913be08f846909de0fba519c9ab048e30ca518c57d11a928be4188820945b312c1914a2b97c6275a514c8d114ce23320b1c1630c99289667c89de943f02dc3fe4a1d83d207ac12c49f3875220a236ec0390f1116ee2dd86dc90ff281c6db41ff83fe27cc10047cd8a52302233dc87f11a1196633d88d511c60fba2e7c1d70cb113a6294867286af33bc67883570f9a27021acc3590b9e13a250dcccf19c5285e67c89df1a390cf6677833d19e11326264893a879f2f645ed81cb05020f3a50ac1dd1355282e10c8df11415284e69988329423311c1844a0f8a52302460e4a0d8aaa081a505cdad0eeb36f429e877482a305444df4a0990b219ea2cfc59f05dd281e21b843904c9280e42c88ff0cf527ee04580f10a2127e643688c58c4a23124fbc29901d1177e2ef85f3131d1c560f9871493e300042fd49ef816a09ec2f5482b906220aa4adc95b12aa27022d0c7250b42294c37c49ed90da25bc3b846bf8d7a1afa4f5c73f0e2524ae4da894d1255093e614824f18550f862fe83e08beb1c9c2fa49e98c4a1a0c37b49e7811609924f2c9651381278e31286f68cd72f144d485ad0cd51b5e3a188630dad27861ad87748cdf236c46b466b8a521f943f443cf8cd619bc135411382260f3a4e5c80d0a0217b212bcc2904ae30aa303c1130c0d2696096849891cf047c47349978eb21e7245bc033139519a645b88bb1381136633484e889a7134c26c89be904f16e4423882691cf13dc4a483ee8fd326944cb88e68b4f169c3f447eb8b4e34143f546bf9a0a1afa0d8c997134a06c234bcd050d2d14266828508863f265c18f4679932e269433c4599932e26942cc45ad932e16b22cfc997134a167a18bc997134a0c5a1a5c997069503864cb80e08a5326942944591934a265c2c8467d934a19f2005c9a500162ff460844478b4e111a274c5a709d1277e6828d0c93b326945fd49d7934a2fe24eacd051a1d274627b84e10a69273e0e488d6939b1d7431549cb807600c2267c9b5099e28342634321864214324e4c1df03e2178241ac8350b7e20824e3c1150c0d0a5e08f84e107dd03ee14b80fb01d5049609286068eeb169c2718774938b091c609497b92f6270e4a48085135d121e243847711991ae635c8308937b238c46749bb936a252c495497d822e25f24dcc8db10c2233a4dbc59314d217c2459c14301420992035c06b00a622ca4d3c74912451bee08f897c8d8b33643628cda8b4f26c42d389b31c0625fc70245a79c06141c70244f19846169a133c4f11359096e15682670df5093e12789aa84af096c12b82648c6b18d40b089a88e2b045438a49a597de077c5f8480b93563054610880a83bf077c4d549a387ee27e41f945b58aaa16d2028c05104c9268610c8dac8a172384285499f8c5e174239ac16b0e69267635d82ee849730a41258c2a84ef0a740b4827d016a149c13b4205823e08124cdc3c109c21e52102c285040926664cb8b4301f20d2a424c63d04c5043608b810c847b155411e4337932e0cdc4244997963202dc58d4995981230744bc49938f0e339a3cac4630f29264608f89428bab19fc3408262866f0cdc07085d51685248e4d788310a45079e0f38922931f18dc2ed44bd897a298c30a475f806a1d7a4c6c26505aa0fe24c5c0f3130526260298982930f1a0c2f04985861230cc623476d930a17c21c0c11507dd019e1bc806707011936099864c86131db418442ef8eda0bba191c76d06451a263b68688800f1db4003455f935e25342af498594aa17b226dc86d11fe235226ac4d509b606f2151c4db0545260e01b86ce8efb141c49d473384f21cca1f1c3e3136901f608f82790efa01f40fe4981823a106c1fa497d89e607f24bdc4f7129607f243fc8e310fe0f541f7467597b219d45ed4979848e30ca26ec4dd054515b62b6853292eb20c441440bf99de33c405f87b092e7252444e496790421a4c2fd49618b920bea499c9b30fc211d404a841091e7026c1fb48f180fe23c23f0c7e11365219e13c82028fa7022c47945ef848a08fc4df40d993620d344d780d9106210121c5c48d11fe0fa215bc08b120503661a689af106220a41d487fd056e26b406c80db00020e2c43684a10c5e1f4c4b0438b9352012c195848d08fa234c2fd43359062190211bc9ab048204b411b42b3935a0cd44ec82b2856f037c06c89ab135a254c4d489b3095a128426189b1069a26bc05680db000220c43fe8829075218bc1c585fb0b9221ec34982b7135e252449987490bdd0ade4b3840708220cac09b841900820ada2f7c7f30a450e2e1a689af0ffa26c4418882901be12e425684c3071600042fd887b0ee21fcc291874901be03644d589531352130c25c834d135e1ff405b862f000226c4256838b106217ec43d896b0ee2258c2e485c70d0617bc10e88290752190425080ad12e6000c31789b3053a09f413b8169119a233c24688e30822219c1fc497392e6) (q (ReplayFast.packedGroup 6 0x10443fe8975136602ac054813f12d20ea4558413f815625d44d68475153a16fc1c880b7029a20c416b801705a60f94583885b0abe204c043880902920e7c3b083a30506050440d813f160a0992583c54d159e26aa582c2490ef1185e246847508fa185c2fe89a8960712c458081210ae52c062fe876a95ff0a142aa80af0232153257ec49f15f612e451389b1002e00544ba8973135a26cc2ee87c095f7047c2b94aeb95d626d257cc9a908fa012c56342bb87360aea57bca6b119d2abe2cd89a9178e2f3c557405f80b2017c1bd4af5935a210c3ae853295e701b4032837a84bb0a2c0ef825d0ded26962b882650aaa2692098c131138d265619b859b179e28ac4ca4af18d02107a576c1f514dd19a63348db481cb02340724ac380f2029a560c2d50dfd2a2e5a180f90b5928ce1e18ac0943333145454333935a0cb450c8332938b01dc04b853690ab1ce442a8050924b012c45c86df01d123ce4da896f0be11f7e14287de8b3306fc0218530857711a415d452991c6118c26d4517924a249c28b40ff8ae21d8401f829901fe03a20d8c3370b362f3c51585a90a5228cc5ff85990362271435c484d909a098a086c8fb11e60c3c2e2804b021a26ac56182a507522bb41e14aef827a041c196410d91e6171456183a9021a26aa576c08d107d2bae28083fc95d315c4573c2e508212b8e4da894915c52b9653680ae957726cc12185550ae20b9455d40a7823e029a571c6db0a6923ce23e8ae3009626ac15289b112ea20c44108829016e0ea415b88f301fa04a456640fd81d203f41c847b1822e15321a3c3470f612b8e55989b0950726ac29084ff150523ce025847d01fa25d44d8426791e60fba07ec0fd04cd2b8619780fd81fa0caa54dc70f15351956156865495bf17bc4d54031816600c256ec05d15992b6e09a89aa95b30e0c1194ad7887614d256ac5090d312b4e155832695a304a41324acf8aaa0cfc2f74acd82be2b2e37f81b89593109412c4ac7854a1762562c4ff074e0c9a3a1c85d0e852b0e418882885970a2c165410d80960a94086883f011a17721f1c9b50d060f8a057c555015e0992086c1d902192b0612c857b021914fe29f82a513550b6e16d82d885971e341654abf821e038c55d4abd813607ea55dc9b3026a103255cc87b0bf52ade03885dc956b0a941f54ab3908e171440f46ad8c261ab4291416f82ea05ba04ac095013e14da32ac1370caa0b22558c83110512aae4d582a515551cae0f4872a955f070c515409182560242556c12b0371034603f80d085b70b6c17940af80fe02ba555c9ab0a022aa609a8232954f1c1c2ea86f6915f301c4578a10954b0ed43894aa3823a153405083f4856f03c415b4a9f953e26ca550c0e302120cb254fc12b08361ea2536c24114d92a760718109056505be0b7825894db04742a649cf91b621644e746a98b2629b429a40eb81e203aa13ac2750d511c263848a9b8b7e1bda54ccc3306452a5e0e4897894e721e45394a958de62332549c20304c9266659789989523006c00c801d0f552a3e67e86968cf719ec4664a8d8e921e22545c9ad19b2169435f4a89817e0a042b24a8791aa234431982b88fbb0a143ee43498e161bf2189c349062520ae2e2882a950b25bc3b8882110ee21d42fd4a8383be1a0c2624a81804e00a4286484f83e619322b7c9ad109e15ba53fc85719cd1dd63ba856492e720c44b949cd83ea192a151c28d05451dae316876a8227059408947438e861c4a1aac9b312de2732194c32906a916ce34187090b6517de2fb863a94fb03842d44a7b99fa2762190cd290d810806272808504010c7618e832092e725cc4b387590d41275666289d492eb210c4ba4a3397fe301c3338a328f3b1d543ce4a379a72352a3ecc7d9144927561828a2513be169466d86bc924709fc2fd42bd83ea0af242dc831124628dc30946d785061d82344c08b107d155e010808b0aad0e8636b81c8857b26ac15283a080fb0054006807c8027004c00a82bc8327064c0cc885a8bbf21c433f85de8c8f0efc0f0864685f31a2417c4007800e0be2345c6890d15111e003868a8693111c1a44329888e0ca234bc9d50d2d29e64ea8d2293b32754690430386062762162c2c513b10c8e626832293af2f944eb4a5994b226d24fcc8ff13f109de0f88276936f26dc4da456d8ada26b2426c1931099052e2df814a8ef3007c3bc46a183261a8238ac3c90e29096e05b825a897b12f44d942ed85d60bb2178c2eb05e126564ca89aa916701b445946bb806e03cc0df803f0c010bbe35d82ee94ef022c48b45e983e217a253ac831100127de42889f7137d29ce0e488d090d303cc4344a7189ca250a537c0790c95299e142879e8cd319a46db4a6589c2131a531cd4b1a5234da170c2e105992986145827d0ded1cce0ad873294bf05740ac825890ff21fc6da49778466017411d45f592ee17d252ecc330d71265660a899494b734a46994309887625ca0d8c1b10611296626f8367099d1d96421876494af15dc27280829057211c41547b58f7a15ac3da4a5190a21b3a3cfc4e10f3d292e4f582629493246414b4a43936a137c2678a4307dd291e2948666948b210c2b646bb8cf2091c35d4a43822a0d9a518c831105109a613482710465274e5188a288343068c4e981a091d723ac4eb49df99f6277a518c8db0c72) (ReplayFast.packedGroup 6 0x12ec061805b00be12e424f84bb0262084c02d8085050a12ec24f81270402017c25c806d074626c40858405135a0884009808d1355084e4d880850846049c20289ad0442004c04689aa826312ec24f805b07be0a140428099040212e441080a3021601b41c140c3935e158c0438127136220c420289ad13562bb41104075850a20b202dc05b136101ce4d486ff04ca04ac29b4065809a14ca031c5c90b8e0ed432b826280b7016c4d6806305ae017c25c84bb1086258403289a902be01cc2df80b70b8e25d420289af1076118c16a807500c6016c4d684bb00be258403289a900e625d44d782d702be030c03289a900b626b451384bb093e017c03180730b7e02dc4ba8405107626bc0af846305aa04c42a38391101201ec12c84570c3501d64d988b1076a09fc0a38075135a26cc3ae896f091a108430685f3042501d629b82cd026e011401f85e304b2068403a8238859b14c44d54239938a0992109c1030765051e0dd86ff0722037604088088187171c4d4868303661b6429f81470bf6011449840739086207a032c0650a4e16cc02d89ad12c2210c03182d70d06127c2538a2712ea101440f8837105e26bc41d8543016e030c0d586290dfa0a2c38183e5136601cc4a581b30db60dec2f3896d12c610c409b843311ca117c44782eb0b0d030e05b89ad05ae17ec45886d91366118c16a8547072202144044073893e289c23182d50a8e0e44365838280cb149c2d9805b135a2584421806305ae017c24f8a27055a019418d8975080a207c41b882f135e20ec2a180c30e4e1c74526868300e6198c23182d501ba21dc4d985470722021440440dd949a1a0c38e872701ba25ac18840dd927625ac21840c38bf622c436c89b308c60b542a38391010a2022039c653042619dc037c4310abd01964d5805b135a210c25c849f094e12ec0388829011608e403680650845016e03182d70a4e1a0c02f84b9093e129c25d805b135226c406e82cd135e0ba4037805f00f60204039406f88c60e7c39a822104fe01c403789ab0c9a022c4d983f9055a293415b823904ea01b4145870706fa030c0ce43f98d061b4445881990c5e1d2a174c2cd135e289c02f84b909760ba439a89c704410e7e4e689aa87070e4402f807104ca0c6c4c142e980f627344d542cd944e149c031805b135226c42d982d700be12e425384bb129a0b344d984750ffa172405b85c705d2017c03189b1059a26cc16b84b9070625344d589cd010e01ec36a4383844204cc4d542e9881e101c17582e900ea15c41c1836f0daa021c4e689aa870700dc05b871885d3088413f819304c50b364b7877110ee21d42fd873681bb1a0c317847e80e701c4110405b93620b3423e80630d06017c25384bb144e01cc02d89b301ba289c25d805f00c60b34039805b1366057c0988221028d03764d7894d01ba19144d580e3026a26ac23e804b054a08cc56e817a81bb24ec43c887b0bf6207a02dc2d708c2016c13f881f0b92171c55285fa80b70c6c414883b106226bc16a805b01ba088202dc31b009611f402d40dd80f6004c06e8808859b11f4031805f075226c4421884700962a84166871513550b3618d805a84431774564405b80b60a944d5405b81d2016c4d5839102522b32044c9ab054a1a22039c8390b7e2082031c073059a01cc03189ad04420222166c831135d088641d84b9093e20c41bc806700f62ada044c063135a01cc41d805f0972127c418837900ce01ec0388ac880e701cc4104075811201d2039c063135a017c24f8a27044210940398259049a018c4d68221084a017c039825904fe17ec2e385c90d0606cc35089b10ff220a2126c463070101ce05b84b909760e0c03942218b8a02dc03189ad0972127c25d8a27088220a44f989b10442018c4d6830f00be0e0c12c8071011626aa110c2210b8e1724341827f0bf60e0435087f9036508862ee80130c0a01d44d78087129a2a1439089b3027e03cc38f41b392961b6c49d41478706004a09fc46307f1018e0318831080a26c2031c9b10972127c031405f8972127c25384bb0a4e289c09f8147049a017c4d88063935e101441d808506f1017e34189af002e000400a89ad0bba1f0417482cd05c226c44d9896f00be1a9c2b98a230136099439e80f30b9216fc05b85c50bf60e7c4c188770c2e00dc0bf8189008216340d9822100c51cf64d786cd010a0de2353c94b1139157e188893a87cb1a0c13183b508061a9c580405f802a005c2ee87c113661a0c579806700be20ec39e823913520ab43688821073f1a0c00085fb0b8e21dc581424d827e0b4c4d742498ef2092412689be86f71a0c13186db0bce1daa0a3c13f135e021409f84b9093e12ec28d8521144e07fc0a382d3135d051e1bc8af306f6051c1cf8017002a26b42ee82e103fe0f922a2c9a902be11f42cc446d850a10f601b85a287cb0e8c36f83e50aaa26aa1f2c9ad00820f941a18acf13550f96197846d15bd0e8e2df80b7050a026440d8264873f20ec20289b0829b1c7439382e28283151409d89a9026e1daa09fc9b115fa02ac054849f094e12ec28d8521144e25d44d6813f15fa02ac05482d7093e12ec51382d305a22ac44b9846312ea26b441883a9028220c45424141814e266c551808700fe1ffc2c28265124e1fc44088041050e10f4195413f93661f8449984751142))) (q (ReplayFast.packedGroup 6 0x21bc4f54051813e01420dac9a9036a276c0db427183ba1532134c6250891065e43788d480b7016c4d6417b84c61d5442440c990c205ea001c5e500060ad2041c8431461017e2e489ab0cde26d417489b313620a6c01889a90de202dc3798169010626b42e385bf10860e7413e82710c5209a436d83a30a6a02144f781d7076e0a9c06e897b09d6147c292805f06ea0c2c09080c9032e214440b8293026e1022138c9b308c60ee42a580dd0042042c15c83c484d309a44da41ff8db626ea041c5c504fa17ac228866f136a09f42f585c704e2149428f80b7053a0adc17489b308ea0a6c37886cb0db626ec3148535074613dc4e18083059a07fc40e821112051b2e4d984750f9208e42bb84f70ee517ae05b81690bd519be13b89aa85d30ba44da827713550ba617482771355113e1da88f285d326c4378886d11e504fe484813e85b70214174429b8b7e02dc13e80f3130509a636d817b929614d209fc57d0cdd042e2a5857681bf0ae44da4031806226aa019c50709e900c60eb87d113660a6c37880b702d217142df84290066118c1dc80310de21f4416d826101be17242e3888f136a0ae41f140df82d209a2018c9af0a9626cc23b813f04ca037401880ea806705a43e889b305360b6c21485c90b8e037c44789b50de22b8c36d85f1135e02144da89b3026a11dc28389b102f614d42aa84f7103a042c227803285b702dc37340df8fa226cc1dc829b08ee1bc40b48429027e1f444d980df0772118c09a847702d20b6c2df85c5053602dc00f80eb07521b2c2e280b7005a26b44ba89b08d9726bc1ce80dc85b71bfc2b882650fea103408d83f308560b6a214c1bf007e03cc01b84290c0109a64d983b908c611dc102811f113604fc37f89a481bf223c4da87d1136604d423b86f1016e26dc283873304c2171c2e485bf0db62b8c4dd8535135e0e8c27b86cb131602bc09f844f01be186c12c808d04d11cce05b8732911f02dc29386e68fa3223c29380b702d20a843e842bf8bba0afa458c2590786271a447c6f10b8e26d42e483b511e626c2442c2d30ae521764188a8c8b3318d42468a4f0b31175e4d4815d054a01142eb485b936a137c1dd8aea907b26cc28083bb11850d564d988ff06a920b64b786fb14aa17c240cc29106430c846a44815855a0a84239480d85a628ca397c1df0d060b7a311c6230e5d0b6e05482db05e120161dd85768fff207c4418829016e20ec06e457784ca15c42bb47d184f21f423fcc2b907f11fd6152804b03711fc628086288f93118c2a540dd87220374132413f804226cc09a8abf103a14043b9862909ee04fa3e2c9a908ee1fd216fc28505bd1f0608d81bb034107d60f981f50bb91ece0af87c88f1f29944da45078a0e26cc4bf89b08ed729144d6473d848e26aa28ec51d135902460478091136116760c7859c86070c0c5ec82c5058e2ecc5028bda860300e4180455f8836157a314c6291369127e24f89a88e63063c580445d83ba117218bc3171329030e18b80c283330664552450b87820f541dd88050a151ca655a89a88b3316644d442d990ba0b62390cac713510a8e1cd82a28beb24342fa471f934e26ba266c48d122913164da84cd09891c6649c89b488470d3c21142bb851a0aea0edc1db14dd10961878424856b0ad469f437b86f62aba37dc92f13691b5e00e801903951b56011801f03951b4647184488d9713dc4a589c3024d1aa647f89ce8d43216c4d7417187ea05c40d144c986221322344c3110b2519de4cf89b28cc721844dd46578c4a2a9a31ec95112ae2702314c80d0ee629a42f8461795ae26d2302c6a9136917be3988aa68bc713cc1698afa8b3b26cc2fe8b01110a18522c6c2d7144510466dc8def13c110364d9841113fe10322afc4190722157c14686d680131c9c0044587804e0f043a3457785aa288a120c24102ad158e08f84f30f1a1bea15acd4111de0ad20b8c1710f650f7602183dc8abf260c36585708193062c0c480c88a7f03c436544bb85a60fc2203c4071365127e29881b500862b421f2c86d07c911fe47f88dd119911ce37c8a530de911ae142811f0fba28040cd444995ee2342220ca01035d0b0617d82c0847b08f44d54435929214d2217c92104b1108e03d89cc884326cc388840785ca254a1fcc6250f1d0f9647f89128747075c13c8576873f26cc242872d15750e0e46d858086f728ac2e988ea86eb11ac2398850867309ec27281e510590ba60f284e501310b7640a881913810b663a08712859b0e441858ae68567240443687c4856326b423a82e706550abe2d88d14847326cc5748264834f1a0c36940c3932a2842052c2b911c210d2048c843089101d64d982650ae20242038c72901dd017e42184050eaa167431e405b908610ba019c405027100c61d4839c805b0a9415b402985a60fba013c49f0976016c08f802700ea26ba013c05b093e12ec053805b0186266c5138463052e043c02f849f09762a8c03f826500f21cd402f801900e208e402d8a270186118c14b83751336043c08f805f093e12ec2938521005a0c3c0148027135a0b6441e883105ba27cc079854d05620a1444d80e915020294157402d8066047c2318285034e00b4018423980f20962109c9a904ca1bfc049853682732a7444f8139020a0aca100c3390bdd04c604380988187016c02f84b9093e) (q (ReplayFast.packedGroup 6 0x18c4d6801504fe005c2fd87590ad223044d784df031d07460ee8a6c82a726b4195804702a5073e49389ac831f0934110415384b203642174063804a054c1e089b10eba00542e385c9108617ec03183b500020b5c47f818f03be1a0c16f873f135d063e184840311120934110860d0ef610120a9c025078226c400a89bb031e06540d5869310ee0c2420181cf1362210c43b827f0eba10140a985dd11fe18343bf863711ad073e4d4890f0e6217f417f812111161f0c20e846307e9054e4d88693031e065420183c10eba009c0a988ff0e8e06860e881f882a71a4c31b85f310ee0f0401385db042e118c3d98516824f02142728126804b21b401289ad02a61c8c4d44153804a26b41f28025135a23fc43689b1119a136c37781a10c6a26c401289ad10da26ec0a984c109520eec17e89ab054a16241c2415390da26ec01289ad11fe233437789b11276136c29487c109c21d742e28015016e26ac1528715039e14a43e0886d01e603c44e28153135e18a447341cf80e2013401f8045084e09641d480eb04ca054c16888e7135d0686443889c82a7263428f835480e303a41d48070804b18ec4d880250c36073c2f586350dde12842e2886d137602dc2e385fb0c9626c43ac819305ae21b449d84f70fc6012c142811f010a054c0ee89aa82a7081c0a984b5097e12a415d889f0dd605543b7839903420aac2454153850a2a4408f84ef144619644598153091a227c40184b9095a1dbc1cc8ad30341192e52589ae8c7726c401282d90bf5049e0f481268c3721b446788db10da00942f584a1002a26c446788e30bf61d640c982d713b50c2627b863a804b1284025886d002a26c434986370c96123448088cf11c6009443689b10356063c1848637119e238c13f84a1002a186c2f5846b006a09640558a488c370054250818f10da18dc46788e3136206ac184864b11fe123430d83a91461186e13f804b139e0caa012c9af09be246c353861b04fe17ac01289da8c3709fc30d89de923726bc13f886d0c6e233c471891b0cf20b7c01284c1052d246e4368637119e238c13f89b9135e0b7c30d89cf0982130c48d49df84b22464014817d8242176c4d58137054a05f24edc46b006a2922012c0ab04b217ac012846a939f186c12c80a91491192e0d58195031e2a5a250c86d133e26a200ac9cf135e26ec13785c9076a1dc44d58015001a287403c864b094227323a1c7430611039602580e4939f108c4d549cd802a003450e8ac2834306f44fb84670341271e08a815907022b040d0454d814215324e2c7c10721270e2f187df04b122c64db817091031b0c44041338e6a04cc45849bd8e6a22c22cec1ab0d26167449d49bb92de26c24dbc10f07dd00ee1328391007614324d3c0b5053a0ada4d2c26704c91f1e05a886887170e2c3e344419352121409a897f054a012c22043fb8042007c1c883fa92af255c4da411d823a155445643219a2a1b0c19045338de220820e8c1d10a65014e0e189a8805f00bc029850c932b26d427083bb03ba2baa268c4e507fa009c1e584d08d7b28944ef86c50d7925fe4d4804b090a228a4a9c9b305ce254a4bdc10d1351125602584948c0f057c011801f003611dc03943d987b2181a2bac2850ae925ce1da89b4827726cc096841b027507be0f7864d04b125a622082c892af0f2c17049518d1a33143c34939823209c219dc33b040124d62838ad88b0b26bc2c2860f05ae239a265c9a9178a174c48a43fd8996289c1fe4931806a0d9a335c66b0ce51f4e3e989a8925f072446648838c5e24d2424c759109115b64d6875d121e15b216ec2dd1a7d0e164d8875d07091cae4d982e508321032347c3a90ede220c40443d387a61caa346c68d0d1e1b146734927809611f419545a9866e16a21c3c48d1202242440e89ad0dfe1fd21bfc9af01020e1c1cc837e924316fc4218852914726a409a88a28d6b1ad45084915979e28aa489ca2d03ca30fa486c52d0cdd05ee2e385c902f520364d7880d0dd501ae035839102120dda47ec0210046007426f8804841b084410681b890ab21b44cf463b92de24ea0e9c0cb03a62152310c9b30c4229ac31d48eb92122342472c9091451223e6108c3690fb26b466c85a5147121464da81f105c120b65ec8bdb0cda19c44e0481791b6235a3e9c129037606d2021c043037e06e23e8c82d13691cce3e989aa89ff26b4173896883a3074430642e1936a140426242cf859e0b82193c47b064d10fe16c826281cf0f5421f89bc80c323f403080e6864f13fc193448b89160c9a370c9b50d2623ca35cc04d091a1984164467991b61122204c3d511e610222d5c679048e1ae2119c2330476017437f40c9819226d217ac48d10f90b7616e8d408497092c2d582f48d9725044b185928cdf18bc48088cc8c53043c3d245eb91c209a22f2c4f709be14d21eec9a9037e0f722d3c3b510590f8633f887107c114be4da886d0df511e61018170824b138423c411182220492292cbdb17b230a4615824f0dc214ba28fc4df140e13ac215811b04c913ae16a85a6833f099437f8037033d05f60d7817d0591114647989b288130ee44d943b7935205d402287288747103c28385f086eb006400e803710aa260a185c54b02160ba601080dc859b02dc40f429b822e005c50e84e104050a4e27b84e10c0905160a289ac813f) (ReplayFast.packedGroup 6 0x25e2459cd1514f522be5128528899716fc265489d91fe14b446b488d816e02d437b488b91b615f446743eb88b20faa444ca9f04711d464ca89aa8aa3284c2a840499b7a33346d680490ea1221e53f87b291033334024476d8f9a1db242fc7cd148d215e1c681ca8b0f301c2c3404989b60122428cc3f0ccd20e647f88d28f331e64411482782c2056c3844803816a02dc4f140ef811603c407743f792320fda2abc9ab0032155a3a1c8ff0e85114e1ea863508a62332400c8e311a11d0e3a189b28fd7096439a87de8ae7123423a85728fd3238c23185808fcf26ac1528aa88dd715c437547e393563054123858a8fc3138457247b38fda15a23cec247115d1e1e2e987cd187e26ac60a876d983a199e123898486432ffc333429186420a423acc843073913e627e84f9137d1d061d488688de30bac22f4271936611d413840d181e20342228c3d5077211422d0c5c50b411bbe00a86048db31c1c165403b816600ea34ac4630f8107fe0ff89b48ceb23fc57a46318c6e233a303c3a9103d15ce242885f1199141605a8504897f333425f4549809a1522265c83910010c166678304892b26b433a89b0867b118c14b432191020c82050c0a115790c1e3a086d8847b26ac4f3823c82ef05dc31889a8817f02fc4744187830e26c2140c33709962eca11bcbc50ae5012653d85690d8a338a015c049005606ba0c3c187135a1a4c2fd868303be0b7c3ce89ae830f061c34985fb0d0626ac0ef82df088226bc4cb89b2830f171434a86ef0b920ae42df80b713560c1c4d6818710d203cc3b780370ff5061e6948d53030e008c15a8280830f1a542e482b9030e08dc4d942818de230fc3418bff0b8a2d0c16182c5049e28b434a86ef0b920ae41838cdb1356091c60a85bf165e0a043038c07183a261453f867d05a20be44a889ad067a2a3c34c81871366233424680f903be37141fc89b91766364c16f84950e5616dc689899d077637bc3f542378d0626ac0ef8285040a2b9413284f7139608da288c08d00960e4405885108e8f20e44134743891a24244d482a5026a00fc34b4731883a042a389c2b90e45189e30c862711451bae1dc89a2866f0cdc51589d7129e16a234bc96913511a362748a5c8ceb210c0d04673802a261a333ca47130a12e4332c2470b390a864d4804b054206b2331c1c3145515461a285508cb3070c274464b89e6250a1e6c3cd05ce1f820c3c187121918ee4d5871b1555152602585488c530d9c3b4461b936a07d442d461586ce1342100c20106861552100c201159d181e07087e5145517ce256880a8bb726d4293885089a314040ee84d08b571d2441887908b4f210c40f459d982613a22cdc477159916264d58c15048e161e60e8a98874726cc09a861f074503860708a2b13ae253c53e457385862f3c4eb84cb176629f2029c48b0f9a2ecc2e9805286ab12a4256868510160d520bec17d13510c7e161831e8ad333fc4ec452999fe29e228bccff0d2d13be42b868c89b7215c67444c18f0e1a3225fc78719d10c8e61a8322897330d450843038606302a25ac3031819002e181800a858b0b1460544ad858a3032254c2c5001512863f48666892b1fa4339448b8fd2302219bc3370cc9117619b859a81c30384332419f82b6067a18bc3170b5507be0b381ee889f169c4da4435889e26d20d5c1ab0e61005e4808016883b118c4af440b892a26a21ecc16507b1100e21a89b48247256409143fd877611721f8c66313690f963b689b4876b181c4d4437b87fa26d214dc00f05350a1e61f83370b360b14140837b050d0e16246883d04710bfe1ea83f8850f0a1c17f424b979e092c51542ff800e0bfc5164355945a001a184c8e1119d0bfe606880a85eb18bc47242d1935630541238686858703842cd424f93563054123888e8497093c36b867504950a1e0058c0d0d090a065a180f9063d09c64d983b90e5507e627b84e10e31061e4368186831f20e42df882082a71c1c4f440cd8dca0332031c9ad0866270447b860c804b0ea448b4017858612344d481af14020bd200ac5c5004a018c4d680151362005c0c781530b0e26a20a9c9b1002a009403189ad002e171c2e483b502a626bc26f81f904c610ec13f8731080604844458217910a08820fcc7131361054e4dd802500c626b400b89b1002a063c0fc80b71356171c2e483b505021dc427081dd14da20c41388743137600540128063002e26c44d6818f0b8e17242708831042e0b540a9427184ca21a41d4882882a70ed41e089ad0e2620a4131843b075209fc39885fd02420fc421b81070816054a10bc9bb002a00940318017136226b40c789ab03f2171c2e483b50ee213840ee88110c26021c05341f98b92171c1da89b11356005c0128063135a00544dd890103f2085c110827f0331085e23183b507820004131843b0e6217f42ce84030612048430a88850ae60fd44d782d1050e253400c855504e107e623183c1004e1f9c39a80d908b9066638985fa831f17242ee81991245005e16b80250782018c4d680151362171c2e483b5002e00043ac8569118226bc26f818e802f018c4d68025002e26a400a85fb04fe17742c340178b8e17241da80251362005c0d586930e620c24090888d07820b5c23183ee802f009400a8063135a005c2fd80010441005e4d885c70b920ed416b80250782))))) (q (q (q (ReplayFast.packedGroup 6 0x186413a851c812b05bc2808135054a11dc4d889ad10861d7440f826910521dec04a851d0fce08ec026820d11fa08ca04ac9ad10861d741db872904b2013413f8095084d040e4da89ab054a26bc01583c10bb601d426f87071362216c26781df135a210c3ae862505b21bf4026810307d509d632e86fc835716a41894095912605ea03ac625136626d401589ab00ea0dfc04a808b005a02cc31d4095809626cc23b81350782140440e82a50b3501d601589b5135e26ac2118095069a05bc4d889ad124226b4421839d136611dc1e0861f083604d4280881d054a0b341c68075007e06fc0dc4095936a26ac4d9802b135e0f042ed885b03be137c3848707099e09d423b83e90a0204d4287861f103a1bf4175851b0a4226c44d68843082e106c09a847708b2040c04a838d07320a52081c65d035503ae3168d330b6e190c1c0402b805617144d88847103d00ae2f589ab054a26d44d98501026a26bc081834d07761894470818f0912187c40e841b0056022c1c980eb0ede0e32015c9b5136626ac2808135077618944708489103a187c20d8391135e040c1a68571007e00ac38a831a805714343b789b1135e26d44d5818f005626cc1dd862511c2122430f8571007e106c2808135103a0e4428683a7074a157a015c9b30776189447084890c3e15c42808135103a106c1c882a5135a210c200839d059a00ac3fd4393816618ea1c6c01901b90c7e0e1831e87031abc1a98a0a820726cc3a84071935a26bc308810300e20f6c1c089af01020e4c24d4381809a182c1d9828f04ca0e342e5436586ca0d841c046798d66086433ac4931b450d7e419853d1b2e0d7a327cd970c9d198666c89ad0b4a1a42328c6c71b750d161a28dae84330864358464f843236ba321cd391a9918b669b869c8c4719f434344a989521a12005c00b0d09181633e86848bff37bc35b44e39bde138a26ccdef09b117be6f886b68b5f37c427145a99be21362112c81f044a20822ccc3a9055a16ba20fc087083d06d6302895880cb06d403242639092098a08ec01b023916562ee83f888a30f04228433b88c62002100c33b040106ae3e789ac832b06540d54591866e1642151c51b05450f361e689b289430cdc25043d983d20f62245c5c90c450cde19b848a8aa309f43d64545875203aa12fc02b01e61d6c12f86ce83b7076c406445b850a047c03f83d088531c2c46f85fe87b703cc01f807087a307742708a0c876b26cc2428888871f239c2e54147828e0a940b0862f0a320e2c01f80dc8717046c2eb841b0976096218fc31f14550e1e284869a86ff26cc1e8895286e7331443e42d98cea26b2134c3db0d72183206bc15f054a10a202dc0d700b60e0c064818f110618bc1ea886310ca26cc51485fb0cbe20844868473106220ec13e80b5135e26ac09a85010a7e0e1a02dc05b1106035a02dc9b11566016c21282bd13560a9402d804b136604d423b89b50d06252c29a89590c8621ac2cd85fb01161b7c41f405b81ae26c44d682690b92171c02d813e84d326c44d68843103d064631185ee831b149c37340d793562f1c00581c31aa626c407c82a501ae26ac15289b102be09a40af89ab054a26c41da86a7136a108c1b985450fa6109457c840b0bba08841eb8367059e09941c88081031a0b642d386a8831b073c0c7882108fa057c418883b031a116c290851b03220e3a1b9c9b1076a0b644d685a70d5109a64d7883112ea2acc4d6804b0fa62be41bf40d79b8a236c064818f165e11745e78a2b095a1a1406b8441009626cc6d18a030d4e282433c826905b2336c6f880170b322ecc0e4895d02522acc40f85a9145e0ad45a183a90f9a3454694883f09e223a4047808b05f225445788c150a12165418b8699110e331469b8ccd1a961f642a840d7854a26b442189750b4e280c4d789d31366108c24681350d2e1984022871106e6035c31b86390715035e44585c901ae1e04412437f88fa208441480b7075203942ee80fc839f171405b82b683230e941bf80a9039d06360c8818d018d0ed60af89ab136226cc09a844108ee0ed43ad89ad1086032428083cb103a1ffa29bc03501a110864e083b1105e20a207ec3a9108603f21c5c75704c50af602589ab054a26cc1c589ab026a0af21c5c421135626cc1c581350a0212140ac81f31245019629b81b7091a01921c5c9b30e22254c12c405b8c5a193c328805a812b1d6c04a826486e726b41b9860b05d60e2a3e2ca5f0fe90a560af8295037a1f12168c00b05a125de5978a8a88cb1054232487d999a21f2232c9e30b8e2272151c4650545162e609858a913b1894470889c92d318bc2d0454f90c6153a3ecca030eea1f622d5c8db0b55159631789091451125e317849689ab33644d68a7f09a9071e0118021017d07160e281c70ac9257e00c801b017d25664d985930772141c40e44d58b4a29ea064c9b50d0603221c7c9af037a135437f8081071e0df2091c83702451d963b289ac8b4f171c2d3494f905e20a2493c5fb14e91986026848d0cc21a5a491c9771595246e52386668aa30d4c68e83410aa1245e35e8d1c8cc72f3c331490d82b6058423946e783e202d4373476d88460882315c68313690bf660a876d135508564d9875d11fe18ac10a82fc8d4f1a0c35348f78c4a11ca474c7cd0b1108be11789e491cf050c51148e591fe) (ReplayFast.packedGroup 6 0x2cc05b86df0d9a0bec15e806714be022434183b50066033a032c0130096024434180650d9a17242e382b901de024402d8683135e0f1400989b3090a23f4081815d0579040e081802d1355040e398862f00e503be2f88507135627ec1da40db81221a0c355859280cf12144d782d305ce13fc32280db09ea019c51e40658026024434189b3135e016c03289b3135e016c47e80dd003e26cc00983b50a0226aa032c0d7076a141c27a8065019d035e00f82e8819f012c4d984850d060ed42bb850700461d8c2f880d70c5e21e443d85fb1029019618589f50306061429f85a30ae201ec25d8a5e8027024434189b10056016c4d989af135a004c032847702be118c3e480ef0032007401b81bf007e067c4398503019d01964d889ad108626bc048839d0d0626cc02d82cd00ca03cc3ed88a5019d019604889ad00e20192077c9b11086016c16689af073a1a0c03887c908c611dc18580dd09ee2b6c0da40cf935a1aec3df803f01e606fc42182cd073a260c404827d00f6033c4d582a50e861464304862f04e9033e0b0802914be29842f28001157101c645289b080cb016c4d789b3135a26c4421839d059a03f42b8868300e21234238848300ca058419d830b085613b4273818102fe2942032c4f3136626c434189ad00e227f4246884301fa0c2c2bb88e30676231c0ab81bb14e618bc13789ab054a0e2c032864d05d6082c09d4071908603f40678843136605844b08071078a107418540cf936615c406780ee81fb007c01087fe81df0c2c2bb88e3004601cc31788ea819f13d44d585070661004e4d980a50056016c4d789b311fa004c00c801b0aa226c44d68843135e02441ce8013059a03cc3ed86bb0f7e00fc0df803700b6137c34189b301de12344fe860d114a1d544c180cf00f600a444885c90b8e03f2077c9b1135a210c4d78091073a004c16680f30fb600fc0df868301de004c01f80f3006e26c404889ad10860b3402d89af09be0e744d98983019e01ec4b080710e4600a445189aa81fb0ae449740ef904e140a014ca5f030605fc0144013936226b445289b31362016c0488013091a26b442182cd135e137c1ce830b11c60cec0fb863900e1004e4d68843135e26cc47e87ff135a26cc47e84df051e007c09581570236106c2b084bb081e0bac28384af0bf2125404789090026297c1094091935e02444d98485136a03bc0df89ab026a0dfc21187c481df02444d989b5135614041bf8715076a0c6c01640d78dfe2ab41324091812226cc4da80a58056057c23189ad1362210c0528037037e18fa052c05b135e1f2447e87fe8123016c4d789b1135626d42118715135a248442189b311fa137c1ce82cd028e024407980370ff5024647e84df0616037447188eb071500ae0158ab3136101d6218868880e3150c15c40518b4e258415c402b80561a0c4d889af00a201c405289ab00ea02d415282b302e611f4150804b08fa1c842bf8423002a177407e881e80eb1a0c152804b08fa26c420a807502be232c36f8721107e022c048808d01ad039639080d78bba051203ac5c700e90296028802b00e226ac38389b10d06114423e804b1366189c152888d056e1cac09a8acc80e300ac4d689f9136226b442182cd099626bc1ce80710032007c01080dc80e300ac4d889ad099601440388843059a26ac15289af0b4e25844d98477026a035c052825e81af26cc23b8683136211442b882b9074502562d3881f00eb00542274071935a00ac4fc802b135626b44d78051136626c442182cd09960e7402d868308a201c41e2846301ae0c2a038c683082a054c2e382b880a300ac34187070bd61894470880313660c2446884890a720f5443d85fb02a622e42a9865f135604d4038804b056e249436f897f0e5606bc072805080e31894470802b061221ec29c85fb13620bec4d6405182da0144173840c805726c45598071009626ac152802b0116073c41f83a9103d00ae4da802b135601d40818681012a05d40c680ee812b040c34081df012a26bc4da802b00e226ac03a83c109be133c54181e706f6146c27d80ef054a012c23e840b059208b441f83a5037903be46480ef10de23dc32e8190820726d44d5802b00ea040c0ba870701de06344f14103935e1c1c4da802b135601d41e084df099e149c08180ef0bc1040e01589b507820254038847d135e26ac211804b054a17642ee840b035a137c267852700ea040c09c81bf04c905d64da89af069a00ac03889ab054a012c23e85d90ed903be46e88c8812b057c0154071935e26d403a89b1135a26ac0388423069a08cc2d3889c80e3025407889ad135e26d426f802b135626c4152884300ea1d740ba82d3059a03bc022871b06f6141c1ce807082eb26bc04a8081135a26d426f89b10b4e210c03a88b51046172444e4095935a00ac4da89ab00b626bc26f83c1099e26c42d38521054a108c04a884300ea05d40ed423384da1c5412c41db935a26d426f83c1099e149c4d8875d05b223fc222889d0206113402685c90ed6077c29881ad11ee0dec0df86550a0e0994275862082eb26bc0ba8455088605bc1698717113e099c08282ed04ca0e4417b803f075a02140ed88b50732208c1d580b70a1908360e1891482071c1c2324095936201d44da805b00560f044d787071356176c2118103069a02540ef871b076e)) (q (ReplayFast.packedGroup 6 0x294177416190c20e0a0aec1c30641056619b8c1c828b1afc0a2415790660abc0a24147935e0b8c0a3415590ca18c20a8c09f01aa04a20a3c95b0c1d051636188188287296c321413d92f626b209dc46707de0fd4087842d04c904e62b882651542288a076c27902b6069202cc84b01da017402c81fa825f0eec33b412b8b7e28ba067c887019e29ea094c52d0ba100be020802f065d046e1e0833d1336043c231811f09c207940b4827908f1041e25589b4820729ec3d981c712be095c4c240ef93560a740eb801f00421ccc4ff823c81d7238c2c040db8c5e236447a88d0819f2ffc0e3895f038a095c1e7868c814b071c0e283ce812b2a64332832281230dcc68e40659b7a0192047cd99068901ee4d5807b12361f9425040898926242a040c2d502e101ee33389aa80e311741404067896a202a032c2190821016e4da886d0fa1015e26c83128093371429e4043982a17cc125888e806716e4429402d8b86207a015c40119b5004e6a087668007004c001802b1362020c001402b935a043200bc5df0439004e4d880031056000c0098017135600b405b8a2e802f000c4d680831361004e0018013136a0f8c1f388791469004e4d8805b0006004c4d5802b00960a9404f8975146228bc1d485c90b8e02dc46e895d0bf621a42ea8a970ba21074246801702fa04a41328aa115de0fb2015c9ad107200a604f89268027000c4d98a3f13560a9409a8501002612141bf883d080e08e42888a5f0085004e4d88003010626b2001c9b10006004c22883c10c55004e4d88ab3000626c400980a507920f1c18d802b005200b44d5402b80562ecc1638b4301c212b4254805b000626c400980a5078e0f2418d80f90776368c1ea81c31a2a26bc6c989ab0846246452f80450f9600d43378bc70bae29f405f87cd09e200cc0c78d531a523314597868b0b2223a426085090092007443f82b50d3216dc35780571b8a00542f783130b5214f46de89a106a61d9c4408a7b10a2264c54a88ff19b5015e410883b054d01262eb82a50dfe00ec192849e8067004c014c0331361000e4d88ab3135600ac02d8057002626c40018463084a00a4152804b0116073c36f883e805300a403380a48053015c015800302be016c34a89ab0a22109423e8463054a012c00989af13622b343d58265025e0a0c14686bb04420afc19f834305a6029426f83670a420fdc0a8889e800700ac5d982c71686038425684a91356015c69482a5009603e44d7805b0026070c68a8d931362371460a85f3014a137c38a80710006007401182d511fa019443f82b51446368c1b38143027a041c6a9818f04da2cbc66283370b121a2c26085090d3216dc3578029002a23742f7899f06262f1c2d48317009100a641088ed0d9a181c1bb883f065a021c047848d15e2234c54b852d04c61e0c0cb4003935626bc4d88013014a108c02d84df0056015c15286ff031e000c05b88dd133e00a403d849f04ca0e4418e86ba800726bc015801300ae26ac37f89b1014a1c54152804b010234540158bb31686038416385f3038603e44d7805b00ae26c40c78b2f066e26642c484ad09520be40ad8c3f05fa13bc2848821002605842248cc5110233343c288e3121a05640ae8d53182a37144d58d291b26137c211836714be00041698a2304ce22d41c880890d0619fc3408095000502264d8882108921e1446c8c3f031e2cbc6a98dc50096070c37b87030112000c4cf865d10e21cec20f8091103d0206410807b04ca0e443d586bb051609f4040831d06320c54059831b06ce1c5a040c531133e18bc2f0887110de112423986810f0a0252024c0490a7901c626f82a5010200b40e7807080f71f4c03d87c0814b26d4341857e812b197439d4091811e1662001cbc708820bbc6d189d51a3a000a044c821106e20bc436881f108a1322001c62d0b6e34cc321835313421acc07585ef1b6e0c4c45f85a900060d7a03dc62f0da100a60b08a5f00521074169898b134901c6059831b10420d9c16988b480cf26bc26f802100ca271c1b34065935e0b541c7405780ca004c4d889ad11fe1d7402b896f10da085424a40578056004c4d889af00b626d44d58715084600cc0af89c2806726b43ae884311fe183416c80570065019600989b1135a210c03289610129019603280a51369019600989b1135a1d7442188ff0c1a0b640198057935a169c47f88430c720724296858f032d00ce23f84490efe1e62009c9b1156626cc4d8801307aa0eec51083bf077a26d418d86830a6a0f944a389411356141c4b6813500661214220802d0c0618bc172896b0dfe1fd40ad897106220ec44a740339366004c1ea83b9135604d44d68723006601c400983d5136626b44d88057090e07dc31b82fb080a1e0c0bd4057935e26cc00983bb077226c44d6884301fa0f54391839d135604d415283e50a0e0efc1de831b1442180c34b82eb009a0114305872d00f6023449a8057101224dc11a849b01ee09940aa87bd051e0bc429d82f3072e0e52019c2a5037e00fc3a18453036d004e0c7802b002600cc4d9848501221a0c03280b7016a019c009806501660af2033c0670162004c4d9848501221a0c4d8816114be2234173864501b5019e548828b04b6261c1ee4065806626bc35d8285131100ce0c789af00b6004c02589b301221a0c4d880650162) (q (ReplayFast.packedGroup 6 0x26c213acad5054109ce1c38a370b6e0d4c35789a1037a084c130426d8e0e0f8413941ed9a6620cc32786790d820d440f6823504da0c4a139c9c913e21c6a130c5a90625014602887228497002c0018bc501f22d0c61f80c30dae116c0e54239816e16fc404421d85ee232a0f8c351050107be662826e833f238c470875e82f323240b1c8dd145d04de3d3821504be0a0a06bc0d7130902d64d98da5092602d206bc0f90941015e6a98691110e067c3b38056816b354c1c38a3700ad00ae518874101ad001e0038d5309de2b542db86af037a0c4c2d4821313420d4c3b3802b110d015e2db828e801702d4341800b135e253400189a900ae02d4341800b135e25344d580f5001626bc4d689751361015e42a8a31066a1ff44d983a90b92171c51f82b90e262a543be89ad091a015c4d540f593622acc4d3845110621ff441486ef075226cc3e384750ee6059a05ac0031352058c31789b5001626bc41880b5135605e40f789b3077614044d88ab3104228c44d386ed07521f1c2b881670f521234240846f026e23442a4850d01ee03d426987a483df000c4d48163001626bc33788dd145d05e600589af135a25d44d84163936a09dc4d540d78c3a2384285875303e2234202fc5710b19016e4d787a3105a255410e4057934e08e2005c9b102f2016c005401388c6047c4588794801705e44d8800b01f21a0c6628003135226cc6d2801304fa26cc0bc89b100161a0c05a805f0812207c42189ad08ea063c366898b01ae26ac138816704ca1fc43e4401381b618bc0b8849303de2f142308b43046e0b2416189a90be61a2c60a89ab031e2cbc0b08d930d0605c46a985c90b8e290415c87f90e2634542f885811766336c4b688df04ce264c260801311be354c5e289a9105e1dfc4168cf1062e058a009c82910821fcc4168d411a520c5c56a88810b6e004c02b41ef903e208441b87010761058e53d87af02c505e60058003135205e442a8277135505e64d8800b08c202d400189a9136609f426f83bb031e26ac13b829d0846058447e817914460b4c0f780350d9e00b41c888e3107a125c4d642398f8e059a0f8c48d02cd058e0d68a1702c505e620d898b006615142b84167918608e20b1c143052900ce4c587fe805b03cc078810a801726c45598003135226c4019816303a6336c317844911c602d42f5827d031e0c444d5899f07aa26d426f816704e60dd446e88210efe1d9400589b509be09f401688fd0a8e269c4c582648017368c6788d29178a2cbc005820d1b262ecc6628d531686269c07c887f031a1a2c60a82670d2205e44c9824a83a7267c46e88210c5e11243c285a70ab223920bccbc5062e072c16a829682cf26d40f880b5098e0d341a785e882c726d429389ab03e2123c1a7834d02f227ba019c9b5135607c405a8003135226cc17e8501031e18bc26f885b077609d41a6834f04c2058c0f7898b006a0fec05c810b006615da05cc9b3077618bc28082f514520e144d640339186238c47589ac805b211c019827d136a07c442d816311fa1f5c016881f069a0d3c05c83670b82059c01a852d0fd2074a0acc071178a26a42d68158862324045044309908620c441442fd936a0f2c2ed42f78b8e172415c42f3968608dc5e289a9151605660ac87e5141d0bc60388237165e1d1c5a142ed85ce0882136c5a904da08ca170c3c30e6a0442140c64f05020b82175ca17057a2672170c20b0d6608ec170831285d30f3c2cf42e189b208cc6dc8651011302246c9400b841a002a16cc30300150b2625a800a841b083425a423d847a12d215fc85f0cce167425c42bd838e257c12b42b583ca219a024c35300910abe42285f4853f0a7c45d83ec85431d9c14a404986820122146c9ad108615b210cc2190c9e0a32125c7af04950a3e3578353051d0a562db805786a6015a147c9a1051b06f410982838b520c4a140cda303da124c032427587760b82125c8af035e06ac2db8d150d5e16c4125425b833e2b544408d3f1a8223bc42b82fc8093096c024426f860a245a024cd93009109b66dc86750ca1015e4d0821900ad01263278679037a012418941b79b2609b202bc1b70426015a136c64f0cf206f419480498b52084c02484931b461e9a134c1130c29099e22e816d095a202c60a834b02b223a42928a98835722bc50b81ad028606aa131c1b503b60ca212fcdb9046506b669481ac835716dc1a981aa84b728ec35981bd062616a4044821284971d9c0de835304960c4a029cbff00a506ae4d08219042a084c0d5424b9342084c2d4420d88ba0834038423d846e0b0c331423b9b7e138a11acdbf0b5d01266df8048846736fc1ad422d9b7a138a10acdbd0b5d084e6de8048841736646d441ed9b2e1b220f3cccf09b5076e6e28358837b37142f741b79b8a17fa0dacdc5092106be547862c835b145c316419f8a1218b20ccca8f0d31065e28b869883232a3c34d418d866e13c20c2c7cd09e1039635e852880f703944d6405380a601ea07ec01901f90576029815c805f00bc4d6418391ba066208ec023023903ae23180ea8087010c4d540d78032035a0bfc6590cd5058e0f6816280a705b4029417d85f219820bdc93d12c624ea0bac843103d05ce2dd85bd0d4501a64d5808b120601a41c441718d9626d2077c01901dd004e3f98d29002505b618f8070814b) (ReplayFast.packedGroup 6 0x98c6dc87a7106634a4699405b982a03e40058003178a30fc17781cb03ba155a019c285023e02144c583d080530f5409740179362000c4d4862f005226bc41880170016000c4d48033055e10a404f84730bf6237433f896b032a1bf44b882e30d4901363bb805a80670f0401489af0016000c4d489b30a0200cc23a827112d228bc55880b7075221a422d8166806700a44d78975135900a600189a90c5e00a2016c2a9064d00a62118029084a0f5c00b800b000626a40c784730b4202dc2e385c90066005403784df08c601342908063075221a401681df0baa00043b68735137a093408882d501ba09941ae82b704460dea016c00b002e11cc05b80031352168443484df0dfa1b4c145802d000222142fd812110e20652016c46309be108c21283d705461db439a871b049a045408882d50856068c0ce80dd04ca053c062802c80c7002c014842508460f5c00b84730066000c4d485c70b9201bc26f80630cfe1754000876d049a0b5c0c14063801600a400b847300661bf4145800b000626a400b86d30846171c2e4806f09be018c13f8217024221c40ca406388c6137c211842507ae17ec07e80010eda1cd412681150101013652c8a4304fe0a0a019c029084a09a44d9402d87320da412440298016000c4d48029135a210c3ae845f051a005c0c784730b4e01bc1e0846300c6002c00189a900520a344d685a700de118c26f83c1002e11cc00a80b7031e210c3ae845f0f7e1474026856f11fa1f24016850d014a077c42d87ff00661a3c01b860106c206241f740a58016000c4d48029031e26b4421828d0b4e01bc47e83c10f92005c23980b70dfa0a2c019406380c619fc414877b0305018e23980b7135a26a4421875d08be1ee415786fd12e20a2c3858063131625944d6890f01fa068428f85f68053118c26f801713661404005818f135a169c01484730b9202dc1e58843000626a41ce813f0616052c45486fd03be131442d845708b20d9414a4029801611cc2e489b3079626b4421800313521a0c1a486fd12e20e7407e88a909be118c2b8810b060e1b6c0d980290e9501be258843e8053179c0bd814112da10cc3784017936200a400b89af106201bc00189a90e4e1c745268463013e10a4518882110821ba446e85fb12d617f44c7814d1382051c117895b02421ab434f82d7053d024644386c514f500a60378003110626a200bc9b11a5207cc1e08017084601bc00189a90e4a0ab4014842508c624044f68a31013e28bc0ba83a90bf602dc0e788dd0bfa21a428f84bc8053005c212842300de002c00189a90e4e1c7452680291b4608240ba4029802e354c0f98d930016000c4d48725168608dc61f8d15178a019c5168a4d031e2cbc54582c306aa03e460a82f30d6a13bc2128cc504b616dc44082a3055a05f403787270e3a082408e876706a6268433c80a5002e354c0f98d930016000c4d48725168608dc61f8d15178a019c5168a4d031e2cbc54582c306aa03e460a82f30d6a13bc2128cc504b616dc440811d0ece0d4c4d086790e3a1c9c03782091202118c1e088430eba024401487b5176611640f68513006e1f720f6c215062616a412f87a7106634cc13782ef0dae0a1408f8085067a0b541e840a599b61ebc0528b2f1aa603e40058003178a26a461f8db51b6e22f421b88bf08720f3c5448a1703da1afc1778bb311922374142811f010a20841e886e508d9029610a83130b52097c3d388331a66285c0528cef176609b4142811f040222b208ec1f3031e0f0469f8d41050a07744cd8085067a04743db836908d9082634180150ce621b4385822512d613220fac7ed032d07ce00189a9110601ba0e0c831104105f6290847b158905d60e0834d06ce1cd442741338f5e029200bc0171361024648780910b921572048c8c511ba21bc32b402988c6137c1e084cf14862964476836106ba0b540f981650222052c3ff4017935a000c4d4884300de1d7422f87bb0f7214742b587270e3a005c0058003135201bc694871d0e4e26b4487851d0ca6210c3ae845f0f721eec0998d930c922f6c1468bc505a230fc3928b43046e019c516817d182a293407c81751aa625d449085a71a2a2cbc2968a8b05e6232446b86b51766237c66284d505de0b7412d8767012228642db835303d9005e4d788310052256c00b417580de26b400a82fa8267216409184d704f901be4d889b30796140400189a90e4a0ab4037847502ea063c03789b3000626a45268133084a08240e0836708b2213a0bac9af146228bc1d480b7039e08e2099c42300de26cc013842502ea0d34261813282eb14042ad81f502e904ce0998366847321a40b34209884610944d983cb0a02255c0f981f50e360d9c176842f059e0f34267893306e20db41c8820906d608e43bc825d087a09920e0c85b0c3605d63b4871a80df26b442189b3079605d44ba818f135e137c14782cd073a01bc22b8459088a213c14a830a80df000c4d489ad11da1ba403789b30a02070214ac8b706cd0a3e4d68975135e13444d9406f8b4e1c9c38e8a4d080a258415c8837105e25ac0374175935a000c4d48909149a205c43288630bf605d2141c2d70305098610a825f04c104de4d98da5092604da140c9b50d061054140843483ff26d4341841503fe0a062e388ca814b285c052891684fb08bc3e1415782ae)))) (q (q (ReplayFast.packedGroup 6 0xb5c3a2873f04d60f3c2cb80d501da17b44b18a31119e237c1d840ed936610641ea83f311c62a1c1ff848d135a1cac4d540dd838626a400289b501a62f6c5ec866d0ce2251449f83b11461035e08f800b0c9626aa05ec005136a01f40e181611351001603e80d3038626a42e9827917b62f6433887a30daa035c4d6883101ba24b43a488db00721e440b9800501a620c403e80dd0e92070c4d4838310ca218c4968bdb17b219b433887770f46241c4d883af1462208442081cd01d900165148633060228c405e856701a2089c28a81cb068e00143ea40ed8c7a1fba06ec0ed00fa070c4d4800b03ca1e8c16f811f0eee034c41880f505ae037207ac90109c218bc33d40ed93660eec27081c313521b5c005827903ca1e7c03f857114460b5c3d182df0eee034c41880dd84f207943cf80870c260ebc4d840d781a60c244d8407d81a601f44d68309136101f603e89b504ee26aa03ec1c31352174c0b4800b01a609e436a86d71356075c06b84f7129202bc01087df158601f206bc9ab01a620c429980f480fb0f0c0094067810a002c13c85e309e6019c03e87ea81a726bc042800b04f2158c4d540c59366121439540b995c20e4205ac03910b900f61be803d11f2201a052c88114f60af452e405197fe26ac1238050813b26bc3ba80bf1022083c30984f70261018e42f8062812f09ec0cf40939356091c60a8bff05860b14127809c80ef024c03b81fa8103025c040409d81c2161a04dc037037e03b2040c09d03f501be07b839901a5019e0f0897c80c72a6439e405b821a2f1202bc4630fb901465d980d6809b178c3f5404989c22732021c635152226a2019c09b0a9900ae4cd810f067900a618d898a800f001c4d54017998a1afa003c9b10016001c00b88310852000c5e289a912d22d0c11e823701f230fc2d880331b2600a468980430092063c517808314622cbc05b85c70b92336c422884115160a1c0a8804d1366369441e81850a02124c516802b0016005c0038083000626a44b4818f165e0a1c61f8bc5168608f45458237005220c45188845085221040268185145a25440198043145e171c2e4815119b601246898d930b6203e4028800b145e073c15680031352172436985d50e7e1a8440988f080a32ecc0618887016a07bc1778c14805700ac05f8bb3018634a402b4049800e002c00b88310852000c4d480db145e28c42e385c910820122021c00712ea26b2014c0031352005c0038029133e23745174029808626b401984df0016000c4d480170052001c4b489b3107a063c5178a31016e0ea443488fd00c603740e780fb07360e641b782a90ec2288a024c62f0d060ae44b884310ee1010e4ba80068067001c00b8003135218bc1c1854f10ca17ec0e04007936234544d7800b000626a400b8969168603e431780db187e01446a9818f165e0a1c003899f0ea6220c157844903a623745d98d9311be336c2398821182a099c156871d105e1dfc0ac895105ba19a46628cf10d6a264c44087af0322285c0d585b70286368c1a9850111fa086402d8144800f002c00189a9178a005c4b48b431a2a01440c78b2f050e01bc6a989af047a03e431780db187e26cc6d28501092601246c988fd000e2ecc0c6824b145a13bc021818f165e26cc68a805100de26bc6a9804911fa02dc019404388e62084156871d0e4e20dc02d82dd03ce019c68a85a5008606aa033ccdb110e07bc1394043998a0c12003cd1500a2354c00b800b031e2cbc037800313522f144b48b43046e2a2c0248d931366124c6d282c9047a0b0c31780db187e2384021878711a228b44838007031e2cbc03789b31a2a01444d78d53009223f405b8032800f11cc410871d106e0b746948006809326cc2808da50016000c4d48017005225a41438bc5168608dc07c862f01b630fc1c185651452048c2a7886519b6123448385fb0e5611cc60a8067055a1c7432d8159145a0b7469486b512a22b544438767009220cc69981ef00b62ecc245865680df002c00189a9002e25a40c78b2f050e354c0288d15135e2f145a1823d01f230fc4d68cd90b4a10042b281d30d222ecc6c989b31b4a23f40c68493049628b453f81ab198a1eba031c4df136620f405c880480a3018c68a89af0016000c5e289a9002e25a45a1823d01f218bc06d8c3f0d0605842d98855094e25c46c98b2f13663694143849300de2ecc47e818d049628b42778d5300a2336c44380810016000c4d485b3002e058442a89b3135e23f405b803281031784239870b055a1c9c16e805b070e07bc2db81430d5e0d4c4d08213036a0c4c0ed8db90f4e20cc6948d3280df08741fc40639362002c00189a9002e34544b48b43046e03e431780db178a30fc6a9818f165e0a1c0318d2900de000c4d4801700c618bc2e385c90252041c4d9406f88e620844768c1500ce1c74393883719b6056451682dd048e254456a8985110e1d9c1a9834100de1d4c4418bb3036e20cc66281331a6501be08389b280c7002c00189a9002e25a44d7818f165e0a1c6a98d15168608dc07c862f01b62f1461f868302c2014442a89711b26336c4d98da50a02124c03180031352005c42a89b3135e05840c780b711fa00ca031c5e108e6054c60a80670e160ab43938bb3048e056451682dd11fa26144a88887070e16dc357805b03de050c1a989a10426) (q (ReplayFast.packedGroup 6 0x10e142811f02b6026c0338831008613841dd811b029604f42b88a2305ae1b743c487390072233c3798a2e8087019c418853300ca274404680ef00ce047c41885330016019401886f3119e274404b81428073208446e81bb037e00e408f80b7050a173406889b3010626bc01c80b7050a1734068804282871cb409e4067935e019c040413d91c61e9400d85708277057c00941359a521d9a097c1dd0ad222bc68981c712be295a093c899112a1c62004c9b1135a001c2028837001101d60cc81af0b6222ca004c003135218bc032896b0c560514004862b080a20bc03a4119935630543ce40f58e9e0012073c06507f103262db80c881ab2ffc12b85550b1502461d4884710d1020604889af000e13944c889aa80ef238c235401f800e139404282850142020408c80df00ee1264128809903be054400f85eb07f22a6c4d983d50b46035441d8399073613e4410813b10ca17ea037c007010a139414280990232028404081270002287401a80df0a9e0aec18d806f01ea0a1403b80810232028424c825504a2238c23380e7089226fc06a84fd136503d60cd82ff0855037e31a86250349036e04c84b3094a035206cc28505a60b5412c853704c9035605080770f4a11243d440c992220472032c0fb01b20192061c5c5001502464d781150016171c2e480d501be14d41e289ab0456264400180f5135218bc0a280db119a241c21089b080cb17ec0054005930a297461f800509d1005e0ee87e0801726c41ef800b0ffa26bc3668085050a04bc4d682c10b460454279857f136612144d58003054a250c09a8181031606e2005c00b0ffa26ba005c9ab022a26a431789b10afe36944d98bc51aa604bc66d870d0ffa063c178881f104208945a18d15165e12d4422883701f22a2c0b0800b027a03240b8814502a630fc5d98d9306ae20b460a880b11d2254406182ef092629fc0488a1b03de34a40d681431a6616dc1a989a100ca1e9c00b815682c313cc4c8412f85f626c2044c24303f50056105812f002a02243288232807700ec1bc415d8016001c1404159800e002c0ff415380160a1a0a8c27b00160b6a091c007001616cc4da4015802a048c11d4121802a0484116414f8a0226aa030c00300c1009e312802680a70574029414d8a02272c4da414b80160ad20a3c0ed0dc1051600589708283002c0d389b4827f002c2e7413d8016232c4da411b8016046a09bc00b067104ce00383e280c72ffc0314053978a26a42d68052823b1abc08e8213002b0c4c26c80150b5102be05789b48263005409b412f802a0982091c0150469048600a8214823b00540de4117830e26d208ac72f136904462c289b4821700543c74009801226d2083c9671369041600a874c81fb064c4da40fb90f226d207bc875136903d64a389b481db21dc4da40d990f626d206bc6931369034e50b801c818b11742f9824f00e20b140018bfe803b00744d840af815e0acc4fc813c81831b040f840af90da0fe2046c00b03c62b0a041c4f3101d010e37f89b1061226b406289aa804f18bc021401d9a5216c45094015802a07744d54015800e005416f89ae802b00544d8401b806e11aa00ac7fd0b8e009c2e482b9030e00544d983bb003600740108419011a26a404189490efa26ac1da861f135a12341d08a288107020c04689a900360084011801d002a26cc1dd84e1090a012c5188309075204e2041c0831359023600a89b3003610643fe85c7004e172415c83bb0c5e1c8c4d682e5011a10344d5408d891a233200dc007066a009c3fe85c70b920ae405b84e10036023439189ad135607745188285075221a4057408d8036001c19a80270ffa171c2e482b9016e13844d48a3106120fe414283a9135a012c046401b8ffa171c01385c9057200544d983bb09c2006c00f841b06121e944d68581119e15cc31a8072811b047c02c82650f5600dc31a841d0e09005600a87fc8117001461f4027804e26aa03dc4e107820a6c01ec165002500ee04c803c804f03b44d98027135a00544d88843103d009e4d88461007626bc21180271352012c152807b010a139423e80ed1366005440f86df10860cac41f808b0a8205bc06c80a9116a208203dc03b135e009c4d4847d01da26cc00a89b105821c8421185dc807703b44d98015145d00b60828376804f009c07688831365004e1428012804f26c407689b3002a118440f83a9108626b401381770c5e26a423e804b054a20fc045808d00f5009e1e0833d13621184003802701da26cc00a881f0752210c4d6802d09c2077401d810901a621a419f80f5022e035c11f82450402087c14480c109b903d618d82d3145e26ba01dc00701ee0b5c00389b101ea118407689b3002a207c42189ad075213840e88019003a0104079886900760ccc05880a904b2045c07d84e1000e035c10883d881f7166437a86f91252229c16540f7878200ac06940c1818207f2069c4e103ba034a07ac169004e27ba076c007022603b421280f501b2012412c40f5804e0ff205cc0b90a1903b64d889ad000e07744ba82df135d037621d89b481af07643d840d5923a26d2069c555050a24e4057407580ea26d205ec463023e26dc3ca407d968603e40b640059362001441880d2800b035c00289b501a6070c4d487a30eee0ebc05e811f00fa2f6c5ec866d0ce20374297860f0a46) (ReplayFast.packedGroup 6 0x228200bc01b1a2600b466289af136225d466d87af1aa600644d6810d1352364c0c78b2f08ba001c5ff82c5095201c4405868b0ba62f1401d885f012a13042d880610b6e220401083530046007450b895f07820a1401580171355008e00d89af1b26193c0bc8022807700ec545402d805a26c401dc847003628c44d7402d9686006401689ad007609dc4d5403b803626bc0868237000e2ffc61f8118805b006c4d789751361006e042801b007600b44d68975136100ee142800703d20492016c01b136225d400c8007005a2acc0598047061e00ec23a803900b226aa01dc01b003204344d48179136500b61b3802d010a02c402789aa805b006c00c810d06ce26a412c85dd0ed205e44d9401b800e0b7c00d85bf016e020400381e903d60f04042828509c2266c19e881b0142036200dc01b03ba26aa00dc00709c2006c01f870f050a02144be88210dca22d401d82d30635006e0038081010a0a14270834d069e006c25b849d12fa02641b388ed103e05ac4d683a90bba0c6c02388b704ca1134570401b803607744d5401b869a00fc38780810782001c042828509c225f404c810511da207c4d683a90636011c41086cd019a0e44035801b005a0cca01fc00705be077c0f289e2804719e4098402180c626c200fcbff02fe014c3d782eb03dd005635980148037038c08483328033006400f801b1365006600c801b00ca26cc0108723135200fc011402181020194099800b0b7e2cbc06289ab048e2ffc60a86230b8a2d0c07c816d0e9e2a6417c8019022e00840428d1300f2277429a84f7003626cc2498da51aa6364c4d68cdb12a211040758043110e02044d88d290b6209d2021cc1501f205b43a789ab048e047c4d9811914ba30fc335804302b6191c09f804b1136165405d839e807f006c073801f1365006604088311042236c0aa80810e9220c40ea885d003626cc01f80190b7e17242e385fb0afa222c4e986a311820fe4246822913521e4c10d8301135a18d42b3804b0ec614542958347099a094c3ea402780fe299a010c08100ca24ac03289d100ba26aa00cc0190036007c4d940198102006449583e701f628d200cc07f050a00644d5805d00ca274200cc07f004200640ef85b51355006e040801b013e26c200dc0270035018e2d88a6280c322041c3405f936234a403a405d823e0a143c680a680af01fc044401b8036020451a81471361006e02b89a90006072422488e111b601dc01a82850036238c2708049149224643d2810f002e26aa02cc4e103a202e200dc8e311c2006a02bc08102c6267a028c5c5001500ce0198a92808b071c4af8afe807f16ac04040278102171c51740259a26034a00fc08100ae007c46d818f145e171c2e4857d0d460fe401389a8803f26c401f8023004a007c2f5808100ae001c5ff8039031e20ac5978b4301f205b402284e1077609ec0f2850500c203cc1da814e808b30fc08c40258bd6020402b800709c22ffc1dd8039031e20ac597845d058a202c4898a2d187e09ec282806101e60ed428089aa803f00fc0228cdb00ae13841dd8493023e001c1428cc513261ebc4d880230bd636944708d93010220c42d88d2917fe354c01c818f105628bc3128b2f016e117402582c500b2181440580250d1613040fa85b7023a26841a987670ad222bc689895f017e021400f80db00dd00fe6c98081106233144d885b11a52001c5ff8d53092626a45e282f105920c0c405868b061219044108cdb168603e40c7862f0b8e172459781290b5a369402885d300c613044c9803f000e2ffc4d485d310be2f14181880b00c602044d885b11a5213846a9878704f6079408f82df0406344c56a85b7023a26841a98767019e29ec60981d1017d00fe3d7803f03ea16dc08e89a106a61d9c2b488af1a26071c4af808509c20a1408f813703f630fc06a405181f22d0c5e289a9000e2ecc049805d00a2022c0d8405d8f5e001c1428bb3010226c42d88d2917fe354c2608993007e07d42db811d13420d4c3b388af025e071c0e282bd18260ba202bc081135a0c244d8404581020c244d8403f898212fc3d780e5032e032201cc3a91461009e1e980230006012446d802702be015c3ef87eb0bba02d431489ae804f008c040874911b620c43c881d502aa21744148a2f0f36171c2e489d3109a1a8c1808897045208c42b3852b0999009601b805f0db9008e0018285004626bc04285631355008e0118d53000633145ff8bb3058e0b142548043187e111c08f8d930386009401180c31462287c1d489ab01e229da012c0c302562d0c4cc89ab01261f8c07082bf0c9609044d88d29098212fc1828d13017e0c242d8807514f6285c66d85b70ece007435f83530181008e0018285023e13841e9802300fe212c0fd806d00ba0a141ef80250dca20c405180c7126226ba011c00307a6012427083bb050a04f409d80811062208441485c70752008c001804909c20eec09d8081106220a41d48821016e190441a813d050a047c46e8039016e13841dd813d050a006c5488037004e03cc01f86bb08ce11a424480cb01d205241558299035213e407f840e807315c451182d70dc61b743c48039034a037c52f88d101561e5c27f402391aa233c2c081f70c6a009c4ae878b00e600043d0802304b2011409c404d935e013404040258c82208441480b70049))) (q (ReplayFast.packedGroup 5 0x2444824013803226b44d581130bba01041108001056217ec1b140038012005c4d5801b017e26b400c800b04e2040441881cb1362369408f864b048e000c5e28bff0606093c24983b919b60a142318d5305b200fc4e8802507de017416b808700f201143f987f7104a128c2e285c9165e25dc5a18013008623a453f82f912a2331402f80148037047c142820500ae077c4e8400b935a26ac00f80490032005c02884250036002c05b80031352240423a862f00aa118c0048817007200bc1328a9d0dd5007e00b80190226002447d830f061a17742e485c70af6007c56184f7009e230401d401b803211d41dc8463002e0024029812d08360b9c2098507004e07e44c040178012012409940099362000c4d480170c3201444d784f3010a0064142811f08c6011c22889ab00ba1b64004815d02b2048c019888d084a26cc1388885055a206c2bd854b00d2099200bc9ab003226bc02389b108a2000c08f84f3010a26a402e8009024610940268285010a221405e857b040e090c2aa803d0051000e00b89af1356000c2798990802f005c00c810c802f26c44d68975135e000c4d584f3010a017200ac07d178a08344058c15002a0bcc3d78a99002e006c1a9834114761abc09080490056097c01187a7007e364a02ac07f040a01740ef829280a715ec2ba807905c20962002c005015d01460028050809f0014093400b800a002a026c00507e1012e00280ec809300140324047800a0452022c005022100fe00284028077001430b4035800a1bea019c005028100c600288f2805b0014083402b800a03f2013c0050af1009600285828047001406e4021800a03da00fc00512e50076002891e800f035c002c007000a047c4d78a711355001600289a9003204344d689751361006e4d78d131102008200bc025135d00565ff89ab182a091c07a4013821a01c2002c005135e00644d889ab003609a42128035016626b43ac8921054d001600989b3000a00644d88975135a109413489aa8027220c00940059a26001c5ff89b115662d0c16182c50952331400c8975135a005c405868b01f2336c2d88d53145e16fc5978023135630541238277004e1d3c0bf8c3f0d222a64002801d133a007c03081350d7e0d4c1488341002a0d4469486c0802b023c0158da5002900ae4418012804f001c0ee80130e9220c414281c712be011404e855509ee01fc3bc88130e3d008e545805a803b264c5ff8103014a30fc018866a8037004c44189b2802f08dc0864013800e005c00c83c1067a0124142807b0fd602a405580ad009a118c4cd802b023e13844d88309142a009c019810b002600dc225819b00aa) (q (ReplayFast.packedGroup 2 0x2400b8007000626cc00c80050af6096456184f7006a26c2002c00d001e004400287ea800f002400189b3009600842fd87368007012400589ab00320ee44d684630012000c4618507029a07e400e85468007002400b89ab003626b400c800b136209c4142883104ca00dc0018007002601e4058881b1156) (ReplayFast.packedGroup 1 0x12000418489b0800326ac00189b30012001c0028001106200b401889b0800b00240038003136620c4002827f104217ec4f589b0800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080424000840000000000000000000200440100000202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080424000840000000000000000000200440100000202000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080424000840000000000000000000200440100000202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 76, 86, 90, 101, 182, 187, 202, 205, 210, 219, 235, 250] 0x4000800080424000840000000000000000000200440100000202000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
