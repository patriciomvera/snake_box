import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a232463889)) (.fork (leaf 0x1021842e859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xda19426845)) (.fork (leaf 0x114197) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d239464869)) (.fork (leaf 0x1e61cc31853) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd8daa248)) (leaf 0x1de2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a433849) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb9d6c236)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x2023fc78881)) (.fork (leaf 0x18628c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf0dda256)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ca19422825) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1de39c578a7)) (leaf 0x1ba2f45089d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe3dc024e)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1da1b435865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc9d8c240)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x19222424809)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xff5f73ec)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a32c4684d)) (.fork (leaf 0xe61ac31843) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c440871)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf21d42a835) (leaf 0x144681286))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdedb624c)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61bc3584b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc2d7e23c)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x72064)) (.fork (leaf 0x19a2444688b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xf8dea25a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x138840))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb1d5c2b6)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x104a07) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1298a2)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1bc2782f) (leaf 0x140850))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd1d9c244)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x105e04406)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 24 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b63346588b)) (.fork (leaf 0xd619431843) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb215c2a853)) (.fork (leaf 0x13e2744d893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e23bc738af)) (.fork (leaf 0xfa1d439855) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdc5b124a)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1b435863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11d88a)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7)) (.fork (leaf 0x13623445883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf4de2258)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ce1a433863) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ba36c668cb)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021e42c839) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe65c5388)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcdd94242)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x13a2540e815)) (.fork (leaf 0x1a224446889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x102dfe260)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1a432863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x17a2d44e895)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21dc33857) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe0dba372)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc658523e)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2744680d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfc5f13e0)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21a433865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10813d) (leaf 0xb5d64234)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10ea1b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xecdd2254)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xee19c1b827)) (.fork (leaf 0x115195) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10960b264)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d234464889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee19c2b847)) (.fork (leaf 0x1722644b889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da394668ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x142854))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12589a)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21a432849) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbcd722e2)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x2023c460881)) (.fork (leaf 0x15226444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c828)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x390360680ca18822024) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x17a2ec5a8b3)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x128820)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xe21bc35867) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xcbd9031e)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14224447889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1308b0)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3346284d)) (.fork (leaf 0x10a163) (leaf 0x13583a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17627c4d893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc69873)) (.fork (leaf 0xea1942a835) (leaf 0x145683504))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdfdb836e)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce39471863)) (.fork (leaf 0xf61ac2582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc4581300)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2744888d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xfb5ef25c)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11a804)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1181f7)) (.fork (leaf 0x1021f43685d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeadce252)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021c434831) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x123816)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744c895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x107607262)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xd619c31843) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd219c32863)) (.fork (leaf 0x13e2744d81b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x10d1ef)) (.fork (leaf 0xea1cc2a835) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdd5b324a)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1141df)) (.fork (leaf 0xda1ac3182b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc0d7a2f2)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x5702e)) (.fork (leaf 0x15626c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12d8aa)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c64859)) (.fork (leaf 0x1ce19c31847) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc728e3)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe75c738c)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xde1ac2782f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x122814)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13e25c0f817)) (.fork (leaf 0x16625449883) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x103e003fe)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17e2ec4f89b)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc39837) (leaf 0x148689510))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe2dbe24e)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xe21b435865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc7d8830e)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x18620c21803)) (.fork (leaf 0x15e27c4780f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfe5f525e)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21a433849) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb7d68236)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14622c41803) (leaf 0x1498e2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeedd63aa)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61dc39863) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x124818)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1622bc1882f)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10a60d264)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 25 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d232463889)) (.fork (leaf 0x1021842c821) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xbe15c27847)) (.fork (leaf 0x13225c4a889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xd9dac248)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x10e1dd)) (.fork (leaf 0xe21a432849) (leaf 0x125643484))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbbd702de)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023fc60881)) (.fork (leaf 0x15224444809) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf1ddc256)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c69893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x17a2ec568ab)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee19c2b837) (leaf 0x14585a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe45c124e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1da1b43584d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xcad8e240)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x13a2340e80d)) (.fork (leaf 0x11518f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1005f93f0)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a23346284d)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023f44087d)) (.fork (leaf 0x1762744d81b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1d432835) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdf5b736c)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61ac3184b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc357f2fc)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x79072)) (.fork (leaf 0x19a2744688b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12e82c)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c6589b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb2d5e2ba)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1021f43d85d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe9dcc252)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021c436851) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd259d338)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2644a893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605408)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 24 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1121cb)) (.fork (leaf 0x1c61ac32863) (leaf 0x134838))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xee1cc2b853)) (.fork (leaf 0x17627c4e89b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de39c5786f)) (.fork (leaf 0xea1cc32855) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdcdb224a)) (leaf 0x17e2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61b435863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xbfd782ee)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x4e01c)) (.fork (leaf 0x15623c45883) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf5de4258)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1378be))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23d4728b5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe6dc638a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xced96242)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a228448889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1035ff260)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234466891)) (.fork (leaf 0x1ca19431825) (leaf 0x114621440))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x14227c4e89b)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e638c59873)) (.fork (leaf 0xf21dc2b837) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12789e)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc758723e)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x12620c09803)) (.fork (leaf 0x15e27c4888f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12f82e)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746d8cd)) (.fork (leaf 0xd219c32829) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb6d66234)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023f4768dd)) (.fork (leaf 0x20220438841) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xeddd4254)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61d439853) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x15e2ac1782b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x153876))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x109e0c264)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [21, 23, 85, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619c32863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1422644a889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1da3945686d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdbdb024a)) (leaf 0x17e2bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d21a432849) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbdd742e6)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x5)) (.fork (leaf 0x1922a444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x118629450))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da394668c5)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43a859) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe5dc4250)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3582f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x121892)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x14224446889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1025fd260)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3746688d)) (.fork (leaf 0xea1a432863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3345688d)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ea1d432835) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe05b9370)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11f80e)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2b44888d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xfbdf025c)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb4d62234)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a824)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4738e5)) (.fork (leaf 0xee1d439863) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd45a1246)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7e0dc17827)) (.fork (leaf 0x10e195) (leaf 0x152874))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1328b4)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3346588d)) (.fork (leaf 0x1c61ac33863) (leaf 0x110619430))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde1ac33863)) (.fork (leaf 0x1b62744d893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1161ef)) (.fork (leaf 0xf21d432855) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12681c)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61bc35863) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x11e80c)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x6a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xf7de825a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb0d5a2b2)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe7dc838e)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd0d9a244)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x4207c0e81b)) (.fork (leaf 0x16626c49883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x105603262)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c69893)) (.fork (leaf 0x1ca1b432825) (leaf 0x115623444))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da394568a5)) (leaf 0x1422744d895))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33837) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe35bf24e)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1b435865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x120810)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1322240c809)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfedf63ea)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21a433849) (leaf 0x13a844))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14624c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12b8a6)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61ec39863) (leaf 0x13de74282))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x20230440841)) (.fork (leaf 0x10d197) (leaf 0x154878))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10ae0e264)) (leaf 0x1131c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b232463889)) (.fork (leaf 0x1021842c851) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xea1942a845)) (.fork (leaf 0x117197) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1d239454869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd95ab248)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1d21a433829) (leaf 0x125643274))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba56d236)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x2023fc70881)) (.fork (leaf 0x13224444809) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf15db256)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1622bc568ab)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe3dc037e)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1b43584d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xca58d240)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba1340e80d)) (.fork (leaf 0x11318f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xffdf83ee)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23346288d)) (.fork (leaf 0xe61ac31823) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xfa1d432855) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdf5b724c)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61bc3582b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc357f23c)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x73066)) (.fork (leaf 0x15a2744688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf95eb25a)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c698cb)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb255d2b8)) (leaf 0x17e2844f81f))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1021f43d875) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe95cb252)) (leaf 0x1161b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x108a0f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd1d9c336)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13a2644a893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x106605262)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xd619431823) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xea1cc2a853)) (.fork (leaf 0x13e2744d88b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1d439835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdc5b1360)) (leaf 0x1de2fc578ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbf57723a)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x87)) (.fork (leaf 0x19623445883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf55e3258)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1a433827) (leaf 0x13783e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1be36c6b8d3)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe6dc6250)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xde1ac3382f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb212423809) (leaf 0xce595242)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xea1541a815)) (.fork (leaf 0x16228448889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe3fa)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1d432863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be35c4f897)) (leaf 0x17627c4d81b))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc33837) (leaf 0x144858))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12781e)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc6d8623e)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x11620c05803)) (.fork (leaf 0x15e2444788b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfcdf225c)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xd219c32849) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb6565234)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x110a1f)) (.fork (leaf 0x2022043c841) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea15429845) (leaf 0xed5d3254)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61d439863) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd5da4246)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac1782b)) (.fork (leaf 0x13e2644b893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10960b414)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d236464889)) (.fork (leaf 0xd619c32863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22644b889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da3946686d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdb5af24a)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d21e434865) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbd5732e4)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x20238460881)) (.fork (leaf 0x19226444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c8a8)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c63857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc5a8b3)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e43b839) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1288a0)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xe21bc3584f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x121812)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x16224447889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x101dfc260)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19a3144684d)) (.fork (leaf 0x10c163) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ea1d432855) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe05b924c)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc4d82302)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2744888d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xfb5ef3dc)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb4561234)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148860))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeb5cf252)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613425843) (leaf 0x123896)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xea1941a825)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10760740c)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 24 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0xd619c31823) (leaf 0x110619268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda1ac32863)) (.fork (leaf 0x1762744d893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x114a27)) (.fork (leaf 0x1ea1d439835) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdd5b3364)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x116a2b)) (.fork (leaf 0xf61b43582b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc157b2f4)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5d03a)) (.fork (leaf 0x1962ac45883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf75e725a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ce19c31827) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc738e3)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe7dc8250)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122894)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xee15c1b817)) (.fork (leaf 0x1a625449883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x131832)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda19422825) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1be36c4f89b)) (leaf 0x1b62ec4d81b))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee1cc33857) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe2dbe37a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3a472865)) (.fork (leaf 0xe21b43584d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc8589310)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x12222408809)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21a433829) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb8569236)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc778bf)) (.fork (leaf 0x18622c41803) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12b826)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61dc39853) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x124898)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1722d41c835)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10a60d418)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0x10218428821) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde19c27847)) (.fork (leaf 0x1422644b889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12581a)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d21c434865) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbc5712e0)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023e460881)) (.fork (leaf 0x19224444809) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf25dd256)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be35c698c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x17e2ec578ab)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe45c1380)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b43284d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcb58f240)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x12223c46889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x130830)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3446684d)) (.fork (leaf 0x103163) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62744d81b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xfa1d42a835) (leaf 0x145683286))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdfdb824c)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61ac3182b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc3d802fe)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xfadee25c)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb355f2bc)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x112a23)) (.fork (leaf 0x1021f43d83d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea5cd252)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021c436831) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd2d9e33a)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1422741081d)) (.fork (leaf 0x16a2744a893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac33863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x20238440861)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0xea1cc32835) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdcdb2362)) (leaf 0x1de2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1101df)) (.fork (leaf 0xda1ac3184b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc05792f0)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x4f01e)) (.fork (leaf 0x19623c45883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12d82a)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c728e3)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe75c7250)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcf597242)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xbe15c0f817)) (.fork (leaf 0x340580a012223846010) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1035ff3fc)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e234466891)) (.fork (leaf 0xd219422825) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba36c4e89b)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1dc39857) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe25bd24e)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc758730c)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x14620c11803)) (.fork (leaf 0x15e27c4788b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d21a433865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11b806)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12622c41803) (leaf 0x149862))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee5d53a8)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x141852))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd65a5348)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x109e0c416)) (leaf 0x38c3986b0ce18e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 25 5 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac32863) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722844c889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21d439855) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdbdb035e)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21a432829) (leaf 0x13b846))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11d80a)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x85)) (.fork (leaf 0x11e23445883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf45e1258)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c6b8c7)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021e434839) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe65c5250)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1de3a4738a7)) (.fork (leaf 0xe21bc3384f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcd593242)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba1540e815)) (.fork (leaf 0x16224446889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1025fd3f8)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 8 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3746684d)) (.fork (leaf 0xd219431825) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf21dc39837) (leaf 0x146685286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe0dba24c)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e639471863)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11f88e)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfbdf03de)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21a433865) (leaf 0x139842))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xb5563234)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021fc3783f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12a8a4)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd4da2246)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x10f195) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x108e0a264)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 3 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3346584d)) (.fork (leaf 0xe619c31843) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xf61cc35863)) (.fork (leaf 0x1762744d88b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c4768e9)) (.fork (leaf 0xf21d432835) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12689c)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023846e8a1)) (.fork (leaf 0xde1ac3182b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x11e88c)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x6d05a)) (.fork (leaf 0x13a2444688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf85e925a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ce19c23827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x1be2844f88f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x102a03) (leaf 0x14785e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x129822)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xde19c2782f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd159b244)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1a62cc49883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105e04262)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ca1d432845) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ea3945a8a5)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe35bf37c)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea39452865)) (.fork (leaf 0xda1ac3284d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x120890)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x15222414809)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xff5f725e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23746689d)) (.fork (leaf 0xf21a433829) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb956b236)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023fc7e881)) (.fork (leaf 0x18624c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf05d9256)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd85a9248)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xba15426845)) (.fork (leaf 0x110197) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10ae0e41a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e4a2c2c40d1721160e2068b8e8b0310345c64427884e2e1a2bfc427170915f62138b828af7109c5c04579884e2dfa214c42916d515de2148b688aeb10a45b3457388522d922b7c42916c515b60058b5a8ad31264581456789322c022b2c49915fd158e24c8afc8ac306d4570445d88ba2b422afc45d159d11ee23d8ac2894711ec560442d9566128c2168aa48aa3128c550454f93261fe22a6c9930bf5152e4c785ea8a83264c2e04531932616fa292c9930b79022e4c6808a8a3f265c04f83f30239140e17384b489f718c43c844f589a20b2c19544eb8d1e1a444d844e98fce23bc40644e78242265a272cc8f059a3242271cc6f000231c226ec997023a00b4091449f80fa01d2244c31100aa0c62229c6f914521bda227cad915b6111e044899c88532d7c1fc8b60884f2dec5be817c883f2e5c5cc81a8881b2e241ff8b8a81971894065899a82132d2c5a48b1d13ce2c7a07ecb3301fa2cd2005c00b168a2ccc59a81e70016112c24c8b4502122bcc5818b15001612640da8b4502122d1c5958b2d163a2c7c5888b0109ba2bc20f3cb0713ca2c22084cb3516662ba44ec8aea8017138c0848499160a112c57b848915ce117456b81e7083e109c2148447081a002c7168e2b14cd002e0058a74881b10345414447889e2a32214c4471535109e2148aaa883f107c55d41e788a62b22084c499089606d422e847b16322c6c5838b0916062bcc57a8ae915d62b8c5688ac3021210b42138aa3154a2a7c54981e7152104265598aad155e042424f44e38932112c0da8b2f16622c7458f84c7162a2c0c57a84dd95c22b644e88ada898f2c7c58e8b0713c22c22251c4a3151e0f7c54844a3884e2a4a24fc667132d126657c83fd15f5112e0da848915c906d624c849f089610b42138ab5156e2abc5518aa5153e2a4c0da8a90893f11ec562449988ba2b4a244c48908f6114c563448988ba2b5223dcabd00062afa22ecacb07ee2b32229c41f08962ae220fc429083e2aa2214c44708522a62223c44f088e2a2a227c44f08a638ac7148a6488a7002c539444f881a2a02225c41f085a2a9a20fc429083e2a5a214c44708522a22223c447089638a47138a628897002c5384447881a29fa216c41f084e2a5220fc429083e2a1a214c429085a389c7128a60885b002c5374429881a29f2213c41f150a109c2148e231c422972214c00b14d5109e2068a78883f107c2138e251c46297a213c00b14d9107e53d840d932229da005c98d14d100260048a270015101e0048a25001510160048a230015100e0048a21001510060048a170015001e00489fd0015001600289c1000d0ffe00289bf000d0ff600289bd000d000e00289bb000d000600089b900050fe600089b700050fde00089b500050f7e00089b300050f564c9898f13590f4e4c8898d13550f464c7899313510f364c68991134d0f2e005898b00110ec6005898500110eae005898300110dd6005898100110dc6005897f00110dbe4bd800a86bb25e4005435392ea002a194c96d00150c9e4b5800a864b247c0054323913e002a190c80b000d0c76404800685c3201c00342df900a001a16ec803000d0b6e400800685b31ffc00342d78fc2000a16ac7df00050b4e3ee800285a31f6c00142cf8fb2000a15dc7d300150aa63e8800a854f1f3c00542a58d9a001a151c6cb000d0a863558002853f1aa4001429d8d4e000a14dc6a500050a663068006852f182400342958c0e001a149c605000d0a362ef800284eb177400142718bb6000a137c5d3000d09462e7800684931734003423b8b96001a11bc5c9000d08ce2e38006840b166c00142038b32000a0fcc597000507de2ca800283d7164c00141e78b22000a0dac58f000506ce003858d00090676003858b0009066e00385890009066600385870009065e00385850009065600385830009064e001858100010646001857f0001063e001857d00010636001857b0001062e00185790001062600185770001061e00485750015061600485730015060e2b480088303158c004417f8aa200220b5c54d001105a6273800882cf13940044165880a00220abc401001105561ff800882a70b84002415185be00120a7c2dd0009052616c8004827f0b5c002413d85aa001208dc2d30009045e1688004822b0b3c002411185520002087c2a7000104361528000820f0a8c000410385420022080c29f001103fe14e800881d30a6c00440d9852e002206bc2930011034e0ce800481a3066c00240cf83320012066c197000903160ca8004816b064c00240b383220012058c18f000902be0c68004815b062c00240ab82ae0002054c1530001029e0a88000814b053c00040a3816a0012039c0b3000901c6058800480df02bc002406d815a0012035c0ab000901a6054800480cf029c0024065814a0012031c0a300090186039800080bf01c4000405d80de000202dc06b00090166034800480af019c002405580ca0012028c063000900ce03080048063017c002402f80ba0012016c05b000900ae02c8004805300c4000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2940e045b9856e0e022cec2b7133915b620d856789a612ca2b0c94d129226c22a9c9a112a6267415b8444896712cc50684aa898f268415b85290889126604f84658a8a081a147c215041d0a0e141828f0f86265a141c2831335112e0b187e087af0f5c4ce44298b720cc2213c9a1081e12fc222440d88ca268a1c8c4df10a10d361ef859c824f265c27389d7024d06d61e283c1135d03f6670834d19c5035620289db0722154a005c92112461034213845d16f210a42b38561001606d4225849916b62d245ae8b07098e03f45848b0716962d2456c8adb01aa18f44ca40fd95c22bd407e8b09160e2d2c5a48ae915d603e432c899681fb2c0c5788b01162e2cac07e8b408ac31584588856d02122c9a2b3c56d0212159c5958b4300162d72491c41f174524865d28bb28aef107c5d0445d8aee24842b28b4308ba159c596492196b2159459e8b33166a2d5c5a589e91691159622e8b29164e131c23dc42d161911762168561162510b62b289211246117423d891f0859248e2278ade92431a7c577491f955e014c556491598c2001c631490f993a001464f48f599560bcc65648e59abe0fd46b048db91b626846e1890d1b89236e6e184c11b8919163228def0a3637b2322c64513411b7670784071c2115a670b80091c31159e2b08b170ad21a7c2258af28ac3159c36e844f0ac11b7634f8af0883f2e5c20f899b0dba2e6246cc21903e2235e042899c8473305411c8c168d3f2ba40508aea8d332d245a5869f0d320f52461c07f00e922de4ce835f055a0e22457c1c1015e0712450c3fd07a5227e16282ef055522762d486fa912f17a43b844879b4e121c6d446138c26168c2ce489382fa0284103488d841e081c04b83d30446087c4d7488b8a8a21fc443c8011103025c1e9487f82e6200a437c06300ce07ba436c0a300de07ba281c4d10a05219628d89a08a1314244d2485f932e18c442dc7bb0ce121662c883d3008a17aa42bc3b302360ee2428c2cb08c121361f9884b80960caa0d4c1a90dba266a28dc9510a36269241fc9970cea0a5441bc68107a920d610a821704360f4c1a78823135d20ce18c8489134211342228151019a0f4a418c4bb098626ba329c6531329209e2d583d3007603da412c521043607c2411c4bb06a20c6223ac21702b607d2239c47308ea0f4a40ec0c101860f3240cc42308420f32406c3f506690a564cb8675052a19c2405c5910625202628a840f0a19201e46189a0900b21b44cf4803842e083a400c207041a02c43ffc21907a51a763ce87a1132a0f8c04380ec8d37098c13687868d2f1a6c34e89b08d2b23c447688eb11de0f5434a869713611fe66d388f31b511fa6438899e8fc307bc4e681f28fbf0bcc25847dd8966283c25647db88d627bc232450786c2141a3ecc53f0a19164e2c984ac8e971d2c3a789b08faf1b3426c86510656070408b87d3815e0f4a2f8c8450be11f464cd86d90eb61e1a3e7c95f0baa268a365c55d0d961e744cd47bf8aba267c4cd86230f3a1b4c3df87888f7b203c1e847ad933e210c3d647af9bea15246fb47ad901e21a2395c99b0f3a1caa3d3c99f0c3a211443446458c8a2672398c4d10e611e964d184d109611d9e3ce87868ec7216c42c83d48e57266c36986150f761e22363c72b0d8d1d164f681c68e1b22443864743979a2f7a39bcc15043a305a399c6830d0a1aba398c2cb066d049609289968e5f105c26984aa8e5b095c4cd472b90f6267a245c48b135d1c5e36c87138d6a1ab2386c7c512f91c162558a1b095d0a4e14982990ced1c066eb84031bb10f2669983c91a691bfe6d38da911f223ec1ea46fd824e265a090c99713aa0482376cd051a351bae6b584011ad91b266fc86c88dc717244d146d79336188c3c546cd89b20cba365c55d1336185436985f28c87190c70146c98c863802363c99f0c2e20ec43646558caa267235fc8ed11d626c235dc6170c9d1ac636886c50ba51abe4ad895713611aae47289a28d4b1a9433b46a99086183a353c9950f3a185432746a5945e19e2351c95b0f8225f2152c6f5054a1bca350c9a311c2296c47246118c221782283c5150a0d1a4626c83308d1f146428446738ea21ab2333c5190a11197e4cf862310d919561c28a03070d194626c81c48c971cdc39d89b08c8f369c23b8da88c8b37b42958dee8c8737f42028dfe8c1b18344cb462589a2268a307c75d0eb60f42306c671146a19ca305c9950f3a185432646098de6290c378460782f6134c0e64605932a1e742ee425584aa266a2fdc467141211a216ac2d507a117ce3dd87888be3210c1e845eb8666281c19745e5880a154a0b1c1630d7e26822f1c25d1335177e28389a48bbb265443d86230c99176e20584b085cb0ba417283cc8bb32684222844d019a11cc1e945d582f6134c0e045bd85da16f22e9c3f90eae1acc35645d182f611822e7c16f042117361e383c307a516b636885ac8b9725044d245c9916222cc1e845c792be26922e0c651132916fe32a89948b7b0bac1e645b38a7a026410345ad8d8a22cc35645ab825604b41e945a18a7e0274103459b93f61dc22ccc8ef1189165e1b6836b0799165610889f10419164e20a88af13410d9e1b483670799164619c833f07a5163e70f8e2e89c7138c63d458d89c631e22c5c4e318ed16262718c74881b10345ca4587881a) (ReplayFast.packedGroup 6 0x239432249bd8d3e26f2517c8e51379289e6d28db4944b368c6da4a239b4a36ca510cda31b6528766c08d92942f36046c84a159a9e162a509cd311a85280e6978d4293fb34c46a049fb9a5e35024f7cd051a3927a66838d1a93cf337467949e599be33ca4f0ccdf19e927662728cc8937326e466444e39876138a4e8cc3d09c5258661e8960939b304461249c59826309a4e1cbe917f927065f58bfe8017002c5ec4587967215ba216c587085a2c3a2c3cb0b164915a670385688aff38142b445779c0e382a2a8ce051c15079e0f38bc28017079c0058bc488bb15445d641e7938215dc2c3857f03ce11745bb49c18aa22ec24dfc551175d15a670485688c8737ec32146459bd619124decde90c8925f66f3897c937737944be469f9b821a7a472cdbf0d3d16c66dd85b08b1b36e42c6458b9aba162a2c4cd5b0b111bae6ac86eb11ca3592375c6eb1ae1139664584e49373323427245839912160a2becc870af915ee641857a89c7313c271496198a2138a2b9cc4d0ae5247e62585728ac731242b1455f988a157a48acc19121f300c47acbef11b72f74454cbcb0b032ee42bcc41f174d15be5a784a2883f1c0420f85810af22dc45a6856e883f107c5cd4701966e1b765858b20889f2a7c227458f953a113a2b4c58f0ad21b7470a45698ad238722c7c58f0e021b7470947018ad2386a34fc69f1baa236c6e5469f8e02377a2d8c5b11ba6236c6e445b18e0237722c6c58d1ba2236c6e3458d8e02376a2c5c58b11ca35a22c5c6eb1ae916262c488e51acd16263758d728b0b16144728d628b0b1bac6b744e58b0a16242728c9a8b13243c654458591ea32da2c1c5830b0a139464c4585921e329a2c1c8f5196915f62be858309ca325a2c1c90f194915f647a8cb28af715ec2be84e5192915f64878ca28af723d465844e389c615ec4b08c5e8af7245463645738b1a15cc4b08c5c8ae7245463545638b16158c4b08c5a8ac72454634455f8b12157c4b08c588abf245463345518aa216140f38b750af9154620f8b9e8947128c2c1857b0ae62dca251c41f1739113e2b1869f089e157c2518551123d10762d8803d1329105620e89a3082a22a44d049b79b9a136c6e74953933a354c1f28d5481330fdc04c807482b30fe40d1817502b1248e1fb807b00e916764cd87bb124511364a789a112a61674226489f8002227a44ec739113925be1fb80b9013201d2474c9231335154e4a785528a0f141c4d2461387be184a389c3f90e25200e1fb809d00e91c361fb80748d2f05bc401469591d623b434b86948013002438646a380121a8a3e3c2830f8d09764cd826304b913a600284e88b5b0fe42d648c3818e0fdc04d8363118521c61de89d7076d21a64cf8869147621c2090c12102490a4e14989968d6322cc35847898f12266a05bc3fd016d142e28589a488c311844d147d5800e1f521c0c38113391f8e00087e2918b23144d048e191c2268a473c8e91345238e47189a2880b10144b748df91be268a2b5c8e71345101e203856a81e303c44ca464d8c9a2652327c64f13291e2e3c5899a8f0f1e1c4cd42ab80020aaa2fcc0a1132617e22a6c0a10a99175e00185d6936b21c44cf49b390d2267a435c86b133d111622289a0935b0fe40ac437f86fe26721c1c38313390e161c2899c87130e244ce4409880210221c3c38713391b3e1ff86ce93570fdc03a40eb81d6265207ac0f5132903b6076899481df03bc4ca40f381e626524d4c3df00690b8e00282e2934f11344d0444388862682224c4491341118e23189a288d711ac4d1446988d2268a233c4671345067e1ff819e8d5b0fe4356486790ce267a463c8c71341232646489a09197232c4d04977880e25da4a0c941134924e649c89a48f1b1e344cd48c19182268249fc943134924ee49f89a48f1f24ec4d2411f823e265a08ec11d132d141628289a484b309644cd425b84b6266a33bc677132d17861fb85e08cf719ec4cb46718ce2265a33cc679132d1e163c7899a8ceb19d44cb45758f12266a2b8c785133511f6004857088f711e423e89ae83cf15d40f38b5316aa2d2c5a48109134e079c5a9810916922d2c5aa8687132e2cd459c8b2308f62c1c0658b08934f2654099899716662ce4591847b106b2c1c58485658c6a267a0f3c8350aca2cd459981e70aca2ccc4d48835134e11ec5928b0b0ac61a7c227855f0946247c2a88a9d138a2a7a4d4c565166620d44ca8b1f1646269c23d41e7963a2c8c0f3847a934f2c1c05f8b08933309fc12f47639a661d8c69a499193361e1c523878a931b266c3ce87d093170ee42e683c5078207540ec89ae85df0bbc17883cc9313268c2a289a302f60e424c3c1a302ea07024c2c99f10ce29444024851933e2144258408b888e022a4c1cbc70e7a2f224c0c4130799181e02d80310c0d048e091899692ff0cac19782bf00b20f4a48fc91f156115962b28b3c8c8b19146f9497d8c8a37c241ac565167d113e2278adc8d3f1a7c57642b38432085c1e982b3106a0c624bdc09f0512081a4bcc1f113d607d24bacce10682338a4b6c99f10f61eb4434881107a125ae179886892c700141e9496198aa0a0c629495198463004604494d932a03b44ee80ea92931eec3c2493d80020d7c44f49238c621e12490c7990f0d214617988668f870b2c23546598632270c18a463d814e))) (q (q (ReplayFast.packedGroup 6 0x12d244ec737184121764cb81990b6a20fa3bac85d127d1bd644e85a90e721bd23b9c7750ee60f525b4cb43081226ba5b3c4d302ee07025b2c14907a527ce37d86f5947a1bd20e1c1c313e6072a5b1c4d9035612aa5b0c03901d926e6141820c92c30cfc01d83168ae72b5c4a98b27136e300439b88a9183e23d461c857312c2160c4dc8cc513ce33643768cef13f6340c50a8d17142e34ac5108d3d145e352c3218589164a35fc3648d8d1376367c6d785b096bf2674043852906fd2d765a586871691128e4ce8d0b0792128a5adc0a10a9208320a1c1630d7a07d20a0c143028220c25acc8a3150e23225abc99b034e09f412d4b559b5e36c43fc8d971b352d4e2d18b518f561bca5a7cda7120636a25a6c99b04fe02f412c4b47889e163c2bc87430b02260c5db4b4586262d0e19d833d135d2d062c882c106692cfe040821903e92cf613e8b3b82f6072259cc27d0bc52cde4ba8cee966326dc6d08af9144e26f42d88b2f8c862cb64dd86c91649120e479848313452cae1fa832a96531e74043899496470b34406400b8b1e2e94591800a964f35dc20a8d788b1f2db40b18b6e889f113c20e858e964b38342b44b2388ba079a317c62f0b6e2a62590c9a305962c6e26884608083010401b89a887230e444d14903920624041ea4b1994a221a2554c65515520f4a58bc3f5111e0ef258ac62f0b6e0d32589c2c3078621c2099cb4b02662d22345c68b0ad52c463f28806961f18ac31783d0961b111c1c34a319462193a585c6830d0a26c2582c99b034e0a1412a490b9216130626089a09607013426f817b034a0702580c3e51339024604e807480ef024403b468b85be237a344c68b0d1226c257fc285132d2bf62308469058603441e94347868e0f4a56ac08f00ed12e625c89ae8fb7266c13e8ad4871f1cd41ea438d871e0e343ed4afb9b42289c5678af99b5e36c43238d951b352bde5e381db17912bd66758d0095e72f445e98af193062edc3fd44a39a2610b66938d3a821310b408484a295df33ac576ccc119a92bae5e387491791281e6d389031b5103c6078803301d919564ce8083078e19521e7cd33079e34d2206c9a3081a281c2344ae99b12366a573c997013e0472572c5510afd1d1e5e3874717912b8e096899695c30b2423045479346365c3238a211b3e36bc567447192be151c4d1446f88e211ba56fc2850b5604a20a2cb4b169205140a583d295bb1ab41e84adb9a2e2b666958d3c80ef01dc4d54ad798fa0ae463f4ad5834e0952569c27f04a9094637982510df12b466cf8dae87af0f5c1e94acf945e16c432189bb0aa21b242bf446f88de26ba368c6d10daa0f42566cbf518112b2e2698ac09593179c2f04ac78cf628cc33a4ac5932e19fc2fa86768a0b269428c8504958717dc2f04ac1834e12aa55fc1a7155b136425548658f3a2ab2296c52d10c92af64bd8abb02fa237a55dc54502f625ea28dc51b13392ae64ca867f0bd2170255bc9a10d7a24344644ab58f322a6c3c842b985722672137c87710fa1afa124c9a111922a1c124826f0de12ace10589ed04192ac61e88aa106992abe3cc8aad8da61e42555c4db095d29d628a8a749553267415a83c307112a9e4d2853f0d1d2a962b88a450f1516962d2834c9547085c0b78a7895431b8436f83d0953f26844d886bf120a231a54ec27d04bd2a6e36d86d907a12a662d3834c952f0a0c0508670952b05dc4d64a018626280418b4a938432025c1054a918db21c4a43cc8c905c2201a43ac87510f21afa547c8a5114e0f42546c7e50fc52a2e028805701e5075629f85491271073e0e781d50b992a260ac83cc950f23bc47883d4950b069c0d4876695071054205841713422a064a7878e94ff13cc53a4a7d850609f43c54a7b93a60e1a53cc20f13b608423a2c745038929de28c8a758a361e3a539c4ad13e612d24c0c411130129c613b828b135d29be3db87950f1129b615682aa94d70b241554a69934a14642844a67933a146403f83808d1f1a3c4d24a65855e0aaa531c175135920be0438380905320a441788068fb71f6c4d1452b813a01ec386451b8a3614ac4d045939146164c25f89a094c300e40d589a894bf021c4ce4a5d915622b41e84a5187ca2672523c99b0dc218e42b84503897e102c28140ef932a03d44e780ee948712fc17384b09477268c2a2817908c128d66c38d9c92e7361c6cc45859af6355c2c249719a6e351a4b3cd0f1a5124866878d229237339c67e4915997a33422bdccbd19ad157e2af857a921f306c61748f5983630d246dc7cd180922a65f88c0491372fc460545818b022f7a44acbcd17c9107e20f8bc0910b2ea45e047fd883e2eea3fdcba917751fbe3f7891518611fbe3f7890f18391fbe3e688f5180d1f363e688db17e51f362c088a917c116062bc8581179d15e620f85791779127e1fb801306ce127a20fc56f083e2eaa0d6c1a7133606b44904035801e00341ef804b05ca00d238bc3f5112901d61fb80c100fa01d2339c6df114e0fe436286b70ce5184642085e707ee1d642fb86108e030fe4456875b0e2d180e3e686028b8b226c2e246dd92361ff22e1c91b0b851a7e4b387ee8bff25cc3fd45ed92e617fa2c3c9710bd90a464b88884811b0a44046442d885a161a251c42d1672128c3808b508adf10b42b786dd1675191634f864491cb) (ReplayFast.packedGroup 6 0x36325f5c09f17b12ee626c81c094bf297c5e240d7933e1eb44d988110c1d022604480d709e213fc5e54b75810e2672053c2b107a5022604480d70aba13c427e84f709fe2dd45f5892b17e230140538163177224346014bb982be266c4ca879d014e267c311880717fa2ee2602c4fd02b1300e27e82e7096213625fec6db0b461bca5f9c9ff07092fc64d0815f098e26725f7c4d914852fae0ac899f13362654311879d0f160a0c052820f03c626741c189ff07092f964d184d308c12f8641b867897bf268c26984688903120447989a296eb267c4cd89950c4624d45ba81a3014a1e740af89910f16268414188a31346134c5b3846903921204066802f07a52dd65ba89a1084e0adc4ce4b758346228c5ba89a2979f18e431b83d093bb04744ee811e952b068c54a4bc594a20e12374c99b0c722ec224cc163118102260448935133e157427e84f7179e1ba45e2815f1342228c24c4bcf89fa056224cc9a3014a267c4cd86d3154a16741418499132d2f164cd86390c6e29740af89a09723134452146e993361ba431c863714ba057c4d046e98dd2228c0af89a08dd30294053899b1346134c2348461019a04f41e98aa505062e4431e408989fe267c06b855d13360224278862317962652044c0d70aba13c427f8bc5179e02240d18bb881132f3c06b855d09e213f427b84ff02b2266c4ca879d014a2f7c4958aa50f0e0a0c0af8163118e1ba4044838503c6083a5efc15f14792ee64cd89950f3a0fe44cf85f105722ee415c844707052ee6173838914a226cc40285c1059e183c1fa86d713220a0c3308bb897bb29441c44bd9877228141db49cf933a0e244e78382979f035c27884ff17952f360ba8206978b035c2ae84f109fe2f144958bcb132a06340c48766979726741f1808707091d9e4cd8a9b0ecd2f1606b855d09e213fc5e2899d010e2f2a5e2c99513361e742d1899d01120e2415c8bc4976306340c48bb113350f9602786cc811326741f289ff0c9a02241c14bcb87c60e125e2c2b7147b28f44d04bc3859a0b2c5e0c9a311ce29044714bbd932e2eee04f83b881af035c4ce4bb9932e2e665cc8bb5808e1364197805b0ca1280602281208567280401d82b297670cbc19984db059a237a5d8c79915361e1a51ec8c5147a232a5d7c03b10170b9c4054bad80060f5206bc0d707820f142aa855909fa13dc0ac80a5099a06d4538828e9757268415b883297531fd43f14ae3929e25120a3c995028e09a40754279814a29e206bc0d709fa0b9c13c463b8c4618ec5718b5e974f22ac54649d5841e275410549c7809e265a0e3c1c7138e07225d1c99f0c462e7643d89b29733013c3eb4a8d901e2a325afc99500760f8c0794377835212c213cc4b10345056e0158126820309b40f640ef80760c4a06cc2831731035e1bb899f0aba266c2aa855909e213f427b849b09262e744d683c51746061c06b8101154a188c31d8631132a265c09780ef016a03642e6802f024d03be13c899b0392049c369878d0f42056c5af80ee97470f041e2883096bf00ac2e64101974604045af4ba3850607243dd8b99132d035e3aa828f042a035c0f84ba180a200ac0e34b9f8f421e74075803b13292e760528158962326841e88a5d16212e6e52883809517188c31d8a8a9733027c10340f58c4618ec57180f486ef0ddc24d84bb02ea15542ac84fd09ee26b40f1820f04ee06d25cbc043051207025cac631132d0dde2ae899b06ee2ca44cd8447133e021c4ca85af0bb918164ca85af0c092e4e451895f12892b8e311863115c626525c8c02f03910dde27e82e706ed2e3e04f811e971b1b5c4ec828303890dde1bb837b063212240a783d302b605625c5c4e700ca0472561c6390be113765c584dd0acb215c1e940bf817e15944cb462b8c562b0a5c5c997025602540914a7b87e6027c1d948b786be0ab453d88b6906f19fc41b4b89856e26825c3c2b7097e0c425c2c1ed018a07c25c1c2b1063104be0978131135d05b60ad816d135929b61af82c914d9054e0a983d2970312fc4d086bd121a1bca5bfc7bb155d2df648682e7095d29a64ca86190b81131e4d084bf098d142e4d2850b084629a2285c9a50a32142a534c36714d12dee084856f02662cca5afc283041d0c3e1878a0d062d2bee4ce8afb06fd2c9e4ce808716be14a457dca1107012b3e52883f51369285669e8a171a9628842c48a2f16ee190c6c68b251b3e1b246d785b1137517ce31885f281ff03fc06b81c493b3266c3118990936f27644db8afa93b326844db8da1144e2d5456747858c2a1e122a3c9b70a8d26fe4db8ace91cb26dc472495392a628522c2cb2712a616122c6c9b70b191bae4a986ea8b1f163c4df455f95ae157a2becad70af9160e56b858288bb2b5c4ec444f8b1e117220fc44f0b1e107a0f3c58f03cd236e2c7844f11b51ff6227858f0ff91fbe2c7844f0fdd16062c7844f0b0115e62c7844f0af115be2c7844f0add04262c7844f02111f362c7844f0f9a302a4e1c00b1385270600589c0945f26dc5174645936e19124dec9b7137916c64db85b0943b2c9c50e4a17964e285a2c4c9530b11162e4a98d510b152de65938d7c96ef2c9c6bf461b8c36187c1e84b7582f226b25b9c99b04fe09720d2c1a1034a0f324a4c94913352dc64d18b6f82f6083a5b6c1af03620f325b5c4b113ee)) (q (ReplayFast.packedGroup 6 0x81a662c17b08d932fe02f8061076532f602985b7038132ee26c8704996f336c59b4cb5934a20ec49c4cb38c2a1e6c3c8492386da026c4914ae58a5207b2241c52d129e07b2240c48109060f4a30fc5b70c3d277e4cd8b5713be1f6a3a6cbc70e9a2f2252bc737183d28b66c18d889183131425f88c08a27144c20348e19346237c52b88e092e72b5c6ca89a31136307c6198563198233546758d011a26349c69d86eb0b06367c51388a9121e157c48a891b124216146c58d9b1b6216c4322864315ca1b244be858d08ef36ac6d687f91b0a25ca1a3cda71b5223ec23b40fd99c2338c07e83468df71bec51686f899631d545bf4b1b84fe0834058820688d7268c58d84d1016611aa656c9a1084e12fc6564caf842e07ca656c0cd134d32ae1368b848a0736542818d82995309fc1034b1b9636268a653c8ad0e25313e0498c4e994b16443484be5934605ec5f24ca3843608544d74ca1842e05cc4ea49c9866a27241984c9f8eae1d641e84c9d89be326e027832a8bff17fc3f64c418b220cc261fcc8312712f5613e81a70ba92b5e620826d187d079e56b81e713f22efa0f3c1e717a927e65e38bc9176e27e264cccf919ee0d944ce44779b4e11dc6d4461f8c3e169264bca5d15b932564608c9394ae201a346c68d0d260f52648c1ed01d207ba13ac27505420f42277c52d09de2502647ca51178a05241c04c59810603ac03983868ba3268c29e85d0893f2eb424f4a4d9342231452688c898a30f4c3ff8085143331446298c59016d0e464d1839109be0b2c50c8462991b260c5e848dd9b2a23746cb425784ae266a569cad31335322e4cf86350be2219a644c6150f2132062d48c80990f1cd435c86f8990b021c0f64c8386ca2672640c23b13e52f5e0f989d303e907460e881d90b992dde4cf883b111e219a5a2c99d070e274c1c449e38a4e101a396c99b0e5a278c12d4b3989b61c124e2c9c51802303250ec9a1129e201a50bc36513090a6632782990c99154e131825e8a37266c0d38b38889b18cc3c3443790622d120a9c94f0a36154c22689a1019a10dc1bf807302a5162e2c58a1c8afb162c50b45638ac615f256bc1e717ad28765bb8a1c8b072ddc6c744e58b062b5c2728cca98ff160c66347b38b0633122c4cd4d0b11186605f8619132d18d605f8635132d09b613687b3132918ce05f8633132d2ece2f58bb295fb2bf44d14adf817a2b7a3ebcbb50fad03ce4ca812d175a03ca5e5c2ef079a2604532482f933a14a44174b718a5a2f2a3c2c52d17951b564cd87bb0f0911c64af847116e118be36a862e90bb065c42e4b6783462d9a55bc6150f6e1a0c33a4a6f897e2ada530ca6f13351c361b1809d00fe1c32176c2ed14c1127e006849e98fb0bac20c8a6c980b16dc602462b907a18aa5d3c843174d11de247847698f710441af82af113d308e611899a952b106c54a4aa5954a266a4c7c7510d661b64356454b888e152a3f5c2b9131e1faa579caf3110b163c4424c7982fa09fc1084c7792be24fa092c997024a278c08f4c5f85ce20c42038c5e98eb132c4d74c738832106c1e64c718eaa1e3a637c819055531b66a5858898d701344d4426184ca09844d74c69932a00e40794c678b5e10741884c658d6e1ab2631c27d02ea0842630c9a311de1fcc4714c5f96860c6262ec27f0b29316e13181f092a703cc4ef80ea8197031c06483cc817f02fc06589948dfb254c50b435b8ff2268a1abc35706b626ba091c9970246272437e4c5980c6019c0f84b799a761bae5bc8d490dd5311e01080190aea0a0c04988008f43235c3d08c4698af008400c87ff01262aca47ec8fd1b5107765e381dd179131260528212988f311c6244c55826e1a1c4cb4c5380de028c0f84c5180d601c40f84c4f8042006413f8800989b26542e08a290ca50e3e39c838e989729444ce82b706fd312601080190ffe025c05b47a19336028c03487a0988f266c03880650f4307c43d08c3c9773008400f8b4b1692051409b899516ba265a5aac9a11b0636246d08a27145e190c59286c913762d542d8497180d62ee21adcce106b6338a1abcce306ae33822c2c9710b092cb61d08d1e946b362c6d08b31144e360c5178a350c8636c45964c4586c22672621c82119712cb62d88b2c987b15d4141820c9877267c5d187bd90221ef25dcc07103dd2dee0d38bb88c4f2dec3138b0902122cd45998b5d017a2c742b74b7b932a2c7c05f8b0916f530d60a783d296a3302460f4a098b5e2d42233c9a309a6119c5048bde973b265458f8b7a942b1bb468189fb1a2e254c6958a14936b26d44cf4a37933e189c5ce49b5936a28dc43347ff842e1ffa618c5190a191186230813d08d130be41c883d07a12d664d0894f16b130b601c8310984f267c3188c1c897312f425c4c2585ce13d2404c3610a7e2022611c25b13be095260ec99f1076223c4c24c1b8662281419746a58d4a265a532c2c506be299260cc27f043614d404f820c98271b54608c5a30699302e4ca887b0b5e193a603ca5110f60c3a602c6d50c25300e0638c028be709b4131848b8be6266a243cda71b52121c2454773982a1dcc60b49ff862a27fc18944938936124c0e242b3897e0aca02ac05500b203aa2dcca510b722672601c09b13552eb605c80bb079911de23b848d13460f4c47c8bac97fb29444024bf196ee) (ReplayFast.packedGroup 6 0x23346808d2b1212128c69e8cb90dd6162448a85830b16246c3488a34847f26542f8828d108620ec4ce8c7b05ce168c31083df097e1b4458e856f0b1e06746db823f0f3a30041a6881110c621840fc8cb90c9a3514223854b0bde17b42a6885f0ad630a446183cd0482057c1228ae48ad70b7469a81bd19c633345ed8bed1386079c5f38bf9138a1cdc6068c2113a211744f389371bc237dc0ce819913461bfc6ca8c37123e1ecc66c8cef021636144778bc317390d363ce85a307be0d3460280530ad6265c63d827f1186147c12982408ad715d4391871d0d1508fe4ce85f1037a0b9c4cd8d45185631ec1ef84bf19c60b7469a8ccd0ad627dc11f88c313020f34521815f135a136c3ab423f817e0a34421899b033a06644d186ff05ba34d40de8ce3097e17c41738c2b133a20ec6a28ccd0ad6155c2ad8bdb17da270c2b7858f03ce2f9c5fc89c509c6168c15b86d1130637dc6ca8005132e2ccc2db8b150c5e2d744318cb9083e11745e889e717c62fd46078951186e247c11f868b02fa1d7c3b085ed0a9a18341418a790ffe085c10d8215045a33f42448c1b07b631d23abc17d0d1515ae5ed8bed138615bc2c781e717ce2fe44e284e31b6e20ec4ce8c7b07be260c39b8d1f1a16320c67b8df70482230c5d28997160e2bcc3178743112a32e45fb889b08ba303c4a88c1f13ce30dc61986ed123e158c4fd87b3198232dc66a8c011a0633ac68b8d011a56128c69e85890b1625ca120c98116da12b211fcdb707be26742948843051a1b4449b8de11906136c5b58981118601fc4cb88031a8a18bc65c87b319b233bc0858d85086a07b411f826d0c6a09042b58574847f08fc59c469192421612309c7ff07a602140fa4599933a0b844d183e319f60c764d088ef14790b6e1dd89db077906f616d831d1781052e2e68361071505162cc89a080f3113c0f38bdb17ce27045fd89c509c6303444e8c37123e13940de856318660c84683899f0c261a4405f8321000a01e45998b070af226540a2875700f22c1c0a589948eaf26943aa899b04fa2a8a348c9830e85184e05f8bdb000a265c59a89830e8605342bc899516962d245dc82890276013c1e9816f13ea26943aa899b09b2069c0e680cf14f101e6686804f064200143aa899b07e6027c03c853f13ea2c6c56f899480f3027c1f983210eaa266c0278289000a13640d38d0f06421d5c26c875513360014309816f02ea24fc1f9804f000a320c2f8899d07be0b9c366832b067e0b1403c83d28c270c843aa899b034e1d5c26c83f3009e0a240e68a790d22033c1e9805b127e17c42db861305e61b32687c99515be05bc2e780cf039934364d289f502962652684c2c50655341e38d87110d15285660a8225182d1a4600c87fe86432fb439b8bf516a106f65ed8c7f06420b844d18a150d2206f44ca4691934223bc51e432193061d0a16ec2dd06422f0203cc3cd00f2300a0dec99d03770f8c67d41b9833a06640b18161118a2a1c4d0414d817e265c59a81330af1052e170819d134606640a58bc1150e268425f840f09b20b9c25a85590aaa290c0dc81bd0376001429f8c1b067e0cf419d888c829702fc00282cd05be14fc26c82e7173a2ccc2bc8b4b169205140a5814d02de341c0dd81bd0d222c9451e833d07e2103c25f84b50aaa2232683c2e709b2341c2078a1f1952232a683c4d9148628f2654c4c5095d285658389f5160e285416683f3009e2c924fac9f5059a2e761f9804f164927d64d1819d03322f0454389a1081e12fc4cf89f50e3e1c440ce89a303322f0454389a1097e103c26c82e716d62e724fac4d905ce290c3458b6b13ea1c9c5cec99b11ef188c47b47e387a230bc3f14b2589b20b9c1954a159a8a267c6f089a51bee06740cc89a30dfe36545e08a8706420c746c28d3519c627946668cd919de36dc49f810b990620ec67b8d1f1a16285207cc0bf021603e459a8b490af12c260af815895eb1ffc53c49e99bee06740cc89a30dfe365449f8c8319ee342c68189e9199a36dc66a8af51bc234644fe86fd144228bc3218b250d9226ec2d88daf1b3e2fc46368d3d1a5a342c6894b07817e265c5998b5d0af120d63ff82108adf02fc2b78b9c817f2c1c5848835017e265a52bcbf71812295a170c2d905c22f0254ec09f1951293e3d98cd88f4315744048a3c8d1f14fc1b085190bbe287c34743b39336183c49b875b0dc228f41ef899b0a7e145c4cf899d179e20241b08c7b130a1e8404483f5079a02741d949698ea21d4c1e8422d8b2208b45a1496582c207ba2b7c56f02122d7459a48f78f3a15d2317c8110c5d10164d188f717820b742024603857e0fc419a45f9834e2a722b5c7bb13350ca63558a4f0ad50a5e14b83290bf2259430189689a0b0adc4ce4cff8066016418a4cfd806200ac18a4cfb933a0adc59345d993420f4c15a85d88b4b18842d24cf98596151453d4cf593361d544c84cf3813e2842674c563183e30ca673c35f0799339606783d299c302ac1034a11876628441da4cdd99ba24e266fc4a30dd52b5e1c0806f0711158e56b85628abf2b5c2af491f95ae247a4e8cad713a1138e56b84e299bb292c49f4cd7928e2c2a669c99d07a61734158838699a3185c43d8872999f14b449f43b7812e0eda665c3e31339277e4cd855d13bd3326489800886cb0d944ce4cc780be)))) (q (q (ReplayFast.packedGroup 6 0x33ac4d34c718512147a619c103135d30b62758a86869f0d3c6514c1380ce028c5ec47e987ea1fa25b9c99b017a2dca607c33905c5300e0ba897a93bb27746d44bff8e862fda5f4c74311512f9e2e683bc97c725f43644bdb998633525aac8a903712d1e6758b39934e344a598c2bf06720cca440c283110d0ef61de83b9057e22022b1cc330ac52cbe1e9859105c52c2e04f8b1a95e731b45108bf11b3e2bbe6d785b110052b9616282aa95a327bc4d347ef8fde157a4dfca2117e22b444df49dd891a123c1e942ed809202ec176489f913e0f32289c09f13b90fa613583e90a252b7e05e82631331246e48a891a952f27744cb4a75982a08a460b4a359546221a519c005110d024e04983d2945b1bb45164405880a26824ddc219137508861108ab2825f04bc0934a2d93f61bf2515c6230c2e2b4c4cb49f590ae20024f7cccd197225d457749eb994629e24f4c83710ba16d433dca330cf526ee0498210936f0ff42c8486187fa0f522e0c42710c2170247ac03711e9227e2cb889e88ef268c6ca8d9b08ed1ebe4dd86c88a8f1ebc2c189b70a8e28b24e1c7af16a915ce64c87af0ae527063d78b30817f2f6c05f8b46937f1ebc4df491b9932246a4d6cc9913dd1bb664c86ec883f02fc20f48db817e2f6c46d47fd817e1ff23f7c0bf17b61fba2c0c0bf17b616022bcc0bf0af1042605f81088e872f6c3a147cd97b602fc3e649a997b6270a005cbdb00162fa45ff46438f5e190a364c7af0d91269e64c8d0092e72f6c5f3495197b62f8a481cc991a0523d601f89a8913b268c36188f10651225631189b290c7024c08f486196020c42401c7af137a2cba3f8c48107fa240a3b2c52d0eca2bea3d0c173042e21fc54b820a8bdf093c12985ef09a212ca3b5c76509051da62e6899c8ecb021c4ce44638902118a3b0c54517c91d7e0e881c88eaf2f6c05f8ba50b0108be11789ae8e4723d42b1471d934a253c63843b587ea223c1da469182be2b92345c365070d19560398059186911f61f8847c8c1b05ec53c45ef8836106440e4599981e25422b5c28304961e2a0e8c1cf03a206d2283caa10f761e42224c515134a14b453a8a5b1275109e2e08a2b0b7d0d366008c0d113901e603c899e82bb266c2ba815d069910164d389eb08910d363dd899680f301e44ce42e197e2367a03cc0790d1e2692146c9a5081e269429f8506847f1074188415d81b22a742ba414587c630b203cc2e100f205744ce89a3063a0adc29484bf047e058c146814511f2269c207893e828b05144d182e100f205744ce8bc1059a1fcc3f8834d127d0ece4cd827f019609621a6c7a107650a364778909119908fe4d182e105ba06f403c814502ba267414688ef127e1e8411f428d85c201e44ce89a3063a0adc2948427127d09064d082b7084d08fe47784e9059a1fcc3f883b282bb0b844d1831d097e05720dcc90f0abd05760a2807905c2268c002893f0a2e05745e082cd0fe61fc429f81b902ba01e449f82e10eba26743d0899a83730b9c4ce83610f4229ec4cd89970eb62f3c550848b04da06e400c801b047d06e600287ff18a206e40f9423f856e0f4c2c8848919fa294419983f51009057603c893f134606740cc8a8711f2267420789a1056e057203ac09d06c601d20a2c079127e0b844d18755133615744ce88090ed605120aec515134d0496310887b102221aa085c2e7168626bc265833481230adc18c40799086268c03c8c9f05ce0f7c3aa899b133a320c170831d097e31ec04889950c421eac2d1810b09b62dac2098981024a320c4218079193e1d544cd828d07be268c170831d012226543d585a30c421b4458a88610eda1932092c99704fe032c601851f088e014c32688611825042e42189a300f2327c4ce82e1063a31ec1ef875513361a2c0be823f017e1a2c641884300f21d544cd8c9f07be268c170831d01222c742b7858f133a0b9c4ca85a30f56188463d84bf056e2f6c00281630216268c170815f0639042e5e5815d024a042c4308be30c9a32342238c03132e2ccc5ae841e847f08fc05f8c83108601e43aa899b193e0f7c4d182e1063a024458e856f0b1e26542d187ab0c42267463d84bf056e0b9c5ed800502ba0494430864d088e1da4601810b132e2ccc5f18b5d083e323211fc981079a2db44d6415d932a168c310887b0c5e19344cb84471805042e0de8ce3108601e464f8c830eaa266c1ef89a305c20c740488995199a30ac58e856f0b1e079c5ed8be713822fec4e284e31802303444e8c37123e13944f3899d05ce35142d187ab0c4236dc63d84bf056e24dc6f082dd1a6a37dc0ce81990dfe36540028cb9024a1ecc4308cd90c9a193c67784470eca042c60184051b0a265c47788cd120e24146648b0a8123267463d84bf056e0b9c00283e3012219544c083cd16da290c26d868b02fa26b40ae83d30b2200ec18d412582fa18846028c13132e014c04f83f304fe31e4092851f00e233fc06583d3035e104c06289ac80f30b844d18599063a08fc2cc8b1d1076347c6418cf7126e0a6c3ad8c2b180233346db8ba51a8a0b7469a8d0b037a338c5ed8bed138615bc2c781e717ce2fe44e284e30e6e30346108c37123e13944f386ed13f637841708df713462bcc5f1832100f230cc4548563121e31fc2af8cd9198633bc4f48cd51a0636146758d1711de) (q (ReplayFast.packedGroup 6 0x16c440145e18ea617826d1caa309b226744c38175008e29e42e687ff05622d126cec0a1013e217a6cccd9511aa365a047c7ff011d356e61b8adf1851354e4c08d5a941f0cb45078332935701fc4d54209978e2f2457b8d5281a7034c059820892f705bc4bd41c7815a02d40e34d93934a257c65a4d9199060f0c4e74d8f815e033c1044d8d808e1d126c3c9a50aba14125a6c99b04c62d325aacbed18021cdc5aa4d8195363282519ca3307a9345e5518b6f1a2d33463de8cd088cb05ec2324d7f999228626bec7bb10c935e60b08d79088535ee11c8ab29827304c1064117822e0f926bcc0d1016607326bbc32f022f045c1954c598f3a31626bac623150935ce166832a9a830a0c6a04d718672306a6b5c8a31345313641b8c4c8a6714cc1074b6f867235aa303cc25134517ae37689fa87d315541f445d18a5e086c106422b86720cfc115434982de0f4a047c08f156508e63ff834919450766144804f09b2268c2e882c7058205ec11c8b6f1a221ffc0e6860703b217ac1f78ca29adf2bac3a683d49adb1e6435e86f8845708c41154d6b857e0cd26b4c289130d359e185830d129935962d18c9699db33b453c4d6396a60f426b0cb4310620c626afc54308f923b633a829511d928663ff8a1907a504ee4cb8863027535762a282cb1989356e58483cc9aab1e746aa4c898f3a32226acc2890f9d2f7e4d1817b17bd355e68883cd009a17526aac61b0f0d354e0e983d29a9f0a0c13e8d4e9aa3011c1974af3998232dc66d897313c234ac4818a1315e532ae655878c9a9f1e7430a87889a9b02241774d4b932e013c3cc844d12c5324e4d084b1098a230664988c0843f087c5a1433787a6164402383369a930a242ea4d47933e223c31889849a2306ac6884d43816603440e34d4182fa1c7c0e042358f320402118c23504620f4a69fc16f042534e65d28af09a37265c02782891a3534de48289b09a6336dc2d8417182e22f7a47ec8fd1b4d34be4d086b911e2231a09fc115027e0cc250cc08114310e9e262880687430e9c1d0832a985b014c60d48ed91d623b461645378a6e11f2694c053009e19c24f7c9bf0f6627ba692c2cd06612dbe29e8b6e9a471e644b4878696a32fd45a8856287d3130c1f44af1910a2f4457889509a430fd43eb44e7932e22bc2734cb18aba02f46584cc9842e332268ec115027e272268dc99707e6144a68cc1a90955345e4438d15808e0cfc60d4d1183460f32664c1610fc132c60d382850aa532863aa87991471296e49d8a5b0f1d28e63c38a390f191136129844c99331e6c62cc6230f0d307e60f891e94571ecc51549ef99b227ba09dc13b07a5280e2b78a02829b265458f814c987333bc4814a03910a2f424e8cd8312e634ac50186fd13a115de6668975199115a62bb8568982b14fc2cb850c8dab1b544cd4199832e06622c4cd3b0b11300e63f8cd893df33bc4f74bd385ee0bd44a64add95422b72546ca8f151a0f423ecc51906c21f6259cc6fd16712eee29f8bba8aff14fc60145518aa215fa55bca8717811d064cd87550f362762333c3610ccd1a365a5868d16911cfe39f874113611b56084856f166a2c7c3cd86d494ff04243fd4a2b99b2280667789728a8f3364677890313f6151a2d9c519010e07c22a3ccd512e631d4695854686ab2fb45fa889b19410d3e6968d3c845b328c1aa834e845708b41158b4284730a242d9422f982a305c11c822e93a3344c64c49ad932a31644ce449f8026005424f44e593a21392271c4e309c911764e8845c8c87138c22e45778c8615da2a8c6430aa1240e48189ac938f240c68c49739206345a0f3c1e712e5247e61c891e92a32f4c4a849938c6a28aa3b0c76113451a3e34789a48dc30fd444789c7065d187e370861e924718c465848b7916e2672487c41514fd204e1798812884b10542124427884e26522d2c8110b4915ae319856a86530ca44d14125824a267a05cc0b9124517ee2fd89a28fef2adc4cb45bb859a264c3fb453180a614c22a7c053132616ea292c0530a4909d6166854e8407080c13a455f921e157a15ec997025a280203dc07b12dd0aae15e82aa89cf16ac273409980fe0262687c09f1565326669e8d271931343666c8cee9a0f218c2c84d03810a02da62ac7a30f2e1afa4eec9dd1b4d2bce37e8d3d15e5218e4cb8c5510c534061038067041d33fe60f872299fb300452b434f869e1ffa4f4c16303d906664cb819913d133b600287fe8f93170c3e44ceb8a7e28d2638c61d0c420f4233dc997106e19ec41f4b3998da26fe6ca89a31342360c3fc89be95df1d0c44d490f91b61cdc48742a3854620da364c5b10d912b6e126820693df240c56d8c6c885b10b42c449a7814219da0c0cced134d05ae0c0816b135d25f64f78b388d9319142c6864312fa15dc364856892c731c44cb48a199d6157a37fcda71b521bfc247848d1141144e2898996845321741ea4225982a305c3b98229044a258a4e0cd9f1382289c6c48d850ff22bba67bc5831b3d1506029854099d72fa44874ce3997233344ba891a9993335463a4ca18e6e307a097c12f132d0a3e31982530ae109de13b828e8a8f34f46898c6d1a4e162c5bc8546986f30dc48f44819b4e12046d447a199421e8261ac05b18692f465e8895097070ce45c14c9998da34ec5f886eb1385323604b821298eb) (ReplayFast.packedGroup 6 0x13fc27884f70aba266c4cf85550ab2026c369802b013601ec06e8017007e021c10c8cfc807f02245d6803e80572654311879d0f7e051c0ae80ad013e30f42e881e3045a08545f983c10b9a20c41f9802b05ce27fa015c0330056047a01fc4f709e2021c06281051b7e13fc01f83c317e500fe2d5808907a60f3401f8120818b02b406289d4820b021c27f84f109ee275c1f18381070a05246e080bb0072070c3df810518d1070e0e1820d03be03da0e1c12d1001051e4cd899f0c46263462c875d12d9026e06e801709ee026c0f1809f1565026e14484ff09e213dc2aa855917e60f040e8809b009206ac0e284cd013e328c559409b89fe13c45f9828909ee15542ac809b009e07440e180ad0b9a2acc10a8dcc826f02b405a81c2823b348432f40ff809e266c08e8a97023e18d44ca879d10f635d4605896b026e264203dc0dd002e13fc27884f70aaa156407f855d1336267c36986cb091626541368b29028e01ea07fc28912f6027c55981e3042a2fcc2e680431b9903764cb80dd01b2157427f84f705ce266c4cf8631130a0fd46a384d91a2e34541418be7154a0584495882901ad03764cb801705ce037436584d901fe01fc0428d1101120f340268745016a164460d40ff932e037426c855d13361e74173899f0c62036427f84f109ee287c5f983a709fe13c45f986cb0aba266c4cf8631002e036427b85550ab2287c0ef8ab300d2022413484d914a20f6c40283f5013a0f3468883c5072e013407f810a84d30e040a48268874f0e9c31883f51a2a0f0c68b87ff14fa1d540f843a7900a29442dc838105720a3c629899f132e18c40a48268863f2fcc1c08149063e0f4a1acc04709b22ed460d8d11069602746bd428f9336328450e84c506ed09a626c879d05ce0ae415b826914fa353c49583a706ed09a626c82e70d2e34541e940dd8aba266c4cf89970c620b9c27f84f109ee265404383e317e60e040a4835909fe021c27883e307020adc5f9814905720b9c2ae899b002e15542ac892b0eaa201c262828f03be09a41ee84ff09ee00e406e844d15aa01a41e680a504151136044870d07990f76189833d03690d66552828309b21a5c18f8d1507a50c7e00c806910010a3e5c28c53175e286203dc4ff09ee01ec1e68089014a08644ea4147932a0f8c01c894c8203257c5ef40f589b20fd4370831f0fae0bf456b4017943e0ab400ac0170022005444f40e9802e004400a889e81b313fc27884f70aba266c4cf85550ab2287c499883b1086211449b899d153631644ca81470d92265c6df80e9089a1e6459481010b66058c07a8799133a2ca408081631b7e03640be80a515ba0f7c1e682ad07c60e0207acaa5051e291c5618add07f211dc0be89a316261ffc07880f507ba00dc651835907991136074855d133e24dc4218845028e1b244cb899b153631644ca899d126613c427b878d0f0e0364561817d0ba61ab40b18c8486b3132457040e9933e20ec4ce855d133624dc4218845153631644ca81470d92265c6df893309fe13c427b8559143e09b43c68787089a0a0c06c8ac302fa0fe404f86ad0e2608340b189a1016203a410c821b0fa60f4c2d584dd06b20fb401f84b9079a10061578444828f15744cd8937133e210c4228a9b18b226544ce84ff09e2021c1f18bf315f60ab40a3826d1472265c1768dc0828f267c4ce84010aba266c49b8843108a2a6c62c8995010e13c41f18afb055a0ae467d84ff17e624a449985550ab21a6c0e883c3078e26541f1808713361e640808b8502c60f4c403863b00762e7c0a38055098a2a9401681b513fe0a0c26684a903891a6e2268a3901da265c01c8dc0880315744cd8937133e210c4228a9b18b226544ce8087107613fc27884f709b232ac26c855d133624dc4cf8843108a2a6c62c8995133a021c41d8929126613fc27884f70aaa156450f8631147229844748ca10d361e7c0808283170a16cc10c82151312058c2008c7b0fa631445058dcd17b202740ff8dce880308644cf899d010e2e143e086311342293448488750d7e201c20088890572328c4358d9105e631445058dca9957265c02783f31b7e36cc04482ef1b8e0cac1628bad1a9634441e684e700820a0c65583d29b9f34440e04dcd89b207440da8651069612a460d4dcb8696306a6e4c2b915f51f4e4ce82b51b210d664cd878d089a0a0c093435180fe021404485bc80b7016c3e9422d842e0864116835106b20f4a46bc3d30b220b044e440a794a226742e68bf30712235c0534dc79a3a273c0a7811b139137161a18ca2932326443c582830fad370e1e182bf162d21c635e8a1c822b04544384d8b80da36926a6c09d012e353204dc0950136362a24fc09b093d37066df83c71b1536fe04d849e9b7b2b5c4194d8b81120f326b4c94f15c9326e1f98c9a95cb20ec5c9490b921612c2364c6c91335282e14180470d2e0f4a364caa10b3911de3628adc865b36546c58d9b08ee36c436442e589b2013c6b4407394160cb2037c2e515c9018e0378063077101960398065077136ee1e682e51b7306946354bf3933a2fcc1c14da5933a028c5f98da49b6b05f41034db3803e006404a85cd077136b6031806907053696051806d07052c3e1e88b0f153133f61e38095025602da1c5c2b707152efe2b7858f177e2f4467e42c993460b2420c87609007))) (q (q (ReplayFast.packedGroup 6 0x111c0438604822f0bbc08e40e982c604bc06c84f10aba287c037813d126a045c00880e8822f0f34024813102c6266c4cf82ef09b2045c0b889950c0a01ec144811c82e30a24062415593460f4c2398170829315744cd899f0c6e18e452e806e825f2674037855d133603641fa899d025e267c4c28623132a13fc27888ad1342021c0a483cd0092267c2ae899b01b20fd44c286370c7217244d181ab1a9105264ce82af07c60e02097c55d1336267c06c83f5130a188c4ca86370c6218d427f84f10aaa156450f8bcf0f7a00043f483cd0092052445588b11342268c0978a5f02aa11bc1c6414980de2672097c187030a09ec097401581b213fc27884f70aba266c2aa85590eba315c144899f0f7a0bbc02780150fad047602787d710de03fa034c38307e601a2074cbcb134103165d683cd0092139a037c0e902c613c427b82410d7a01bc4cb80c500de265c2aa855904560b9c1f983e4818b07bc04283f305ce0a24062406f81d2058c2ae899b09e2090435e823501d2058c27882410d7a13fc03780851b4a25c4436886f016d01be0748163143e056427882410d7a13fc03780e902c60b9c27882410d7a13fc2aa8559035601340e180e902c60524026855d09b206ac3a28a1f09e2036427f84f70aaa15640ec84d913360b9c4cf8631088e021c08e81e303be15d41bb82f91835077e26c874514a207441c4411d933e18c4326811d0dce353a0ecc1d117e5070e4ca808707c6112c01c8bf31922070c10d822d03b210da037c1df00fe2a24156806e83bf13fc27885550ab22fcc0f7822d03be011c0f2423584da2ca40f641df89b20b9c60d41d982aa1b32074ca1f002e05640ec807f03be0ab407441df879a34441ef804d0aba266c50f84f709e213fc06c8007132e005c0a4899f0c6205640ec8b29010a01fc043899503be24ac17384d90aaa156430782351336267c31884d90e8a0b9c52881e30aea0ddc5f784c5100e0ae40e88388846b197c4d983f514860b3c649860683c70b9c14186970fae281465241df85ce266c4cf863114fa35d434b81df07a60ac415583cd009a329408e811b17b907660ec8995002e001c4cb814909b215744cd80d909fe13c427b85550ab20b9c5f981e30eaa07bc68a81e483c7266c5f9879d09b2267c3188a7d1aea077c11a8a5103c508d632f83f5111e2f9c0b7875e83cb085c2e641e38d2e0c7a0efc2e709b234520ecc017000e265c0a484d9143e15744cd899f0c6213fc27885550ab208d40ec81a907c60b9c5f98bef07020ddc15c82b1098a12ec14788070fc224ac3ff8ca314fa05545da41d98aba266c2788017046a001c4cb899f0c6213fc27b878905061a5c26c83e305ce345418f41c38aba266c2788235029213644cf863101b213fc27b85550ab2351c4c283f51b86070c3aa80d70fc22f143ff81d11b19070e53e815d17ce05fe0b781c9019e29e20aec4ff09ee15542ac801b008e2ed43288d4d13150526278855d1336267c36986cb09162654594823480d303fc02780690fad04f64d0849b08023442098c99b133e18c44c2866f154900564cf83f5159e1fa44c28bc5191e05fc0aa89af099a07144578a8b07a5001e003899509ee021c00a8105813e2aca00ac219000e265424f85550ab2287c0448215042e086c1168105055a005208ac995055a0ac45d683d30b562d7a082c5bd132a0f8c5d683cd18d200e409885ab10620ac418d40dd8eaa2b8a01bc99507c60e041568036800f03642ae899b133e188c003875d12561e7427b85550ab2287c06e855d000e13dc4cd8283133e188c3ce877b188e0b9c1f980c481bb15d40d48a9b0512315c17380c517de13640ec83f5136a0b3c64940c58d2e16441f2400789fe13c408a899f0aba266c3ce86d7050631640d489d9002e036427f84f109ee15542ac809b14a209040628105002e001c5d28a1f133e13c427f80d9002e15744cd879d0dae0a0c4ec8c590352026c1208087163a15bc57884f7018a36dc61485550ab20372082cbf3070207bc6488149133e266c3ce8c5903521ffc0218104822b02141e38bf2820b07440da84cd1719040610b8d3e800f13c4120804f01b2267c2ae899b0f3a1b5c14189d918b206a404d835110fa21dc27b8d49000e04041b78abd059a2e72003c09f133e21ec1a88087088e29442ae899b0f3a1b5c14189d90c4613fc27884f70aaa156400382bb0d2e08342e885bf014e08b420e8313180e124c418837b00ae0fb4204410193461afc14184d9115e35042c88d2511c50376492899f10f632e422781e717da2fe41a68c370f66002c4e2864305062edc6858c010642158c6608cb719b625cc4f086ed01ba35642388b930202010c5f2813d0ffd03761418697010e2c742b787fb133e21ec65c8d0b1a8a347c1e48abb013e029c69589fd1346365410685d115ee34f43fc821506ae1d0c6368b550b1615ec5108c7509461bac2c18d9f065a16146718920818b266c3ce86d713b2253c4a280c503ca343a062c35d10fa21dc5288283133631640d4879d0b720e0415c8807147a0c9419389b1054e1a5c18f88970006010c5438d491345026e4cf86230cbe26cc1fa82f3173100de4b7838507020f340a483d3006e03ca03dc99b133e188c4c685e7187500fe6df83cd11ea17341e98115139d00ae4d082b71959005e03d80dd01b2) (ReplayFast.packedGroup 6 0x110a356c1e7174a113a34dc99d132a0f8c441437b85ce35821a8c37b06a119be3de8b0e82771a1c09d45c18b8226522c0c581177d00460088db88ccf35544cd43258f3a0c920c2c185133903ce07989a080572294015466589be357231dcca1133518b630a8d7c8c0f31644cd45d99932266a2e8c667134916b633389a48b0b136c48b4571934a250452a878e830f061c4cd45639286269208bc369022d14c60418cfc8a4b104c58444ff87ea35ca278ca3913350b5e16b8d3289cf02145f944c998ee2692260c01d0032082225cc023003e0822256c283040d12a64ce82b107862d1224fc8451591126e01e80ec89270a245ca8a7c88ef196c2134471866a00c4195446f83a20732235ca8707aa1fcc5e0444d897e1222225c4bf16d5053e3ce814e86af241c4a58356845708ac4ce443b914631da200c7d913390a8e4d08ca70d6a232443c82a287db252c66b43dd8d72114a1ebc02710310e9e54388c6871b07240d28ce4871709f45e6436f94b626921acc2f300d10d5e3d8897686a30ae41bc89e9100d0d264af8549134605ec6634333932a03c46bf42c7906e0b1a196c7990c6633d2193c7c70f921492192c26d16ad0c6e0ce82aa85d70ae41c042d79a6a0f3c1eb42c7908e212433c42ab932e20dc1ea85f50cf10a3e4cb85b70c5a216a13dc755129e2502134c79d18ce1bca08dc11b168908d64ce82b7105d08ae156838083df011c0e241e58d6628220f1c08503dd077e0eb845283b70f4c0ed845283b3171429841cd834e136413e81c38e8a07240238348834b072401781c0830f15d45248570830b02141e3838482e305f40e0407389be013c0398c9c82bb0fd44c2415995ae30d41c441558f3a1b4c37a414f8da6321a0a5c9a10d7a253c43c414993361d543748d22828f29744d2413d8346108c259412f897e103c539411d98de0f3208bc07d12dd04564d2838706fe320c29682070a92250a07fc99707e6047a07ac99d07c600ec66940f38d7a253c46440e9879a069402681cc812312fc04840d99a5a284c37e8a21145e15a43d785b11b5e367c5f88c6d018b0f2469e409b8d6a16b2044c99d06be0ab41c3407b87ea20344e5833280df24342604069898a12b2024c3f510d500fe28c8b8480571f945d44007933a15744cd899f000e265c3188049005613fc27884f7007e0a0c2ae899b133e001c4cb863109ee1eec34b80d909fe0bcc254886716ee0fd40ae8be680932a9449a806e807f0a0c34b84d91a2a029a015c02b0aba266c4cf8007132e18c406c84ff09ee15542ac880512d60fd46e1803f126a01ba01fcaa50f760a0c26c8a0b19d634241ac40378baa07240178afc805713dc10c80971565005e4d182cb08d500563ff83d30fc202b44ea4007933a13fc278855d1336267c50f806f000e18e43118637132a29741f18087134200ac31d85cd0715001e27f84f1002a0f8c0438385007e0224003801507c60bb403784f109ee287c00b83f7079a16f415680371342228c63e89a2802f00fc0448007002a0f8c03784f109ee287c00b8049007e022400a83e300de24d4278855d1336267c36d86e90f0e09b45c2894d022a00ec0a540498b9229744d189a100560adc25f80370bb20bac01d80f2807f005404184ff09e20f1c5f94015851201bc49a80d909fe13c427b855d1336267c50f89950f3a31646ba89d9002e01a427f84f1002a022404283c717e500560378995133e294401f82b71342228c4d182ad0aba13fc06c8935002a266c3ce89d91aea0f340248d4880d3197c3d3809b07ea0bcc1f28db309b2013c195837705f203d201fc0070aba13c427f80d900de287c49a80151336267c6ba879d09ee15542ac8ad7071202242de80371342228c4d184d314d607441e68049171900de25f8bab06321224451814f02a9005e2ae84f109fe03640378a1f126a00544cd899f18b21b6c6ba85c914ba1d9c4d189a105ae134c15b84bf136612c452885bd15ae022200ac99b126a267c62c86db07ee29743b389a105ae0adc4d98a5114cd001e06c855d000e0fdc00a80171b7e001a00bc995131a25b200ac0070aba266c4cf86231b7e2652003c0d909fe13c427b855d1336267c0038089002a18e431b8017143e056200ac0371336261414483f51b66309c0278095152d001e06c84ff09e213dc2ae899b000e1b4c0a3899505de005401f855d1336309c06c80070da6051c68d8994807f29ec5f582c5078e34445d6803e802f058c00b815f14ba268201bc1a307f2266c4cf89950c0a188c3ce896d10f62e8c2d7814700f62614144864f0eba0bcc36983f50cca047426c804f0c7900561448696800f04bc06c84ff09e215744cd899f143e00540038935026200dc07489a100d2287c2ae84f109fe03640978015000e24d407489a1133e04c409e82ef09b2013c6e3828901fe1f5c0a480c480d326543028ba31aea01ec14482f3022e01a426c843b0fbd05261578dac827b26840d58bca81d304c445189a3051203a409e84a91a2229b44d1413d89a60bbc64d8dc7058e0312074c2890262266c4cf899510f635d404d809501fd00de22380870c0900562ae899b133e04f40748149051215744cd84f102c61af411a80d909fe13dc00a81a9028e311c34b8036802b03a427881630d7a32440f782890d6a04bc06c855d133e00540988116827b)) (q (ReplayFast.packedGroup 6 0x26a420a89ef04a6092c12180bd0192031c4ca8b1d133e351440c8c730ade26946f089a30b1e20ec1638d930992079c600899d1a161d742968bf90e6e303461d89c5184232e4666845d05ce25d469c89e7174a0c84376891f0f6633646778973018a344c2bb8cc10e4622a407d84b90b9e03e43a140fb94720f9408980fb166a2d2405f46739666265c6be89708663164426f8d5110e10b062c882c1066118ae050885e8a730ce449240b5816a07d405880cf0ec508ae4ce80870a3208aa16bc111045503664ba86ed199a365c2a3857705ae344c50380d88a5f333407e89e687af333407e8d0c877f106406542c7934a1d6c6c9429d8496115422d845908ae106c20c887f198e083c10385bd079a019c0138c4084a3215433b4211998228ea0efc86b14a626ca0c1c99f10f60efa0abc1570eaa26943bc87810efa10544f78253049e18cc20b84230842268c065881d133e265c4ca888f158a267c44789a10d7a1d440c18969185e219c1678169118e094454341838d7a2d4c0b4c4d916f9055e0ab8995018603044cf881902e1055e20a89ef04a6093c31982e7133e05c420b84230842032c4cb862b02ae05a441c8a9a82d3265c31589a102d20a745484169932e223c43382050efe2b144d1879b13420f4416784d9095e131435e8d2f118e23bc543867b0b5208ec3784157933e05c421184210196265c20b82e7082a27bc129824f0c66060c0ab8a510846108406589971966108c21080cb049e092c26c816883072684632862b111e268c3cd8cb30f6e1f040c18c2f09b2077a0c1c79b13422014433887710fa09bc26c84af170229bc0f58a3f12aa060c54f41df895e168c5c04183859e0f420b8c415134a364c41d893482d3265c3dd817d04220f5c6a04157933e108c21080cb132e18ac44782e70f36094c127863302e2108c210881d0f3618cc0658417134605f417389ef1342094c127824b0ce61b040c18c4502ae2dec4cb8ab9082e268c20a8053004e2064663854902d2239c4778a87106e16a432741838846108406589970c66267c447880482e305c426d84af100a21ac61781eb170105c62118421103a1e6c31980cb132e2ae44478417134605f420a89ef1342094c127824b02e2009c40c8cc70a92077c47387f507a221ac0f584d9058d05c62118421103a1e6c31980cb132e2ae420b89a3082a27bc4d0824b0306265c4d187f50fe60f445bd87bb113a05c20c1c52f150e060c5bd452f884610840658997111e105c20a824b0c66239c2a48cc710320f7c6178804858f2e0425741df932e223c47888ef150e20dc327859f185e20120c1c7bb033105c62db867a82d3265c3f982c682af268420b89a30ce61adc0be841509b6233c2578171039213140b4802703be232446388190a5a0ae402e8cc707060e0429c852f02ae060c4d748db91b61cdc39144ed958e265a108c05d00be01840e481a5198e084427680cf1b162fcc5b2838082e331943398170947715dc68945cf842e173a51cc339067e314250acc0114ad10ce219843503d905860b08cae89df15242774a0b871a29e2087c10f00520f32504c17d131d11be1e383c308dd27be1278253126527a64ce85e18b9a2fca23bc9950f36267c42285e70bc211dc4c245c19536242435e8a088a3b07440e144b7888e312a1ecc4bf09b212da18cc99d0a3a0f641bf40b5816a02b43b1431586322c0418a40d18f121702059c0d101661d8a18ac315083a196432741e58db207924ecc5c910ad18ae2f3862a93ab16bc3794991810e1a445e5498b8f6e13ea4bbc2e709b234624b8cbb7132a2c745ae875692df06a4255496b834e35d44cd494d8d7a1f220a4c843108a266c54d8148918b2674296894f17122bea234c2b9056e268454388a3118905ce0b984689287364c4d149359506268a499c2e719751dce53a8772925336044cd4443888605bc06881ca924b0ac418b45db897e176a490c6ad1a722fec1a64917948a1bc2486c1090ade2ccc1768b1c806f268c0bd84d30592025c68880368f4b105445187a4920f267468583c915e50efe3de886a837706ec4ce408b86c217341df406380c6022a47ac2f309a212c2460c27d08c921864d288a30e391fa603788c08ee71dcc0018a1507a51a8e0c487bd0fd1039e48986a281c7039c0718afa8023030c01c80108ec707244e581ca880f2bac430820884cf099c20342d78ec6000c16b451384fe144a26bc4d7134923a652e871c916330bc01548a5923e27ba44fc3610f1d135e52e894f0ae1010e0218126899b133426b89ae912f027c41a4895969604ec5a448838f0215c243ac0a1041521c65a083d290df300452b40c59b0634b450980c5167121b60b1876a90b721c44d0485792be13245258938908f228c4a784c8905f1bac414c3c91a75203604381ed0ed6146449f47e98db62a623f0c0971a051e0e31a87830bc51f7e4cd8b4d13ee2dca3e9c9970a7e027c1448857023e01941e947c995361bca3dfc2f116c51ec620d84aa8f1b134c59d4789883a16fa3bdc53f03aa17c44d247698a7e0ef23afc9a3059628ea389c0210032222a386c263167d078e29481e28dcf007c00c8c830ed22f620cec19d033604cc34689968d9716bc3ce86568d93265c30b888f0d491afe1e885b7156108fe173823e8d670e244e78a51112a26520e3cd43038e) (ReplayFast.packedGroup 6 0x27141a68c01132e08044b88a57123e1394062863304a626741e48d0b09b233340e7899f1a8a36dc16b84151a3e27bc6c1824f04961ecc66c89e10dda27ec37e82e71a2a12bc26282a317fa34544ba899d0792342c6668d170a1614041cf846501f10a8e4ca879d132e0d94422884315360a8c1e885a3054a28d4285800514a220dc35342a38f3a13644cb89a10eb61c0435a879102fa046c22987c1039212b43a783ed054508060228b330212073c16b80c1040218cc129899d1a72163c0f38bfb069a092c26c847d1a8a002c4e28bb71b6e093c1f182e7095e2e9426180870ff60f5c4c2830708de1a2a1ebc97505ce26741f180c30182206406285ef0792342c26c8ccd1a3e27bc6c18253049632e422e89e70dda27ec37e80f90e8612e42c28d17073e142a1d6c0970dcd0ea651a80211546360c4ce8d0b07921bb44fd86fd137e31b469e8d2b12e60f5c3d98cb9142e0f8c285420189b2093c1258047034a261c08781cc839f011459981090b1e079c0058d3917f627144cb89ef13421fe416b8415018a347c6c18253049e092c319854909f2115c13d8de11b2a2fb41a681cf09b2031416b84f913de26842a4899d0792011459981091a72163c0f38bfb082a09ec1a68d0b1bc2115c6a2800b138a36dc68f8d8304a6093c12586330486021c05a8c0113b60c8448f84e50752090c125824f13de268420a84f90a9209ec04380b50182030c0558201021e0f340f881070a5a158c0e685cd07c61a2a1d4c1d9034a20d429786ed13f61bf44df8c6d1a7a34ac4b983d70f6632e450b83e30951073e4b8886f123e139426c899d1a8a36dc6008aa30e6e22a43918c7f120e32e450b82e71a2a12bc2e6830706162d120e6c4d90032007402381cd00b6306a022c2d7173a043406580ab039e0ea420a85490496011416b81cf173a043406580ab075a0ea41258c7903b2085c2c882e707c9011615f81d914f2225c10b80450b220b9c5d9431387c2278a0e7c2d7018a17dc065810d022229ea028c3c507860f041e381cf03a2016c2e6883107c2014418945f781562a722e8c41502fa116c47145a18a7e081c54e89a68b0f0d844ce458587c603141258ce1103a04440838bd912c217322b6c8ed132d152e1588b2e8a7717341588c0e8a1712a451a44ed87e226ba256c6750cf2028425644e987fa0a542c88c2c89330a543388a87112615245e043498a7630c2198c16309322964463431f8a922ada16ec8f10d861a8216bc253049e1364259429d8f26262a108c5490a7e25020ecc21914f103e66f0886f11490316129824f018a03e20dec8111629055e4d187f305ba06f4274411390ae269207dcccd18fe33644f08b370dda25cc6958a130dfa288469e8c6d17e2367c6d785b10c8a15445f1858d1b56366c6c486eb1a76084469340f98fba283455f40e989be0702062c99d04a603a42a480c5082e268c4af85d081d3092c319824f13de268420a80f9018a105c2108423103a26544cb899f111e03ec074867109b2094c089853f1125044e4d18997133e223c56284ed0d022a1c33885f718c2238c33d87f51092201443386410c7e0bcc25784c5022504fe1e887bd1161044e54d86b90de503a60ab80f9018a1084211881d132e2654319824b049e27bc4d08415082e267c44780fb0fee094c12187770f761f044ce851901d213640be8d41004e168440c40e9822604fc0b780e9004e011c40c836700ba1a3c27c883b17fa0c7a09fc0c504962dec01385a11031044e4cb899f111e26544d18c6111c6237c47888eb04de20dc1558585100a29a40ca8919107a161c2a540fb82ae18cc125824f13de268420a80f9018a105c2108423103a26544cb899f1346094c121805301f61ddc3dd87c10f6e19744ce851909b2046c5bd88af01d2238c46f88eb04de16140ef864f123a07e411981d881f7092c08d84d90c6603e44cb80c50842108c4cf888f103a265456280530496093c4f789a1082a105c63080fb00a626740628417082a268c4f789a111e2238c17380c502ae14641ff84d9048628e469240fb87aa0664457811281d313644ce863301f62ddc17980e881f713644ce80fb01d1046e029817d0e422dea089c99d02ae03e406289970c66000c029899f111e090c28c8c5100421a3c2808b7710760bcc5fe813f0236329207dc029021e142c02e820103e103a651c8d2481b31ca43908328818b267c12580c5134a18cc12984d9133a27bc4d0883b01f2265c4478415049e092c2968a771106132449f8779134615241a4856d02f610641038805103a03a46ab80a1132a1cf408986c8818b2a8c07c8997111e18cc4d2883b133a2ff40ab8243018a021c0f680a905ae2072062c15717da26a407c8b330212163c0f38bf9138a27bc4d089a50e6e30046068c2104a60b9c69c8321123e139426c8d0b133a2e944ba883b132e223c6f08db71b06090c4ca8b1d16ba02fc454872318fe279406c89a504a6342c4ba815717da26a407c8b330212163c0f38bf9138a27bc39b8c01181a308469c8321123e139458e8ba5132e26545ae80bf11521c8c63f89e50dda20ec4478db7082a0b1c6c9829d0eba334465c8cc1196e25cc685899d1bc215dc6898d45018903664d18d45184e197c65c88d9198232dc4b980d906622cb407d41138c7e27ca07dcd15014d03e66db815717da))))) (q (q (q (ReplayFast.packedGroup 6 0xb44307828f03f207ac33a829513e615341c7873b0c020b6436e85bb1146039c1f6831c822b301464540e1808a0b345ce40cf8e9a101a034c99d13de2684129824f0486021c57d82b9055a28f440e876b02c602a403488c6816f298c2cb811c816b20643ec403f854a011401f8193030500fe01f863304a627bc4d0804501c20a944ce82430496093c067831f016e27bc4d0899d010e011c4e588a3018a094c127824b04860b9c0b4814b016a17340e7808906c220740ba82a316de0ac41cf8114839f267412585cd0112368c40e40b7810e1364173865116f6357c457898700a2022440e403f8c66094c4f789a1008a0384152899d0486092c12780c5019e267c3138d3911460b3426c82e7173a05a46af8d15132e2ccc0a5897117da0d5439b80b7004e073c1b087d90a32206402e803f0bc1073e4f789a11a8a031468f8633008a0a944ce83c91a1633344ba82430496093c0678cb90d5a002c4cf86271a722fec4e2834d08ba279c376891f0f66336467782cd173a265c59989711bc23004454872315a236dc4e840b785ce13643288b7b164a22bc60d805107d6329419e8a39012e021410c85210a4e30cc05b4183831a0b44645414f933a0d8428c8bf28297268435e8a1d02961fac2ff8274819f267c166898509b20b9c5ce82d31906211468a8997133a053c0c18995063e021c0e781b714f207640678cd2839f0b9c4578c1b194a0c1417d89ac83072a6c328876300a605f4380866e829f267c4c28845153624243ce81830d6a2752083cbed0e6e1fba07ec99d0b9a0edc66940e18496093c02282cd13461d84232805f01f10116127824b05ae01144d180e108ca017c07ccc73004e1752070c04513460b5c07c804513460b5c20b80e081f3105c4d240e1818a01144d185ef05ae094c1258633083610640658d1f132a2c746f08997166615bc2c781e700162d7469c8bfb138a267c4ce83c91a1635144d18ba5124618b405f8bed18021c4c1a6875d0eb6151450a88a90e6e060c43f891f0e4632e466680fd09ca1ecc660852f1b6e151a022c2d701c22c7c0a780c3018220644d28d45133e03142f781cf008a2ccc0848db7082a347c4f789a104a6092c4ce8d0b07920a4c319814f01860b5c0608819134a2674685810701c22c7c4cf8045132e073c3dd8b3313de26843948ccd10be19d414a80a101f22e9c092898481f303141e484970186030440c8d450bde04242c781e7001636dc20a8d1f13de360c4d08253049632e44ba8d39174a2fec4e2834d08ba279c37689fb0dfa03e405f8b490d262a1c5e0854915461612149c2dd052626844d2899f132e18cc5d3812513090a4e65c89751a720c4459981090b1e079c0058bfb138a2e944cb89a111de1a3405f8ccd05250c465e086ab0a921c843158db48527360c5fb859908ba03e44f38a2c820f053c16b8045132e073c129824f04860a4c188831f020e02a417384af099613544ce8087062607d45c1823901dd041e0a782d701820a4c18f824b103a043c0888107091226745a285cd154503be07787fe863f0f8c4ce43118186030440c89a51246267a149c14f133e030c16b80c1103226940228997039e27bc4d08633174e2614092c62f0c1e026c2f840e1829e267c06182d7018220644d281cf13de268431980e110f61eb44c281250c1e026c2f840e18526053c16b899d0496038406f82e706222e0c4ff8107067e207405587ff14f10a4e319824b13de268416b8045039e33340a780c3018220644d2899f132e1eec42e8de1018a17bc6a28b330212163c0f3800b1b6e105468f82530922125c149899f197221ec3d68985024a17c4307809a852725d469c8bfb12462714600834d0642117448f89e71a2a2a8c1d484e9063d053e4ca8045132e18cc12989ef05ae10540e789a1029e105c3dd885d05262a1c5e08549133e1b4c3ce83d70b5a26721ebc93109f50d96497865e852726544cb87bb049618cc33f86a50b42028429f820d0162265c3dd82e709d213620a7c633049627bc4d082d7008a073c4ca89970f76217420a89a5029e0f5c16e83e10a9201144cb89950c6627bc4d082d7082a073c3dd885d029e0f5c4d280e704960d9414986950d5612643904293818a18cc4ca89a5133e26741e48d0b13de26840228997039e1eec42e814f07ae36540738de1049633346db8d1f1b061a9433a80a11126081c10686a101622a1c10e83fd052603f438484291a8a267c59981090b1e265469c81e717f60d3400589c50ff21de43cb879b0ce609bc5f68bf710d6194c44d8c430ae510a63ea826f14d10f8647388e111de1b1424c87030e1e20dc2db86a51126267c2f8877b0ac61de445a88b90df10f5e4d28633008a073c4ca89970f7624441eb83650e6619d439443d7839e29040a7863313de268416b8045132a265c3dd841511c623c4477883f0e510d964cf87a310fa197c4228843125a141a0b3c2fd1689053e16b899f0c66092c4f789a1008a073c4ca825308aa115c23e841b08b611644cb824f040e331c53c80a11b3a043c35284af085213140a78167000a130c11c414f829e20da0e7c1cf054b1a3c4ce42a3834a2bd2100c6af1362251c4a241cf839e011416b841513de094c127824b0c66080415284d9133e268465c898505ce34540b482a2854b011459981090b1e079c0058d3917f6) (q (ReplayFast.packedGroup 6 0x7ac27144998376268224bcbfb069912466008737139911be084858e88ab26741f182b115f510ae641899d046a0f8c04389a1013e12a413a8101104e0864298442997f62fdc2cc4401885210044cf44299852190c35683e0880f300439b811488032e9422781e7085210045d2844f03ce30041f0873708ba30846068bf917f62fb45788cb1134a1d540848b35054609fc5bf840688532ccc0848af102522fec1a6845c884b05ec1c8440780520b9c0d3811e88032e9422781e71856190c0948af102121f7c59943e19802002c39b89cc8423079c094c00b17f6271208fc1091666013c1f981290fad025610885451ad501964cb809500ca047a018c03107a50f6636f894887af267c43d862303bd051650d8981056e0512045c3d70c62267a011c02301150f5e31983bb932e013c4b143b9932e027c13f8b0b09b90ede4d08c650d6e234c46443a9850609f455240818042006413187ff010225e21b3c9a506ce14121d2c997017a0af21cbcd1f09450e5601e86f285ab342c4ce8967105109c613882d486fb10542594299932a16bc14c4359835212ba1aac219078e1f821a2c007101104861a28334806300c402c812082b700cc0ad43538c6a188c12a43498a3206fc00384170a1906060c08ccd12290cc61458060846b26741f18234865f06b4556432b922e1bda191c995010e0f8c1318b6086430b9c0d383d886231d6c3dd8c88860b268c6398b208607021c412418d9462194a0c4c18d031224242d387c882d7031c04c416587020e1c0b2816a85b70d841a442cd809e2dea127cccd12ea279a045c01d057e022a121c3451b8908162da85d683e7204430f41298ade2c740848129166507ae1a68c3683b3152427b8938838707ac10286f6837f142450f85de821f21ec3d3410d8032008462840298052094c12784b309b102de129802905ce2afa046c5cd09ce0f4a034cd1519a5019e1668a0e805300a4347899c80c3138429b40298052136202dc4150a9213e42b14029807e00a44cf80c7132e0304030805f00d2268c4f789a1018a093c121824b00b600fc014806100be0fd4062824b011a267402385cf037e29e403387fe811b00a402f806100ba00fc1fa824f0496094c1738b3116560cbc257833f05fa0be44008395070d016e0bf808d003200740d280470386016c1738c1a811b0fd404684f906061592046c3f5016e1d5413a808c816f22444448995082a0fd44fa8549133a17341dd82cd057e0f4c05b8c5107fa174404d84ef150e23c44778c550eea158c3ad81930b3e17c2046cbe71339019e2e682bf0775018e1738d1480530764087803f07ea00a408683cd004e267c0658997103a01a44f780c5049e090c125832f067e04341e683df057e10544d08305067e0afc16d806309f21404279808d0162019c2c8408d867e08341cb8769015a248c0f9406393420afc04d810d079a0f7c20a842500c602342154063932a0afc31687550eb617c43ff85630a92200444383a5015a07cc0fa89d300c50c160e087d701360c0c68b854904221aa42b14303812e13e42808c12813714b44a7899d0ffe026c62842db867e1ffc53c41d985ce02ac01482bf007e093c125825314f2357c25784bb0986328c11c87ff042a086c4ce83f507b60f045b4802d183504462a48a9c816f0764505409b815a07ca014c0b70a92105427c89ef134209ec4ce80c513b600fc1fa82430496026c01f83f50496044401480ab03b229e410b859105ce0cd204dc2db0786026c2e682e708e1026e00d8217013620d205bc03f07ea092c1738d16813702b40f9837d03e900a61fa83cd0052026a034c069049e094c17384d1095501a605b80c5059600fc1fa8457197e01a205bc2e709a202dc127825309550bee23883d285bf1fd43f142dd8b4627ca16cc8a301b90b5e4ce836914cd0b4e4f08ccd19b10b4602784d906550a962b787fa825304ac04a8128854704242b78b350c2e2c7a14ac08703e216cc66742939076267a148c8a31b250a3e2948cc884eb253c2a289a3114608420e4c1a515fa07220e7c023003a14ea0c9c995106e1aea0c1c273050226ba0a5cc951341049639c85d6822b303461040e78f721f144d840e1860632e2051c2f30e5d019e03380a3077102de06289a3007e0fd41658545197e01a204dc027065501a620d8c7305de009c27a403f84a600fc4d2853f0b5a2672022c331134100fe02280690eb6060c034875d13de268406280e1132a17bc4d188a3007e02f44cb87bb008a18cc121860f051e16dc33a82950a9a17f430082910dba026c4d188a3125a249c03c827481372614402832304ea0b6416f811506a61a6a034c045016e0b4c319899f01c226544f789a1008a00fc05e8997018a17bc4d18125063e1eec36984fb0f3e026c07388a3048621142f8828f0b6e0a542b6806905b21fac3f685ed0a9901a651e81150a5a1bbc03482f30d7d02de31980e1132a27bc4d080450bde268c18f88a30182030c1298867016e234449c8819080102de17389ef134217bc4d188a30182030c166824f048602dc17389ef134217bc4d188a30182030c129824f06b220641b7852d00d102de08a82b90eca1e3c464881902c602da092c99f130a0b4c09241159342231c43688ca81c300fc02280c513de18cc07089970c5a1d6c08a875d0f3a1b4c4cb87bb1342) (ReplayFast.packedGroup 6 0xeea036c4d900da14144fb8029148613dc4c0406d8a0a0bc403682450a52058402684d91472306a036c00d002214142ae89a5133e248c4ca879b0a0a15744d2875506ea0704224899f00520bc402083df0c6209344fb85570ab613640268c6b115e137420e84b703aa0a342f38ac90c16196c25f82b71602312c4288b83071210541e982ff00da2d6a17fcc3f134a327c5258843127d07564d28755089217240ea82ff183507061ba899f0a0a15744d2824d13ee0f7c42285c90be2248c26c804d1412070225bc41d0f1212dc0944507932e012c28f42ff8b220adc17f809715f601b45594505933a0b9c63d802909ee2db426c870489ef02741b189aa89eb223c5fe8090844f025c29a8227041901060d8804089df267c30b887b10d50dd64d1854506e9112e20584d105ce112a159c03708c9090619d83eb066900be0d38b3d005e2f52116c1630d7a268428a8240832300ec1e9418f831e06443ae8666825b08b41594043932e04b4021446391aa118a202c9a108161012175c2eb17a225444fc82a489d326843f3831c89cf2bbc39b8ce889c72e9405744e18b0627044e144dd878e0f0c28e44ad8ac21abc4a044a7974a0c32220c99705122e3a21fc659087e11040f6449985962e72166c285059911de4cf87bd07ad0d261b0834883d724240f5434b85960fcc23b423984720d2c3ff42399b8a08e224bc345069911de177884b07990d2629e834883d7169c0f5421d843a1b3a212c3f513090ec660087370757302460f4375884a268a1b8c3ab06ea0dc41d886af05b102be0578bd112a227e453f443b974a260c501442b974a0bda095c9a9025510a61888345138a0d3425642019146080220fc46f083d0f86678897287b333c44e343b999e2240a169cc7f05a50eb663f8cda874b1ecc16943958f66336a1c8c6ad17f1002e356800a83cf079c5fc434583ce2fea188c1e7001502fe05f889a861b02fc45442f7817e2fda175c56f110904262b7858e815f04244424051815e0142174c4a7093a260401381c4811b02344ce42a38b02236a01bc09d006d0a5e3f489a085231b64188417393b22692069c9a301a605ca146c62908ed023e00c808e84f71b4c3da87950f2109761ec899a83cb027c62e41df868a0a320e7c43b1349043600f810c837f0a444d2418d90760eb20c5c27b13490046174801082a7062c35141058a9204120a6c549052d04ce4a98994826333744d24129831a2652091c1bf1349047e15f81ce821f077c4cf402b901e20e401540e181c230ac35683e109c630dc24b8d3902121f7c59940e1933e038409182e709b2047c0708415133e100465c8909133a0f8c043810f081e140427982eb10b5047e4d08413133a345408f82e706c62f2c008890d02a5047e3aa899d082610441738799023e243c42188451a3604a4494411f933a0adc1f184d905ce0e04554807d1a222f2c01c804d023e31aa094c07500222f2a08fc56b115d043e3cc86bd031224244a78755082a250438e8549108621142f887c9131e20ac0be885b119a234c1c840e1880232e409889a1023e07944cb87990d7a242408782f31042206c379885b03521e9402783f301c21b32087c1e5132e048c3568401023e1d540a68d39025204c44d08cb90266267c311887b021e1eb42e04133963e04cc21484e5186e30a405e8285034e1d546ad8007048a2dd42158ba310c2359c5e989a309a62daa0f2c401023e1d544cf814d026232e40a987550c6206b417384d9065e242c258830b061a0794043899c83cb1e644d086bd031218c44a78029048a03b407b887b03ca1a1c58885e70d9507ae3cc894c82a71ab469c812918522484256414d933e04241518b33035a0b9c26c804f0962038460d411f933e048c4cd81a7029a34e4084862716660a14173811e829b30ac356812909c6125c61b413189b2267c2008cb9029a266c3aa81531a7204241518b35166605240984153829a30a4356812909c6125c61b4133976e265c59a81330ead05360d38a428247048c4cd87550da61b542c781e718520f8469c814c825727140f5412382462ccc084858f03ce34e4094812b005230ac2718497186d04ae4cf8123132e248c095414d89c6125c61b412b84fa069c12e4123872a04ac05e8401197227dc2ae82850fbe09140a68a0d05ea0bdc09180ed010e26720a6c7df133e04ac20a814d0c7218dc2e48a5d1346268426984bf16d505362008cb902560e544fb81530b1e079c5d28af10252267c3ef89230f321d5436982850aba260c55787071802125c37d84e50d7a247c4d08a57097e1d0c091814c82a7267c084856f05462cd458f862f10f61eb464f8153108a2b24335898482a710542e48a5d13462e444d04123933e248c3aa86d3082a02f4311887b02a620ec0ef8123102223d405089a3159217220a9c99f082a02f404f8123190621141f980bd0a260ee402985450b4a1b8a091c99f0c461d545d1898511ea0fd44ce89a3074a048c1f1836f01ca054a1cac99f169a2e9422781e712462cd40848af117f604a40d3834d1ab61392095c1a715be100465c899f093224244a786bd017a27dc2ae84dd1906210c422899d0da20f8c27089410a92139c3cc8245010e0e5407b812b025a2c2c66944e793ee2dca270c0bd0eaa09fc13185e289bb15744fb871d16e512b661b84e283d7))) (q (q (ReplayFast.packedGroup 6 0xeaa02cc23b04661bc2019c033133d01261d682fe806700cc347899c806700cc0fc8623009219a424f8725050606b402985d51346172433687b70f8201643bf80650be2046c2e9406583f217240e089a10d7a253c28680dd00c20d9202cc623035a17544d185c905e61e6c3e8877b09b2306c68a8339146901460dd8b1c8093014401981f9050601643bf8049108a17c42e4811b0ba5012602c804900a2267401981f905e6188c39282830f36014c1b788610a5a268468284bf13de049c08283f5084a2ff45c388c518ce038c223806b0b7e20cc15d8237082a150449c85c506ba168a02cc6230292014c3928049035a040c4d08d0500a20dbc2968997006607e41798283013e153c26c83f317de03fc2e285c3115e306c3eb841502e21f2c44c865500d624e41bf835d17fa1f1c1e5871680a3265c31181ad0e4a014c6a489a2809300cc0038ba5166a02bc3928bb714fe0bcc2278053025e2684024879b0efe32044a786bd132e00cc31181ad000e028c4d181f90506027c29f8207156605f42cd80e504e20dc402c40498c4606b400380a313460bcc09789a11ad2164c6ca8db7050630a42ec814908520dc406e8c01092e152461b8049134235a468f87f9129e1af46c1862310f601844ce8d0b007e32e46a282a70792302460b8ce901f501264ce83610cbe0fd403287d6806700cc4d28623035a1c94141805300921f043db866d0baa268c06d8033009219b44ce806d00a1036e4d086bd129e062c43580619342228c43e887704de1abc48288c880a32694311814910cd01260198623035a1c941418053021e265c01989a50c46267439282830f36014c06d877f13de014435e8049097e102c2698b6b1186169a024c9a310c2062c422884306ba255c088817d15ce325c02482dd16a621f443b82a91a6d014606d89ef00a601446418061020901464ce8623035a036c4f784bf056e14a4028410f9342040c087813704a6147a09bc72500a600cc31181ad1342040c0c5835d0f361dfc6408058821f188c0d689971a92268a081c9a5129e1af431182830f362ec40a485a106de15941ae87cf0bce2b240a6877080a3014c14186230e4a014206dc033134a188c392828300a617645d8814901b621842b289a307ee04da06dc72500662694311814900a601840828103146e26cc58085d9133a0adc0d68283021e0d8c09b89a308922bec09c84a501b6260209cc4bf056e07a4222410f960228dc25f899d056e0a0c09c84490b720174087849d094a0ba44578159012104e64cb8499134504de25f840b09a6169c1bb410f9b7a1114250863d0b7904161418ae680a3049c573804900a204dc2214051933a2c041c485cd0caa0142081c623035a24ca06dc025170d01861fa89b480a3056c6034033933a00cc003868e806700cc3118051035a21ec32e86230d96179c2f4879b0b5e036c4ce83610e4a0a0c02985d5134616bc4ce879b045a040c4d08909031217043788a8f0fca08ec1d340518066267433687b70f820d8431181ad0ace20244d180510efe2a9c4d086231146052443982d910fa21dc13786af120a03ca028c99d06c22a9c4ce83610c4606b429f85d90e4a0a0c029865109b22dec1738061157e22bc0e6805109e6029c2d24103825e0bd428a40598e4a0c9c0b482a91ad900ce392853f0c4606b44cb8033009226741b0828300a6043c6d982e70fad00fe4ce836117fe2f2426084b90a321b942e6838305620232019c5ad13421c941418053160200cc2ae85d90db2188c5d88559035a265c4ce8361013e352429f89a307e6110402c8c2f136a213c564865109b20b9c3b38a8f05be363c08186e112fe0ae419e806b02c900ce4ce81050066041431181ad132e0fd44eb803f03c1016622085590aaa265c1b08bbb078a0f040e881c5039613340b781390fa500ce4cb83610506014c2bf809f0a7e11045738b1b0b3e03143e982ad00b200cc60341e1932e14fc4cc81e1156504162d68053020a188c4ce836107ea26d40a485b2820b188c0d68567134626844cb899d06c21104553853f0d7a0d84311879b129e2b940a48bbb05b204144bd85cd0b36195400180330bd211a460345b792ea28aa2d9caa71339159e20b85668b5b103c31181ad17dd169e5b385bc8b4b043c43583f50cda2ef20c5c9a51146062a2d1c7cb0f8d16365f18db70b1916864d2818b1276211452e407385960fcc039440987d61022072c8a71521036e43d86230506014c22385dd0cae036c072865d024d167e01f80cb0cda265a28ac99d056e14541c0459787d62da22c7cc2b005230a2239c5490d2e221a202c9a108e61012018cb8b006116166008737114116064ba8a008ae71cdc5a8456f981215b639b8ce885ab0b54375456b882a102c4a143838712273c1c18995088e2c043cd864c8acb23a44d245638042007c00c826d0f321e7450c8994869713441a54561977208222a6c2f314a226ca1caccc10729151e4cf8617183914f62c88227168514ee08b83cc8a6f045c2bf83cc8a6b330c2bd412d8b7a04b228ec3e31189144e1b18ce686b30ddc50f83588a1b2a044d242599336178c4fb82588127024c41a45099b4e23fc6d445058c2a2a1225bc2cb0a8a0fcc67943e194fe2fa21bac21712c90bfe1f08ccd19a90a364cf863116ed075600883cc83832674036c06d0052) (ReplayFast.packedGroup 6 0x253c13a86bd031621840bf84dd039a256c422884317d62f6468a8a9b01422f9c1e9818d07ea0ac4030867901a20d5c3408139120a2d62014c029077500ce347899c8017002c01281a709b212ca005c06b004a157412689a5133e1d544a780950106248c01b806b004a15744d2894f0eaa0254129824d048a21844ce8c8301e200942ae89a5133e020c03588610eaa320c4ce8923129e025412681a70016021c1f180f880170094035855d134a1af40c5895b129e01f44cf808310c221144218a9b031a01843aa8631156a2d744ce83c91a16248c5db800b11461e6404a8051197235146f0824d1b06347c58e8ab90212059424b845d01a62ccc09183b1074a1bb44fd86fd174a03ec04c8d9511ba3664269870114de2dac179803281e3265404383e301e2142a01bc9a30ec200dc269817b0586084c01787fe81f7300415184c109722bac3a68a3281a71af454e866302fa359409440998ff228846858d451a3e036c6958d3d18da2fc46cf8daf1b6e200a041c02504a60eea028c989004a267c035855d134a253c3aa807d03162184451884510861af44848051076e07ac1e8407d83820092035c02503822682021c4bd0a460f9c13340338c461d5442288430be22ad401986db18210096081875500d6267c0128a83108a210c4948abb132d0096081899f00fa0b24035817b0a8a134c0128083132e267402181a3035634445d685130131010e4cb809f08c21d543cc849301a603ec021832d172d03ee2d5835507a5020e03e8103133e1e6403587551246151424982b280fb040c03e8083114601ac4cf863b0db61b643aa86310be204ec003871c81072674012806b18fa265c04f8289020601f44cf80fb030101f64d081bb004901ae012899d07c6040c0e3863b0db606a44d1806b1342228c043807d020601ac4d089a3038e076400388610292267a03ec169133e25dc42d811109e63722035c79902061d5401281c7133a076453e82e70c761b4c0d489a300d62fbc4cf814906de147403e8083028a26040ac804d0fad0766318899e8017002c24841c79a3600920c0c7550dd209d435e8861108a210c0c0415b91fa1424275815a8277134c0d68149150612ca081c68f133903ee176853681f3267426c82e703c205fc034406b881e0b9c5f7899d14ca34441b080e2804b00944cf4057998e03e2028c9a112121b6436d8b10807f059409180fa804b26543cd8623004a268c01f87550dae1d040a482831506151401b8464807f00944d189a5082e2622012c995004a1d04347899c804b26543118b1d02121e6c6148d1f02ca267468583c9004a265401f899d0c4606b43aa868e807f267401f87550d1d00fe58e8bb7174a0a941738975132a26741b0853f00ae2d740f08c290212059424b8c370852300410f89a10ff21af46c183c91a161364311879b1a3e181c3c584930db200fc1ac810301fe302403784c30ada13741698bd917d61bb405089fb044232e466080db1a5634f42be805115d608240028dc317c101460fb8de3000e0524451885b093e0cbc48782b900d60b3c3594025934a37843aa86d7029226344b58607050636dc1b788610a5a26846008497085230dc01289950c4618142f3896c804b32e45f782e712660e9420a840b08260764376893913f600940288339067e11ca028c2b7097e024418a866117f900964d0899d056e0b9c25f8cb91b0a0f2458e8bb702ca13644ca8623132e2cd41dd8057009e0fcc04f81c70a2635142208a11004a1bf415f8b87027629440948ccd0dca293c5e4805083ef36dc4ce83611a8a07da02bc4d9132e013c1f98289115e1944220805717cd0886302830706162c3210fc1df133907e610f859083ef360c68f8c6d17e2270c51186eb1006128c6d78c751b3e15ec6ca855f19f22cca0f4c8fd0a1226c20f0c097078e2f62068c67f0bd203420e6cc83113d072e6618576838b25d448d418d8eaa0a720c4c9a3134a24ec541854908c1061e4d2884109ad060654d8c9702fa081a0b2cba505d5056e6d38da911fa2d3c47f868882b30fcc5ca815c829b2e9457583e0827b267c2f889b2827326943428683095904de577856c824f060468940a39802028a091cba505ed016602989a3133e01644d2875512d6040c3cd86d70c461e4438c8123049a136417388af18361644036c9a50eaa267403689a110c209d40c64123934601643cd8103134a1d544cf86230f2207dc4b58111934a24cc4d088610db217c2087c27d018a097a082c7551ad10166082899f0c46040c3cd81370f36040c4cf8623133a041426c82e700a6306c088822d067a0cec29f83611346043c0fb835900de12fc26180591342049c3aa875302462a3c296850f14de29c454388af136d04de3698574824f1e6c36b4111835215d2087c99f0c46040c0c3410585ce136402981a70aba00a4560813d095e108460d82fd06020be416b8dba82070b9c26c80330eaa26941418053133a14fc60d8d1506c2048c19c833b067a143c28880ff111a26bc0b783d3012e088207fc5591abd03ee604856c80a325d46ca89a31a3e342c5008d2b1a7a31b45f884e11b3e1bac513839710062b446d78da71b5223e447d848d0d321dcc6748c0917fe01443fe40e598ea0f62071c99d07c601f428a40dd9806160206dccc10091028e5ff856e80d72a6c6b1406597ea)) (q (ReplayFast.packedGroup 6 0x53411041c5831a06e20b0c5451525021613e888a806300c404284df05ce3452048c40b17dd02164ca8031133a02140b080911342137c20582e7097e0ddc6a782190c1902464d082b70121070616083d282c32684018844b133502ce2a2827d02f608646464091934212fc2024085806201cc4cb403183be00c458e810917da079c5d282eb069a0a5c5fa83b109ca093c6008c090e6e333468586ed0122266c6148ce901ba26844ce85291a8a36544d18d85132a36dc17384d9010a0b9c6db89a1133a14a415b8d0b134a267c30b8d451b2a3614117883b111e2b445fe8d13089a05fc11989dc810b02cc68a86ff13ba1a042d48085078e312c3534091963a04245f681e7174a0bac1a6829717ea0ec4272824f1a161bb44d0899d0a52077c6a28c0118121cdc6ca8ccd1b0a36dc17384bf09b2069c5b589330ab6155c0e089a1034e24cc173899d0a52077c4d2899f132a00c430b8ba516ba365458e822f1076223c5fe81c5012209140b041c183823454615827119d207e20e3cbed174a01bc0e34271933a0adc4ee808515f60f6c13841c592ea342c6668cb902122fb40f3834d185630dc5278a01052e11744f386ed1342267429482b71b6e12fc26c81a7012212bc5b5833d0676156c2ab841308220a646898ad1038a2ccc13e804f0196096416182610b22021418c4299934214a46a289a51b0a05fc14e808504e108be4cf86171839077e4d081df1339071e39b8ce8838b2fb40578bf50af201bc2738ce903ba08ba097c361011901f62ae82a8806300c4347899c8063333458e810917da0a5c60081e7080e0a646858b35174a02bc5fa83b118121cdc0e281a7185233a406e81a909ca093c376899d13420b9c0978db7132e36546c28d45006236dc4cb8289009e071c03e403195a2344c0bf8da71b52123c1f98030825f001c09741c5932e013c14489a1097e13644ca8b1d02122fb414b8c0103ce101c14c899d056e14a41618933000e342c59a8ba5015e2fd41d884e5049e1bb43ce8db712ea1cdc666899f1a8a188c0e282e7132e0a24027899507e6302c68386cc838b32e45278a0107e600c665c8b35015e2fd460484d905ce265c144804f199a2c744ca86cd1aee164444a8031079e129c2c78cff03722b440e242c39af2268214cc9a10a4a136425f82e7132e266c5b5841101960eea0e2cd13038901f64ca879d132e36544d18d851342267c6a2862310f601f41f98c0b131a0a6423b8863068e02ca0e3c9a10a2e001c20785250f7e30520e2cd8513fa1bf46ca81c5038d0aee4b58bee856725f40bf42a9881e0c82153c0c90a0d0a764d082b7091235146c28bab13ba13f40bf42058d021ce4102429783ce048a0afc9a1098e057c14b41f3933e30ec0f985f0838f36144d0834f12ce31b45bc82e11b12289457c81c6852f230c5e5427593062bbc67f8c0117d108de136823684e3369c243842f1921099e2fa86a484a725d448d42438fea183a0b0c1611471024e0658506803f09fc00f8021189e27c404940838da6020a0e5c1cb1a2508ee16e83d0847306bc3d841e38432078a11bc16118a108ce0428afa82cb054c0b24137930604da111c145144a1fe46cb42218d320c3210fc67f084d084e323835a82b3366c2b48db102b107e606e80b39a3e0f2405941f7856a2c9a0f7c0fb0ad102ce4fd80b2838f040c0e341eb804a277a0ecc1d103de17320e6cba505d5069611181f8831b2fa42b084a68303069c2b340b38dfa0632012c99f004a268400581a50eaa02cc68d81a50eaa1e6401289a103021364521417f879227f41a7857d02fd05960818164838f05642b441a58d1e26720d1c70b176d063e5d280ae831b2b640bf418981f6154209dcd89027506060d381a909e105fe5108c6d02060b840b2c5691b5e05662d880fa82a7160c51141498b0636820a2cbf1144504ee5f88da0827326a44e6412386222712088c9a91389040e6f08a2e81ff37844de40fb9bc21eba07ccde3145d03c66f189bc81a7378c3d740d1897e0a5a05fc4d501fd02ce207856a8133187424f4095848608e2041c8f7133501f60c7899a80ef01a43e640438aae010a020c2f1008101be03480be802306a41be400d801a0042036c63902a501ae0d48aaa80d30bac17b4061882a17ea02cc0770799014620f8bd0806f1bb44fe40338d3e2052014c06f0961009601280291576268a014c0251346134c4cf800b132e18c401480251346105c4c44029934a1d544a7883b02e206b42a2817b081a062449183a9034a02cc68083d2804b267c00581050d1e2672005c99f004a002c014840b082e269401987551342253c2698415034e172c4918a83133a00bc6418037004a002c0148417134a00cc491854502f609f420c841b15b602746ab40378a8a05ec4d084d302d20b2c0f0846301e500ce0148abb132d00a64ce899f00a226840198755005209d4491800b082a253c0e68036805300a40124037804a09f402889a1006600dc4d1800b082a069c26c82e702d2078468a80f311e6047c0bf83d280a3070401240378066268c02889a10eaa002c20a8025129e07342ae8037010e267c252849d049a069c68d806d124605fc1f1806880a307040124037804a267c4ca862300b2002c2528495093a094c2ab855b049a15743cc80330eaa268c20a81a703820eec03689a11246) (ReplayFast.packedGroup 6 0x136468a812f13d20ce415f82b100fe306c026811c82f305e417384d9044105e639b8c01005e26843fc8d831a3e2c740848b33031e0d141a6824d133630a42148c3700162fb45668ce905a626746858349079236542f58245037205944ba8a01062a15f45108ccd17b62d1c69382fd05c205ac0bc85510b1a36ac5748d4516f1093629f8271046609f44ce85190fb20d8421182e709b2164468a8d17183628d44f48a05009a0ac403f811c84930b840b54225932a16a4112423985be3612112c6810b7d03a60278c9d08be03a2110c28907e614fc68b42139a3e0f244ba8148840f259c1618212840b16a41024195832a0c6a0fcc99b018e09520f9c27f054d05365db8b1d174a0a940a641a58212063c1a28ba500d105be2c8816f034a083a094c9a10d7a26543d5802f1192092454385a9025107a64cb867f04cd072629a8126838b265430b8c4c805f268c017834913390706267833d066904de1e48136835b0e3c1ee83d4830f31b42c58a2101f215a4170816b01a501462d4805082ff36c469840ff9b5e03fa078cdaf01e105e66d7864482d736bc698416599860eb207ccdb701f1040e6db810282b736dc4724149987227ea09bc3b913f901a60348598822b126c4ca408f85de268a024c1f913490086010808e807f0da40b5402f934a01244cf883b007e00c401789950c461cdc08a8997183a223c4ce8d0b163a04245f681e7080e0a5c65c845d1666063c5fa83b1074a1bb409b8c01048a302467f80db0292088c32f887710fa35142828db7134a25744cb8d9713462b440488d131b0605fc0ad81e90f6e09420a4c2c11a8a365c4d18db715a2344c161814905b2338c0dc8c290efa2f5413e8d290142119209bc049132a00bc4cf8623022a265c3dd8199007e00c41548b4f1a162c740848bed03ce101c14b89a5183a32e422e8b33031e2fd41d883a50dda267439b8d451b2e268c6db8ccd12ea293c5008ba50e562c1c22582751b060aca092c9a5128e256449f411593462aea05bcb1d174a0a946008bed0389026600282c8807f26940178755134600fc4d084d3081612fc4cf899512d60b9c258403f934a02644ca802f0f361d5402489a3129e15c42698415115622b430d82e7035a12c426286bd007e26943aa894f0ae222ac456861b0db62a6c0c381151592088c4cb80a102f60a24110403f8f0e2d4c126803f133d02664cf8995005e26943aa8049134605c41738099134a00bc02482e70eaa05c44d18aca81331764269896e803f006400f4035918631f401a402f9336268c225899d133600bc4d184d105ce0b2c2a28c7d118621341828179069500be6db802f1a1633344ba8c2b132a01244d289970a8e32e458e810916662d740c783450246190c4f386ed1b0626844cf8d45133a266c6cb89a3092e30dc5278a01174a2c1c034813715a2344c0bf8da71b52281c4808545106e1b24050827d02f6081a01fc9a5129e1eac35e8c9f09ae0c9c04c402f934601cc4d1899b09be00bc6db89751a16265402489a5132e151c65c8ccd18562c7408481cd068a2ccc5ae842b0b3230dc5278a010246190c4f386ed04fa360c4d08d45133a365c600803f15a2344c05b817e822b269464f861109ad01462da81248097011c652403585ce13441f98b6d047212bc06583cd009600d41808730809326744d184b7132a265c024872b134601244cb8165134a26744cf844b1342070439b8c01163a04245f681e7022a0a5c6a28db712ea1eec4ca861516ba2ccc1e48d0b1a3e365c4c1829110ca0144666875d17ea07cc1d88cb909ca093c52786ed140227ec18a814919be2b4413a8ba5160d070649189a4826f300460480a319d204dc2608747044904de5f6813682cb266c13e89a302f6151426982e71312345411980b3040e070404e8164831b333406e4165809a31ca05bc713090101264d18abb133a0f2468f8d0b163a26544cb8b5d031a002c08481cd17da2ccc05b8c29038e0d14095834d186e0b4c37689fb1b6e00c46cb8c010e6e09140dc8cc300920c546a2857702c902de0d3899d134631f4269818d04fa072405b841b09ee355a164c2ff02f609f4059838c8393268c2a2817b016607220c6c99b1346134c0d3854502f609f401782c90f1a081c6808afd013a106c6ab414d829a00140c642a7854e265a18acd1f07922b62185cb1d132a265c5998b5d061909164ca899716ba0912111c9a5062a24e2109c3c90b11059666f814998da0c2c2c582131b0605220acc54509a20b2c2388be6829336240a4816504461fe40818d9702b10c9e2f380a10b3616520efc26503bd0c861da8a168633266c11c8255077e12aa18aca5912750496340834102490c461658470861731b42c58cf702c90bc60348c0885df151417882ef02f20c12183c61715fe0d4a10fc21f13290bfe13e860c843f17a410f42fd9a3e0f2421642f78ff2268217ac2c318d90ba630c86150fb50b7e1098d8285b3259c41742c387920d3a160c3c913f90aa64cb888f15890a762108423053909c600c8270853b2db44cd80cb15a5024e13f87d911861084211809301690a66136879d0e5909c60108a9313da28d20e2c1b9038a00140a64245963a2ccc253423384fa2a8a117c07f13d108862a4820683f31d744208938838b2fb460087370389077e651853304c105365d28b1d132a)))) (q (q (ReplayFast.packedGroup 6 0x96051802513350046005802f000200c45438bc10fea2a844ca879d024500064cf81051336265403480910aba185c4cb899d002200bc4c9803f036206bc03b8b6d06ce00043588c7080d3267c0348105133a266c048855d007e1f6403bc99b0aba0a72034c105133602442ae8069081e12fc03b4069933a002c4ca8011132e223c0f48011132a0414017899b012208b43d5855d05ce13640d38ca90c1216a45ac868e802304144cd81a7012215744ca8011060e267a008c99f09b20244082899b0aba069c1738011050a2c140fc80c910322b02008cd0b133a13640488105133615740d3807d13422df435e89950f562e9401787f91b062edc173800b132e2ccc5ae888f02520ff42f482a9043e19fc55c8113050632e43c48a5100a614e4457865103b608242c88011180e0ae442d8c0100d104a60058997132a2d745998d0b133a13640488105133615740d3807d13422df435e8ba5005e1fe46c18bb705ce2afc20a81710ede1db45728879025235bc43d8cb9180201a20b8c091020a266c2ae899709b2069c03e89a116fa1af44ca87ab005e08945ac868f13390416082899e82bf002c4ca8997111e0aaa082c99d01220414003868e820b267404887d90122002c017840f134204143474123801600bc4ca813117821cd43fa823a80ef0b9c25a84d880d32c740d2873700ee307c15180db072a04241758345024613941d281811b2a30ac2af8d4500d104c6005846b005d044e005899503360652048c99f012226943aa802f0016257c0c589a1132a05c415d4091933a266c04889a500160a4c017895f0262266c00589a5132a1844089413183e604c44cd8091118626940058293005e2604423815e826326844518130822726940058091052600bc0898173082a228c1ef815e812300bc00589a512be26544cb80910eaa14140c589a117de05c44cf4091801626944cd899f10760b9c01784d90122002c4d2899f107600bc4d0894f039d024625f80910225081e051899b004907be66680dc829325d40a4415b99ee05ac574815b1b5616342b441eb933a342c5a3820683bf268c2688c7d00ea1d7c1e6418f920a1cec37b418786da14aa0b3c635183a265a0a8c15105f503ce4d184d10f85028e051899c81c331b437e81ee8147028c4d1817b0a8a01d400683048147267c68580a301e626840f589a5129e228c0c78075001a059c6ca8975197203840128c2b030e2ccc2378ba5015e0d141a68c37074a0f2468f87f91b0635142f586fd03de31b418a8a01199a293a0e3c24106f5059e17384d90a8a0b2c6398cc516d623cc53740f380ea077a051c2111342063c03a83c91a3e1fe40f589a51146253c6c18d4501c2061c599846f132e00946158ba509d224240578d0b01e60d141a688f3186e047c0678167176e071c53f8d9501460b4c2f586fd03de31b40c68314842301d40efc1a709b2290c006898082cf26944d088a30d62059a0e3c27d160631cc332418f83d626944a7883b039d061e01287de82cf26944a786bd0c5e24242f88239162104d61418198816704dc0594057805e05ec22b805681671bf45a382f503dd01a60e48535058604dc0c3400b80160fcc17383e505a213645b78d15133a0a2451a8aa30a860e8c1e9808d06aa04d4293853c8017059c1738069134212fc26c80310016266c048899d18f614a468a823304fa08bc122804d1ae1024620a8b6a80df2db412b4069963a04245998995132e2d740c7834505ce25d466681671a3e2e9403481df133a0f2426c8d150016342c0378c290e5630dc21481c7176e093c601821301ba1cdc18a80b717b62d1c69382fd0b1602cc63d8d4516f2024411081a9035636546a7822f0a8a21fa059c99d199a077c6858995132e2d745998b1d0212063c1a28ba500d201bc6148c370016071c06e831502ce10a41278c03042625d43958bb70e6e02dc5ed8b4705fa162c68f8d27079200bc3fc8d83028a040c2b480fb02d604ec6a28b7880df267410d8d83133a077c6a28b1d174a26544cb8b5d1666002c5f6806f1a16059c084818f068a01a401787f90422333460080b30e6e0c346ca8c1f19fe13941278c030426037437e8315144231b417080ff0ad205ac07d41df933626740ef821b82ce269463d852909b20b9c68a802f114608cc13e822f009a306c19c833b067a16444438245021a089c2a1826083bf360c4cd899d079226544cb8b5d16662c74084818f068a2e940348211185630dc272824f005e1fe466681671a3e300439b82f11a1633a42f580dd062a15f46a28c6d028a02cc6ca82e101fe15a40b580fa816709f426c82e71a2a0b2c17f80b3010a05ec12082150436199419c84790c0626bc41881df0aae0c4a117c5250a5208bc6a940b389b20b9c68a82330b9a00bc16580b3010a11442a541ef85c205140f742218792347c072831518da162c5a38220812306240488d94848b11cc0468c83026108e63ac850c845f144c1174179827605e2110cd2716f206220a9c15303df05ac07f81ee82f308840bc8d950c8e0bda0c4ccf7144a040c0c485688013256c004417982a605e2110ccf7144a040c2a8818981f605fe0b5817f04722ba20bcc10302d606220b3c167000e1a3c4ce416782f2103c3ec899c825f1364173899d06c2053c03f8819009a306c17c8166823b26741b0851905ce) (q (ReplayFast.packedGroup 6 0x45c28c853f013e0fcc05a802301760af400a405580aa044c003805d1339005608a801480bb265c1f980b9013e14fc28c8361004602d46d980bb057a005202ac53f00be267c08980031336046c4d180271146022c053805d129217cc49589310eba01bc5ba899d130a035c0ae8c3b0a320d8408682951b8629445e28b9b170a1ffc1a8819100aa20b407581bd005a019c546406f80de14644ce406f80de021c4ce406f85ce000c4cd899f0236268c04589491256044c2f9805f004e228c5c281f1043216444ce814f06c20f8c07a838113fe13141a8405f800e103c3ec899c80bb24dc4a440279342103c00387d91339000e001899c8023268c01888a3132a05543ae80108007000c0038093132d000e4ce805f00de00c402e800b011a031429f811b1346228c4cf888f12be265430b80070fb202d403b802703d2000c1ff82170262066434089b901421b22001c88f0c2e07a44d1800305ce214c352868709b20d5405f4003978223bc47888f3150e041408f8003110102fe2c88c1a80bf01740468007034e09f426c899d0fb202d42118027115e047202ec00700de002c04680c5018e2d5c132853f04fa017c08081a700ba02fc26c899d03b2053a063c08d018e14fc08d89a300de00c4451899f0016223c4af883b132a185c003800903d2033c06381e900be0fdc4d188a312be065c0d986c3113a23c426d88e30fea1b4435c81ad00962df4123820c819f04c40cc86810f721b244298bc104de2012046c0070fb614fc037899f0016223c41d8995000e033c32f858714a2267425487d90a3213dc40c8041011a1a5a037c007027a1084211881d026a2db403780cf0aa504f64ce80070fb104d606081868237001c20b82db133904564cd8563188d035e4cf899b0c62035c2ce4113840e0002074c997111e099a067c23d0496001c2fc40bd84b2308c0d7881c81570dac11540a989860c4a037c99b04c601ba053c75b04b90266268831080b301644d24091812220ec4cf4091846600944ce800b010e320c38683e319a6018e26c806281130b9c4b0400992260022038c99f017a059a036c83b1349016e0fb899c80b320ec0e74045933a14641b08384802726740368087098212e42e6814f134a06ec4d083e304c62f245e381d703ba1364173800d00260114289805905ce136426084b90b9a00945e48bc703ae07741b982b103e207b4104823100e202a455f8b6b0aae156c2cb883080b32bec3b285210a4e016417389a5034e044c04887a50ab620c40a0859680b3082415f80590ab60a1c23e805b157d016617384d9048226ba022c06d00260b9c4ce8087098212e42e6814f134a06ec4d083e3034e2f245e381d7022a27a41c38cd301221e94290855b10620be40a08408802713044ce84b90b9a021c1f18089001a0b9c26c814f134a06ec4d081a70e9a320c345878519a612a415c8059019e004c04c89a302ee31cc54a846700521fc402240999342228c18e406d933a12e4005806d1906267c41d89a51b0e108c08e406d801626544cf806d0016267c055888f132a185c40282e7006200bc2ae89a5039e14b44ca8bc9178e00bc01888a30016257c30b874d0e921304074809902fa09f408d815f000a2bd204cc4d9005e00c4451800b12be069c4c1874d17922f1c3a480a700a6057c04c8c60814f136400584b909820e8405340e989b200c4005802f034e260c142804f059a05f41f980e881570b9c018800b005e069c4c18997050a02ac2ae89a512be228c26c804f059a05f41f980e88157265c1428031001600bc0d3898309b2013c1668abf02fa105409a8997157e260c16680ab0972047209ac9a512be0fcc0744129834e06240a98d950276134c2ed8d8280f70afc1a1807a82470fac276406d85ce13640d383070e9a2f245e3874903ae12e4260827d00da357c132853d18361b84029804f036e33b415540e9930635dc0748c61019d04564ce83e3098212e42e6808716e2334c089c93f0a9209c2087c3f305a1016640e851300b100f637a826d007a04d412d4105855208a2059c0e5134636543fc80b280db069c0878b5680972a1c1c783d50d860872023c04b07a500f614c86f4801f2694615852513420fe40898c29004a09f42c781a104c6097c0ba83f91856269429284d90aae156c4d0899d010e11d4007887b0c4600f43d682f30f7a20443078845044620142a4820f012a306c03d8047057e041201ec87b0c4604f403683ba801f30a429289a1185626744d28087121209f42c781a104c6097c2ad855709b205d4007801307f229e41dd8219012a18c403685f1130a224444481230eba088c2a4830506de00f44ab894b09061d8c50581630e960afc195807b0a9a0452091c9a507f209f40d0826304be155c2ad817514f2025429289a109b20f445d382e71645044e017800b037e1d743de899507ae002a01ec88911221eec3698631134a228c051808704c629dc3c7827b09f607b44a5820102c6063c01e869c80db32f4036407d8e6e2fb461587df186e2ccc03e80dc80cb1cdc6008bed08de079c2038064820b184c3ff827881c318d431882588163347c18a83c90bd60382056c0b1015a2f5a064c47f0bc9024620a82e70b2618942594025804a000203ec4e316a10196057806480d30bac5668bed004900c60008030807f021c135852703e1) (ReplayFast.packedGroup 6 0x185c4028877024e009c3258011017a1bd44f9841d0c7e007426c8995000a002c037899d133e223c036861717fa0b9c29c8031005e042408b8009100a21dc09380270c9602f400f827f0016267c0178031024e0cfc19d833d0052156c60c82608053026c44b401f93fe2724262845311722f0a00ec1e90d9202ac05088c08023065c017819b00622674002800b133e049c4ca806f111e01b430b804b021213644ba8ccd004e045c004880510ee1cfc4da80bd020a32e46a289f700d6360c68582e7006600a400e801108b6115c43a4011963a10ec000808d080e040439b8c1f149e2fb408884e5074a00bc00580bd006202cc00880fb15d900764cf89950016223c30b806d100a21dc018802f0212045c093802700de23c403589b500121cfc019890501ce019c0cb819b009613641ff82e70d9219f406c8c5d003e046400e403380621ae40d9802f021234bc0e182cf0fd600cc409400580d22654174827d034e0b9c0178031008a002c2e384d9000a013c01a815500a200f418c8d250e221c6c46f400585ce09f44ca8325157e00c40d38169014e0ba400580f9000a19fc074899e817b01a42e3402180d202f2003c069000e2692008c069004200444d2408380d2020a02cc06900b1049e0348058816301a405840b380d202ca092c069025101c60348070801f01a4007400980d2002208ec06902f1046e0348188822f01a4092404980d20122037c06900dd045603481ce813701a404d89a4804701a4011406780d2019a089c0690991043e0348cb480bf01a402f405d80d2017202ac06900a90436034814680db01a4036404d80d20132084c0690089009e0348026820b01a449c410380d2008201ac06900160b9c4ce827d132a0c9455f8031034e05a4053802f008a171c01a83fd05ce0fcc1f282330b2100d601a80aa800b01a40178031008a002c2e380ab02f6116422b86971a020f54002804681f300c4005899503321c5401e40a780d200bc01880450016065c0cd804b190e1c6c44e817b08ae083a035c06902060b9c005802f021226542778821103e267c43d80a70062171c022844b02ae12fc07c8069005e00c4022800b132a1ae439a889d00d6114a07cc19304da01a4081899d001600bc0828109132a13bc40b8205133e21ec30b805f014e00c42e380450896055c0e280ab088e03e405183b28213002c447899e820b31ec4ce410380d22674018800b132a267c0368617111e041445e88bf17fa040a082c069001600bc0188059133d040e17380010a520adc25f844d047e2e0c11b8608820300045f68b1d174a0bac6008acc81ff013c26c800b013e0e840c2810f01760ebc080406980d22672063cbed18021cdc06340fb9856033a075cccd01d503e64cb888f03d103c667b8a2502fe01e2075ccb90b6d0396161899c81c7054419a404b83661ae402540db803600b405d40d785361bca069cd8318da15f403bcd95134626846c187f900ed00de685899d079200da067cc010ae5031e5668ce919fe30a40098be8817f265403a89a3064631cc0ef40bd80da320c11a800a81770b9c05f40939906024c5b8880681730cec19e8a7102dd01de510824900f1011e17380468007000c03b80fe80f3000c03c8102807b055401e40b7800202da05ac0bd133502ae0988030814f157436389a480e301c44d240939906024a051c0910d21008e01182c6813b024462d408181220202049c2b91689000e00185688123028c000408d80022fb458e810903cd022e01787f90061000e07d800301a5020e04889a4801300244d24079800603e203bc00301e101be2a389a480d3000c347406787da269202fcc27134901765bb89a480ab26344d2404d908a2692022c8a31349009e4a589a4804722cc4d240218eb6269200ec8d70032007442c4015802630a2001c99d0005001e4d1800b12be26544cd88a30da61e7404186070e4e1c1c38f88df05ba090a001c00309b20b9c005853f000e0f0c1cd839907260f1c19b82171565001e00387d908421364173814f00fe344409784ae8007001c4ce80030fb2108400a833105ce021c26c802106c214fc04e8ab317b2085c68a85cc8043344405a804d0e8a0f8c02283e903a1000e5d28d0b133a044c5f68015176e0e4439b80031336351408d89a3004e1fe46148d950046309c65c8c01080e0c7c2008c3701560e9402a8b3309c629fc5668ce9072a036c02e836905ae038c1588d8300be13e401082090b0a14d4093813705861bf46368a2100ce266c6138ce280cf0b640ad405f933a001c3ec405d863e02ac4ce80071a2202d417384d9000e017428084aa80bb267400a84d9009a1d1400383e9010e14645f9833103a1015617282ed0a75008e4ce8015132e0b9408b83e305da017200ac00313361b4c4ce80550006266c00a8c271972046c4d1808b133e20ec4a48ccd1852044c5f6888f100a122c3248b1f0212079c2038c37149e25d420089e7063e0fa401388a312be24ac03c828d05e617cc600805f1b061cdc6a287f91b2a001c28c8087021a0a544068b8502c616445d2806919d22bb407281370dfa28840338d0b168e0b0c636815b05b2338c0dc830d16660f941fd83ef0045019e5a58b49033a1a4c02540158226000c4cd808b000e00544ce405d81560f32011c2950606085421b8c5f00760ac43ff4015932e))) (q (q (ReplayFast.packedGroup 6 0x2bb422a80cf0ffe02746144003862a00044ce83e31a1600945f68ccd01d603740678c29001e01d4119800d00060f32004c0091a8a31b2004c58b0011004602f80ea8013002403b800b800205ec269899d00c600144cb8631004a05842a2827705ce0b2c1208011042e2a8c009803f05160fd40e0810b036a002a009c00105ce15140bd802502c2134c10b8aa30f4200fc105828b00a6306c61280b90a4211fc06a401180020b2c120899d010e0f4c4388455023e0fc4293847a80171484064400983760002002c001133a0f8c00240078002332c64184a8800b00040278289000a0b9c26c8d1d1a2a1ffc4ce8531154602ea002c00500022674176800704da098c28980010fbe0b94369848b1a35001e000808705da0a24012851302ea11d44dd84d9009e02ea002c289133a2d1417384d9013e34542e785cc8007173445b4001999a000c59a8b1d174a00c4017800511de265447886990af2267c00581271176360c4ba8d0b133a00045f6808d000e30ac0958011069a30dc169899b002600246a28c03016616145ed4005800a000c4cb804f09b2002c4cf806d05ce001c6158ba50022266c009800900022fb40178031021202f458e8ccd002a2bb45ed8cb9130a161427f82a517822eda00acccd12ea00c468584d9133a001c4cd800117da0234615812b00220d3461b82d3034e00246a28003132e300c0598d831486149420880cb077500160038c2b0022267c4ca8ccd001601b40178031021202f4082899b034e000c4cb82850f0609b400a8cb915da00045f6808d069a30dc60184d912ea342c4ce812702560b4c0048d450166360c52188bb003a00c4005802f00022fb4046800718562e940958011069a30dc1698d0b133e265466680dd006e25d40368109017a04144cd81a70006265c142878304da005465c8aed168e03946a28c6d0b160b9c0458125024e267460180090166360c45f88bd1176004c14f82a118020ca422987370346001200ecc710fea17445e082cc802b265430e86210062002c017802b0b5e242409f820301ad001e001800b000e03141dd4007999a25d40008bed011a044400a8cb9080e11744f38d0b02021cdc60f80eb006e30040048d951a8a000c59a8c2919d22bb45a380e518da162c08d82d5123606e40a68031133e002400340158016267c036802f0062042405e89950092043c0818c3a8023040439b8ce88013000c0398996800b2c74152810119d200045f68be90372072c12982d4800700c4005802f05ce26544cf806d0c2e223c5fe81270a5a000c599828901fd000e04580091b06002c0008bed011a044420381010e6e307c2728b1d000a2edc0e68ba5054a031c1698d0b199a037401b8d450dfa25d44ca806f19722bb45a380e518da051400a8ce305aa04ec0b580028013002c0008bed011a044420381010e6e307c272899500de32e41d28d0b163a00145db81cd174a0a94063818d006e0024615899b002616140e480e51a8a31b42c582e70116049467182d4801300244ca8031001600bc4ce899f111e01b430b8bfd00de0b9c5c3841d056e12fc2448127117e22f445d80050002042405e804904d20cac54d8bef17061fd421a84310ffe17440f1801f03a6067a004c031005e0024005899f024e22fc45e806d05ce267444789950c2e2ff415b84bf035227dc134899a8013342c4ce82e712ea004417380310016267400089950c2a008c0d58009097e14a45398981086a01fc0f18375133e017c2c8806d09e900266c180088023266c0d387db126600446c18d45003900260028995004618540d380550352353c018800b005e00045f6808d0222101c0808737183e139458e8bb7039a2e9415280c705a6342c66680dd006e042405e804912ea0b9c4cf806d111e01645fe8cd10a5a32e45768b4701ca15f407f8031001600bc685897500022c740028bb7039a2e9415280c7199a223c0368995021202f402486150046069c02a8cd119722bb45a3808d080e040439b8c1f01ba2ccc00a8ce303d600246a282d48047267c00289331b0600c4005802f00022fb40468111080e040439b8c1f09ca2c745db81cd174a0a9406382d31a16333406e8037021202f402489950c2a25d4036888f004601645fe8cd10a5a32e45768b4701ca15f401382e7051203fa013cb33002a246c0f580091a8a0b5200acba5000a2edc0008737180226545ae8b1d016e0054083401f89b216441e98ba1061d0076000808d080e040439b8c1f163a00145db81cd174a0a940638bed002630ac2c28165022213941698031016633345ed4011800a09f40d3805715950026017811d0a0603c2002c0050e562652002c00117da0234088840702021cdc60f84e5132a002c0378cb9074a26746a2806b1b06342c00286d3185633a40c680370dfa0004046840702021cdc60f8cb919d20e545d2897517da044427283a51802022c0188ccd15da2d1c05980e518da051403c816b02760b5467181b915760c2a002c031001600bc0848005133e01b408b8009132a223c30b880510ee049c013899d00de25d40008bed011a044420381010e6e307c2728cb9074a35142ab855b00d6360c68582e7017a0044136879d0f5228a461589b104de33a4201818f072a058c5eb8ccd19462bb405984d117860902008c031001600bc084899f00da045c0048995111e) (ReplayFast.packedGroup 5 0x244131808703e200141b98379162e26d405f400d80260004001899b0122098c4d184d104b209cc006803f060602fc5a18039180d004e1828c73014a004a008c0011346000c4cd80750c6a030c6398010802724f41e640118002268c001899b00ea001404784d10596005c079805d10ce0fd4508809701c5001e00080031336098c04380a304b2030c060881d13020abc49e40058002000c4cd809117da00143ef8b3308de079c088899d00da0f246a28d0b1a3e30ac2038c3709ca020c11981630042001c0088001133a0f8c01089a1009a204440f810d00c61734049401199720e942f580eb00c60c5404280d28013000406080c304c602444c8400589b200144d08009133900362ad82811abd0026000800313360204179809104c6021c181807501460a3c4bc82151796010c061804104b217341e98281057e0ad404a833505c61214091400580020bcc001899b0122098c002899d010e00241478217170a02b423a81f50a5a0334000899b0122098c04381f502c600fc03a830307c629e413982811686003401c83cd058a0ab40e3400d80020f8c4ff8317098a0ae40a58061100d002600080031336267413180910606001417980110b2200340048215002612ec0918b6f07a6018a004c00104c616441798091010e00241f181f1028614b400d803b01b6005400c808913fe03dc0688807055a207420a875e803700040488263010e07d4006830307c60f4c66982bf16de0ac429c8823073e09041ce80390306312428940118002000c4cd83c7012e086403a83e3116e318c0ea40098002098c04880810022164421f400585e6267400080030fbe265c4cd8b75000a00041f1826300e201bc05f80ed022a0c243b240058002000c615899b01222fb43ef8b3308de079c2038c371a1600145d280ae800b033c0f78d4504c60f2408884e5049e2dd400d8d1f0bd60c54069851b000231f4001899b00ea1f7c4cb8635018605745b78005013200241e9401b8002098c048843300222daa00cc0010076006c00c881f098a202a00ac00105e60ae440d8960802700041f18b8301dd00362ab800c802300041318091087a10e40f6400f89960482006c001133a098c054400b846a0002004c00118e620745b6816c800b0b2c2a283c703c2025c19040038002000c0dd89a0800700945f68005166611bc0f38407132e1cdc6008139174a01942728003133a342c0048d0b049e004401b40099a3e0f2412785ea80072e940048005166602bc012806500c626740018005166602bc0128065000201b4012899d010e342c0318005132e2fb402f800b199a32e407589a312ea039408a8b470a5a)) (q (ReplayFast.packedGroup 4 0x85c0568bd7019a11b2005c02d0265002600080031336098c28d40078002000c4cd8091010e098c00489a112f2028c03a80050fbe010c003899705022c64434812d0002000c4cd809104c6021c051852910f6002c02d851301860cca004c0010006266c048800504c600242a485451346365468581090ff21f7c14a8d45132e085c10c81fd000e03846c1805d0002000c4cd80910e6e2fb4600813918561f7c599846f03ce101c61b84e50a5e333403e80b080130b9c000800500061f7c4cb800d1a8a266c008863510ce01741fa8009001e07fc50882c5103a0e2a007c0010006266c04882190e6e2fb4600813918561f7c599846f03ce101c61b84e5042e265c29783f504c6003c00080031856266c0488bed0fbe2ccc23781e7080e30dc1e480990026033c5d280ae801f1ffc2e683bd057e003c1af83b503f602d42ad855713d601ea008c0010006266c131851a801b0004001800d00221f7c599899b01222fb46158015019e2e9405740158002000c3ef8d451336024439b8bed180204e4599846f03ce101c6158c3709ca098c04381f10a5a0424089897907920b4c009cd1f199a300c0a480d3062a342c06e401193360bfa006c0010006266c048826317ae01d400289a303ca265c4348011001a0004001899b134607944cb80110596) (ReplayFast.packedGroup 3 0x4cf899d000200146ca89a30006266c0048d45018602440038d0b00da01d413189911342360c3fc800b0002000c4cd80910e6e2fb4600813918561f7c599846f03ce101c61b84e5049d002e05880010006266c0488c2b17da1f7c599846f03ce101c61b8d0b12ea280400580cf199a300a005cba5015d00160008003133601d400480c3000e31cc2a2806d19060b2c268800d000a0fd41738158800b0004001899b0a8a01d400480c3000e31cc16584d1001a01b464181e10c6a1f7c4cb800510d6294400582e701be13bc29c804680170004528806d19060784001899b010e02ec07e80f500150036000809104c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400001040000040200000000000000008000480a00000a4900000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400001040000040200000000000000008000480a00000a4900000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400001040000040200000000000000008000480a00000a4900000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 47, 50, 53, 55, 77, 79, 87, 90, 107, 173, 182, 206, 212, 234, 250] 0x4000400001040000040200000000000000008000480a00000a4900000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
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
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j14.mp hpred)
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
