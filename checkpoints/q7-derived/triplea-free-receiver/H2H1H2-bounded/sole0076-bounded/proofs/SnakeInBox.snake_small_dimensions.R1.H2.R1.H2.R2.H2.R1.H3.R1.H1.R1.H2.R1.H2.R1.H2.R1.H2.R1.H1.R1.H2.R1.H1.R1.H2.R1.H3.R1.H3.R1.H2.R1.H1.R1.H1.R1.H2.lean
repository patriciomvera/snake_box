import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x63e)) (leaf 0x1ea2d459835)) (.fork (leaf 0xee17c2b853) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18e23c43883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a32c4584b)) (.fork (leaf 0xea1942a835) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xea19431845) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23644c859)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10a20c02803)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1be1842f85b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a2344280d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b635469853)) (.fork (leaf 0x1f21e434859) (leaf 0x128820))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x16a2a452825) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61ac3182b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1141f7)) (.fork (leaf 0x13a26c4988b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1ca38c51863)) (.fork (leaf 0x1021fc3e841) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1822c4578a9) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(finish h)⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x16e2cc53897)) (.fork (leaf 0xf21642a819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x108177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c24829) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x115197) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622b45582d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x380400610bc17028020) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1e23bc6786f)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1b235c69897)) (.fork (leaf 0x102a03) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x43)) (.fork (leaf 0x16e29c51827) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1b234464849)) (.fork (leaf 0x1de1fc3782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1de39c718c7)) (.fork (leaf 0x114a27) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(conC h 9 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc21642b819) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19224444885) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1da374668c5)) (.fork (leaf 0xf21dc33837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1822844e899) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1822fc58841)) (.fork (leaf 0xde19c31847) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3e47a875)) (.fork (leaf 0x16e2644b817) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11e21c07807)) (.fork (leaf 0x1762ac5182b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1be1fc3085f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23bc758af)) (.fork (leaf 0x1a625449883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235469895)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1111a5) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x19231c43847)) (.fork (leaf 0xda1942682d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23dc6c879)) (.fork (leaf 0x17626c4981b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1da394718a5)) (.fork (leaf 0x12621c42883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x820fc1e83b)) (.fork (leaf 0x1e230458831) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x16e29c4b837)) (.fork (leaf 0xbe16c2984b) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1962ac4788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1f21e43b859) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ca32462845)) (.fork (leaf 0x105169) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1422644a819) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x13225c0c817)) (.fork (leaf 0x1da2b45282d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc5d83f)) (.fork (leaf 0x1c619c31823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23bc768b1)) (.fork (leaf 0x16a2744c895) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c64899)) (.fork (leaf 0x1fa1f43d875) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7f07e)) (.fork (leaf 0x1622a4538a5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21d432855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3105209411821441004) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1d638c35863)) (.fork (leaf 0x1762cc51893) (leaf 0x18ff182b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 98 [100, 114, 34] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ea2d44a835)) (.fork (leaf 0xee15c29817) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23a4648a9)) (.fork (leaf 0x15222443885) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1131cb)) (.fork (leaf 0x10c175) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1121fb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1101bf)) (.fork (leaf 0xee1a433863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x16e27c4c897) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11221404805)) (.fork (leaf 0x1d62b45588b) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1be1842f857) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x820c414811) (leaf 0x1121ed)) (.fork (leaf 0x11518d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1f43d83b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b452885) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1b43582d) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x13a26c4581b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021f43c861) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1e22c456831) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 8] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf21842c819) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13623c45883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b869) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10613f) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x19a32462885)) (.fork (leaf 0xf21a424829) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3e47b877)) (.fork (leaf 0x13225c44819) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10714b) (leaf 0x3a06c0a813)) (.fork (leaf 0x1622b45282d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c619c32863) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x105133) (leaf 0x1131ef)) (.fork (leaf 0x13a25449885) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021f43d86d) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x103145) (leaf 0x78070)) (.fork (leaf 0x16e29c43827) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfa1e43a865) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1422744a81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14a23444885) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1f23643c859)) (.fork (leaf 0x1762dc59893) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 55 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x17e2dc598a7)) (.fork (leaf 0xf21842c855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1922a444885) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3344684d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1141a1) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x400608be1702c050040)) (.fork (leaf 0xce18c23827) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e22c0780b)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1021842f859) (leaf 0xbc571238))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1a62cc4b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x4e01c)) (.fork (leaf 0x15229c51827) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1b2344648c7)) (.fork (leaf 0x1da1b42682d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23a46c879)) (.fork (leaf 0x1422744d895) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x11621441803) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x102151) (leaf 0xa213424845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fa3c47686d)) (.fork (leaf 0x19a2744688b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e234464851)) (.fork (leaf 0x1f21e43a869) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x16a29451885) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a31442845)) (.fork (leaf 0xf61bc35863) (leaf 0x122894))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1b226444819) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x620b414825)) (.fork (leaf 0x17e2c45788f) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1822fc5b83f)) (.fork (leaf 0xd219431845) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235464899)) (.fork (leaf 0x1021f43a83d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce12423807) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1d22a452829) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1d432855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1f23c4748e5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x104e02262))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x19231444885)) (.fork (leaf 0x16a2cc52895) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x16a2944a835)) (.fork (leaf 0xee15c29847) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3185309611021c41006) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1b632c4584b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10f1fb)) (.fork (leaf 0x17e2844f88f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc458123c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x16e2644b893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1111d9)) (.fork (leaf 0x1fa1f43683d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5209404805)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xfe1842f857) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1f43d86b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x19e32463847)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd259d244))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1181f7)) (.fork (leaf 0x13a26c4981b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1ce38c51863)) (.fork (leaf 0x1021fc3c841) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x820f41882d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ee2dc59897)) (.fork (leaf 0xc216424819) (leaf 0x11a804))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x11e23445883) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc3a869) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a432829) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1b22844c897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x19e23c2780f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13225449885) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x64048)) (.fork (leaf 0x16e2bc53827) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x10116f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1422744a88d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x14a23442883) (leaf 0x130830))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1b634c2d853)) (.fork (leaf 0x16a2cc51893) (leaf 0x188f0a612)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [65, 70, 82] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21642b819) (leaf 0x119882))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19226444885) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1dc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1822844c891) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1822c450841)) (.fork (leaf 0xee19c31847) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e25c49887) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1322240c809)) (.fork (leaf 0x1762ac4582b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1f62ec5989b)) (.fork (leaf 0x10aa13) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a626c4b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xca12422805) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1ae31c43847)) (.fork (leaf 0x1da1f43684d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23d474879)) (.fork (leaf 0x17626c4581b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x12622c42883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1131b1) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xbe16c2981b) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13a23445885) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e234466891)) (.fork (leaf 0x1f22043c875) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa33462885)) (.fork (leaf 0xf61b435863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14226444819) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1a432863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23bc688b1)) (.fork (leaf 0x16a2644a885) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646b859)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae12423807) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1622a453829) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e3346584b)) (.fork (leaf 0xf21d42a835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x131832))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1021fc3e87b)) (.fork (leaf 0x10f1b3) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xc21642b849) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19226444887) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1ba344668cb)) (.fork (leaf 0xfe1e43b857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1161fb)) (.fork (leaf 0x1822844f89d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x118a2f)) (.fork (leaf 0xd219c31827) (leaf 0xc6585308))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1ae2644b887) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xf35df258))) (.fork (.fork (leaf 0x19214424809) (leaf 0x5a09406805)) (.fork (leaf 0x1762bc5582b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1be1842f84f) (leaf 0x11c808))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1a625c4a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b2354698c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ca2d452825) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1b43284d) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1762744d81b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1021f430841) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfa1d41e835)) (.fork (leaf 0x1822c454831) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf216424819) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19623c45883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc34859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1c62cc51883) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1aa32462885)) (.fork (leaf 0x1d21a424829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422644a889) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1322540c815)) (.fork (leaf 0x1da2b45288d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c619431823) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e23bc768e9)) (.fork (leaf 0x16a25449885) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x107145) (leaf 0xf3)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1e43a835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1422744681d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f23c4748e7)) (.fork (leaf 0x18a2944a885) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ca38c32863)) (.fork (leaf 0x16e2cc51893) (leaf 0x18c711620)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xf21642a849) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1922a44c889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1c62ac528a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x400608be1782e050040)) (.fork (leaf 0xf21a433849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x1622b4558a5) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x380400610b816028020) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b235c698c7)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x5d03a)) (.fork (leaf 0x16e2a453827) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1b2344648c5)) (.fork (leaf 0x1de1fc37867) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c718a7)) (.fork (leaf 0x12621441803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x106151) (leaf 0xc216428849)) (.fork (leaf 0x16e2d459833) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 100 [98, 104, 108] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfe1842f85b) (leaf 0xb7567236))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23b45686d)) (.fork (leaf 0x15a27446885) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1121d1)) (.fork (leaf 0x1f22043c869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16a2a452885) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xde1ac3182b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1111f7)) (.fork (leaf 0x13e2744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1ce39471863)) (.fork (leaf 0x1021fc3e879) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x15229c14827)) (.fork (leaf 0x1de2fc5788f) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3045f89f)) (.fork (leaf 0xda19431845) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1aa2744a885) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1f236464899)) (.fork (leaf 0x1fa2043e86d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1d22a444829) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1d42a835) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18e23c44887) (leaf 0x105603404))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x19a31446885)) (.fork (leaf 0x16a2cc52835) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1ea2d452895)) (.fork (leaf 0xbe15c29817) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23c4748c9)) (.fork (leaf 0x14e25c47887) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4d88f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xea19431825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2d44a885) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xd214424845) (leaf 0x3205404805)) (.fork (leaf 0x15a2ac5188b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2b84f) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b446885) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa34c49853)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x16a2b452885) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd618c2582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1161f7)) (.fork (leaf 0x1762744d893) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1d639c71863)) (.fork (leaf 0x1021fc3c861) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1e2304588af) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xf21842c849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x115189) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021e43b875) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf21a432849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1422644b889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x15e23c1780f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x13a2644a893) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1be35c698c7)) (.fork (leaf 0x10317b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xc3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1d236464889)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de39c718a7)) (.fork (leaf 0x14a22442883) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762d459833) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xb215c24819) (leaf 0x119802))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15226444885) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1ba3346288d)) (.fork (leaf 0xf21dc2b837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1822844e891) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1822fc50841)) (.fork (leaf 0xde19c31827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2644b817) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xb21240c809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1be1842f81f) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1a62cc4a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1161a5) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1ea394718a5)) (.fork (leaf 0x14621c42883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc214424811) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x181efc5f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf617c2d853) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e43a869) (leaf 0x12789e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x15229451885) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19231442845)) (.fork (leaf 0xde1b435863) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22844c889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2b44682d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1c61ac31823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1aa2744c895) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23646b899)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15229c52829) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21d432835) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a2544681d) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3105209411021441004) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1021f43c875)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1e23a4688c9))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f23a4648a9)) (.fork (leaf 0x19222443885) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1a2334658c5)) (.fork (leaf 0xfe1e43b867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1141fb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1171bf)) (.fork (leaf 0xd219c31847) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x16e2644b887) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1921a428849) (leaf 0x3a05406805)) (.fork (leaf 0x1d62ec578ab) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe1842f84f) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1161ed)) (.fork (leaf 0x1622844888f) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1ca2d452885) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ae32463847)) (.fork (leaf 0xda1ac2682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021f43c841) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e2304588a9) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b21842c819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1f22043c877) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x10ca17) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1c62ac51883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x19a32462845)) (.fork (leaf 0x1d21e434829) (leaf 0xccd92242))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b22644b819) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fa3746689d)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1a624c29813)) (.fork (leaf 0x1da2c45688d) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x10a133) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ae34c63897)) (.fork (leaf 0x1fa2043e87b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x105145) (leaf 0x73)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1e43a855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x18a29446885) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1021fc3085f)) (.fork (leaf 0x1762dc59833) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x17e2dc59897)) (.fork (leaf 0xc21642a819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15222442809) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee19c2b837) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1c629c528a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x400608be1782c050040)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc958b240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e25c43817) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1131ab) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1021842f851) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1a626c49883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b232463889)) (.fork (leaf 0x1de1fc3786b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14624c42883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x104151) (leaf 0x19231c24847)) (.fork (leaf 0x16e2d459893) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc217c2d84f) (leaf 0x11b886))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x1f21e43a859) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ca35462885)) (.fork (leaf 0xde1ac3184b) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x10d1f7)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x116a2b)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1fe3045f8af)) (.fork (leaf 0xea1b432863) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23a4688b1)) (.fork (leaf 0x16a2744a885) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1f23646a899)) (.fork (leaf 0x1fa2043e875) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1622a444829) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b63346584b)) (.fork (leaf 0xfa1d432835) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x12e23c44887) (leaf 0x105603262))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13a25446885)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ea2d452835)) (.fork (leaf 0xae14c23817) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23c474869)) (.fork (leaf 0x13222443885) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x3943a86d0ce19832c6104a)) (.fork (leaf 0x108175) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4d88f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xde1a433863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x13225c49817) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1151d9)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xd212422809) (leaf 0x9211404805)) (.fork (leaf 0x1762b45582b) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d83f0768ea1c83305606c)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1f43d85b) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x16a2b452825) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1762744d88b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1d638c51863)) (.fork (leaf 0x1021fc30841) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1e2304588ad) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 118 [117, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b21842c849) (leaf 0x11a884))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15623c4688b) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1f21e43b875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1c629c51883) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219424829) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1422644b819) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x3205c0a813)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x101133) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x16a2644a893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1be35c69897)) (.fork (leaf 0x1021f43d875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc53887) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x108a0f) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1ba2844e895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18a29442883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1021e430859)) (.fork (leaf 0x1762dc598a3) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21642a849) (leaf 0xb0559232))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13222442809) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xee19c31827) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d45a875)) (.fork (leaf 0x16e25c49817) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021fc3783f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xd212414809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2c851) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a19424845) (leaf 0x42004)) (.fork (leaf 0x15229c51887) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b2324638c5)) (.fork (leaf 0x1da1f43682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23d46c879)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14622c42883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x1021fc2083f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf616c2981b) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x19a23445885) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1e234466851)) (.fork (leaf 0xf21d434859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x15a29451885) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1ca33462885)) (.fork (leaf 0xda1ac3182b) (leaf 0x122814))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22844c819) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1fe37c6785f)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1c628c31823)) (.fork (leaf 0x1622bc5588f) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xea1a432863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1aa2644a885) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43a86d) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1622a452829) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ea1e43a835) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ba2744681d) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f23a473869)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1141b3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xf21842c857) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15224444885) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1e43b837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1822fc588a1)) (.fork (leaf 0xee1bc33863) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x9a11406805)) (.fork (leaf 0x1762ac5188b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfe1842f81f) (leaf 0x11c888))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a626c4a893) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ce32463847)) (.fork (leaf 0xfa1b43282d) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc74879)) (.fork (leaf 0x1b62744d81b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da394718c5)) (.fork (leaf 0x1021e430841) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1e230458891) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b216424819) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x15626c4788b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1f21e43b869) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca32462885)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22844c895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1151dd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xda14426845) (leaf 0x13a2540e815)) (.fork (leaf 0x15a2944682d) (leaf 0x1706d95b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1c61ac33863) (leaf 0xc057923a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23bc768d1)) (.fork (leaf 0x13a2644a885) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7e07c)) (.fork (leaf 0x1131a7) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ea1f43c875) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3105209411822042804) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1ce38c33863)) (.fork (leaf 0x16e2cc49833) (leaf 0x158900)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 61 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x17e2dc59837)) (.fork (leaf 0xb215424819) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d638c658ab)) (.fork (leaf 0x19226444809) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x106a0b) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x400608be1782e058040)) (.fork (leaf 0xf21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d45a875)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12223c0880f)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x380400610bc16028020) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1a62cc49883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca13422805) (leaf 0x60040)) (.fork (leaf 0x1ce2a453827) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d2364648c5)) (.fork (leaf 0x1de1fc3784f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1422744d81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14621441803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x19a32c2684b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a27446885) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1ae35469853)) (.fork (leaf 0x1f22043c859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x10e1c5)) (.fork (leaf 0xf61ac3184b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x112a23)) (.fork (leaf 0x17627c4e89b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d639471863)) (.fork (leaf 0x1021fc3e861) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda19431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x13a25442815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f236464859)) (.fork (leaf 0x1fa2043e83d) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1201c02803)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1d63346584b)) (.fork (leaf 0x1ea1f43a835) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14e23c43883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x16a2944a885)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32e415bccaf056f327c15bcc8f056f31f415bcc75056f31dc15bc141056f1b845ac40f1804603c614580f1855603c615280f1855203c614980f1854e03c600d80f181e20ade14482b7998a0ade62a82b799be0ade63582b799ee0ade63f82b799b60ade64882b799820ade6508cb08047008c15bc2a71965008e01182b78526328a011c2a90047008c64942a9854a0aa61548c82854b0a9415bc2ab18d90a9614582a5854a316a145c2b305170a2c62042b398720ace1268c3a85130a24673400f801e0ace15382b385260ace01182b385520ace15582b3854a0ace67c82b399f60ace67382b380360ace66f82b381e20ace66282b399660ace65182b399260ace64182b398da0ace62c8289989a0a265ca8c4e81e3339c078ccb701e32eb465c401b99ce006e666801b9762333a007c00f00370aa400dc02300370a9c00dc29300370aac00dc28b0037338c00dcce50037333400dcccf003703c400dcc6d0037320c00dcc930037328c00dccb30037331400dccc7003732dc00dccb10037328400dcc91003731fc00dcc6b0037006c144cc4105133154144c0f51899006e61c801b803630ea078c2a501e30a2c078cc5901e3316c078cc4f01e33104078c0f11875003e144800f854e003e149800f8046003e154800f8556003e152800f8516003e142800f9992003e665800f996e003e659800f9946003e649800f9902003e641800f98ea003e636800f98b2003e62d800f989a003e621800f801e0ace6128c2a85530aac154c2a918dd0aae63182ab849e3192144c2a705130a2465a42a7994e0a9e0018ca885130a4c144c28919490a4e64b829384aa3262144c02305130a2464a40238566008e1548023990a008e643802398ea008e637802398c6008e0118c6485130a24149c2b319110a261498289851231ca149c2a705270a4c63042a785560a9e1538c4a85570adc155c2ab186d0ade7ff82b79ffa308a159c28905670aa4638428985260a261448c5e85270a9c149c29318910a9e15582a7854e30d2155cffd05573fec61042a985120aa61528c5c85130a4c144c289188d0a4e1538293852630ca153cffb054f3fe460f42a585120a961458c4485130a4c144c28918610a4e7fc82939fee3072145c28905170a1461742899fee0a267fa8c1a850b3fd4142cff318310a067dd828196d63eda005c00b1d4509de0058ea084eb002c74f426f80163a72136c00b1d3509ae74c800b96c23a5a004c00900172fc40054269801209a65f7800a800f0024003cbed00150016002800797ca001a133c00504cf2f8c0034265800a09965f0800684c70024131cbb70015000e00280039756001a000c00100072e940014261800209865d1800284bf000412fcba1000509560008255973e000a127c001049f2e64001424d800209365c8800284932db4124cb6316f909065b5824196c22dea11dcb6304772db45bc423996c208e65b58b76846f287c0054235943a002a119ca1b0015088e50c800a8443285c005421f942a002a10eca130015086e507800a842f2834005421593d2002a108c9e50015083e4f1800a841b277c005420b93b6002a104c9d50015081e4e9800a840b274400541ff939a002a0fcc00b03f3271c00441f7801607de4e2800883eb002c0fac9c3001107c600581f1938200220f7c00b03df26fc00441eb801607ae4de800883d3266c00341df932a001a0edc993000d07664c8800683ab263c00341d39316001a0dfc989000d06ee4b68006835325a400341a792ce001a0d2c965000d068e4b080068343257c003419d92ba001a0cdc95b000d064e4aa80068323254c003418b92a2001a0c3c94f000d060e4a680068303252c003417f800e05fe4a4800482fb001c0bec947000905ae003816b928a00120b4c00702d3250400241679252000a0b2c7bd0005058e3dd800282c31ee4001415d8e5a002a0adc72b00150566394800a82af1c9c00541558e4a002a0a5c72300150516390800a827f1c7c005413d8e3a002a09dc71b001504e63838002826f1c14001412d8cbe001a095c65d000d04a632d80068237195c00341178caa001a088c653000d04363288006820f192c00141058c62000a07fc62b000503ee314800281f3180c00140f38bfe000a078c5fb00050396261800881af130400440d5897e0022059c4b7001102c625a8008815f125c00440ad892a0022055c48d001102a62458008814f122400440a589020022051c47f0011027e23c8008813b11dc004409b88ea002204cc009013311bc00540978012025e236800a812b002404ac46b0015024e004809388d2002a048c4370009023e21a8004811b10cc002408b88620012044c4090009021e2028004810b100c002408388020012040c3ff000901de1fe800480db0fd4002406587e60012031c3f100090186002806187d2001a02fc00500bf0f94003405d800a01761f1800680b7001402dc3e1000d01661e1800080af0ef40004055846e0002029c161001101460aa8000809702bc002404981560012021c0a9000900f605180048067027c000402f800200be04c8002805b0004016c097000500ae000802b811a000a014c0010053021c001402780be0002012c0590001008e02b800080430154000401f80a6000200ec0510001006e0168000802f00a40004011804a0002006c0210001) (q (ReplayFast.packedGroup 6 0x1266437889c853f2d6c14fc29d053f0a7c24cc0e10933063c5b94497829a2d62242cb57090b17e4242cbf90be106de54381b7980a29fa0d5c1ab036f06dc242449596b6125612e829e89272da4249c455092729fc249ca81092727b4248ca270491123e1da8b66891b2a14246cc0b1501122e3808b5889131c44244cb59090f01d40a44483819208e2240c47f0903156c5b8447f95fa11fe5b7847f8aa62d7223eca0508fb0e2457043b7876e2d9a23dcb7108f721bc23dcaf916a111e65ad8479853a11e63f1847984ba2d7223bc97f08c511d649b8b6688e7042c239cb83021d0a7614e8b5a88e321dc238c86f08e32d6c238cb5d08e3097414e446f859a2d72236c7c708db1f44236c177044911ae5b8846b954e11ae43b8b5088d32d9c234c3cd069b0d341da4467844a119e117846780a6119e059824088c7280c56d446182922d6222fc0c308bf02d411c445d8e7211763ef8816871f0e3c5b2445796b2115e37f845798021c0222aca5508ab2934124429b85362d6a228ca6308a32994124444f8f8e225a225c0c50897031c40a443796ae10de31f8435915217ba219c0c5086709e4219c747102910c652c843194a60922217cb6f0b7d109e5028427940e0722211c175084705dc211c17b08472d5c210c67b1015107e33d841f8e7a205220ec97f083b10bc5b2429985322d6a00cc01916ad104e2098f408833104c7a1441588263d12207c40f1f19104e79e841384ce3cfa207cf87081f09a47c4440b87de102e11d840b8fb620521edc3db1ea910261ed8f56880f0f6c7ac44059ec610162288f648807091c201c7cb03a110065ac840187de100611d84018d861bea1ffc24303a10ff6003848487f72d7c1fdc5bf07f72da41fdcb7107f71f2c1fcc86f113d0fd62df8b7087e71f2c53e43f190c22d721f7c66b07df1a0411d42a185422d6a09ac6cd026b04d45ae43ed96be0fb63888896872b0e545b2439387262d921f5c41f07d7104c11c43e9884a2d921f3ca0507cf281c0e5420b95be082e56d820b84160f9e4fc824887cb106c1f2c41104710f8e5af83e190ee227a1efca9707bb16245b743db9ea20f6e0028f5286d71e441b540b181620f6e06b822c87b3092c1ecc2dd04fd0f5e53f83d794fa0f5e10683d7842e09221e3c17b078f09ec40543c593420f164d3823a82e705cc1e2c18903a10f0e5a78b70878303141e0c675078319c41dfc149077b01d45ab43ad800e0eb651883ac87672dc41d9cb4b0767076c5a843b18c7e246a1d7c977075f25bc11d43ad916e275a1d5c4a9075301340e343a794fe2da20d3cb5b034f20ec0d3c835034f1f6c0d3c1a704750e7e5ad839f8fb20e7e3b0883a873303141ccc17b073309e440542fd85fa0e6618d82fe872f1e0c1cbc78904910e362fb8b5687132ac41c4caa907132d6c1c4c51916e10e1e3a283878e6a09221c2c03f070b031c0844185830a08921c1c54b07072bf45b84381845a0df60ee837d83ca09021b6c04d16c90dae3cb836b83c20dae124836984d209021b3cb6906cf29541b3c9ed15090d9644b8b5e86c33fc480042d985b23c6a1aec2d91e310d6e16c8f1686a70b6478a40f181e2378a1a3c0f11bc10d0e0788dde868303c46ee433f81e2376a19ec0f11bb1003e0078d7085a70b4c6ae433b85a6356a19cc2d31ab10cde1698d5686630b4c6aa42b7856e34f2197c2b71a750cb615b8d3886570adc69b4329856e34d2011c0231a550c9e0118d2885530aa468643238552342a152c2a519b10c861528cd68197032c65e431f819632ea153c2a719590c761538caa85270a4c64e43198526326a145c28b191901fe03f8c7a862301fc63c42ab855631a2187c2ab18cd0ace1598c3e86170acc61e4285850a30b2184c28518550c1e7f98c1686072db455c430196da1fca17fc89f16bd0bce3eb82f38fc60bbe14f8b5a85db1cec40542e992620ba652d8a8685b72a9c56e42d99e220b660008f1281e33754078c2611bad008e15480239a22008e01180f085af03a416bc0eb05af2d6c16bc23905af1a7416ac26504750aa615282a985520b52011c2a90047008c67042a581960a961528cbe85530a94154c2a91985032e65b80cb9972031606280cb96b2032e33f80cb81962d5a16accdd05ab33c416accf305ab006c66b42a5854a0b561538cae854b0a9416ac293193d0a9614582a5854a323a145c07f05170a2c63e407f98ea01fe63b807b80fe01ee5ac807b8c8201ee03d8b56801f0b4c007c00f1abd0b4e6a882d384c6354a007c00f05a735046a7400f856e003e0078d3e856f34c415bc25f1a65003e00782b785520ade01182b79a5a0ade69782b79a2e0ade68c82b7856e0b4e66082d399c20b4e07882d39a1e0aee67e82bb976a33fa078c0f119e90ade68c82b79a2e0ade65b82b7975e32e2011c2a90047008c66342a985520ade1538cb085530aa415bc29319410aa615282a985523242007c28b001d0a9614582a5854a31fa145c28b056f0aac635428b85160ade15982b7850a0ade62a82b798ae0ade62682b7989e0ade61f82b798560ade61282b79712309a007c00f056f0a9415bc2a9056f008c15bc2a7056f0a4c15bcd15056f03c415bccf5056f344c15bccff056f33f415bcc7f056f324415bcca1056f32c415bccc7056f338415bccc1056f330c15bccb7056f) (ReplayFast.packedGroup 6 0x2da22a1c0bf02110fce50283f28a832a9c570453f94fa2da229ec07b0a7b01f437c4537819a08e229ac12b0475052e0a582488a671cf4299c73b0a671d04299cb570a6701d4113432796e20c9e2a48b5c861b0e24186c59d16a50c263eb881485ab1b0c16ac6cb04750b4e5b382d380f211a215bc73f056f1cc422a42b38be62d5a155c30d055722145ad4289902a0a2640582898fb20a265498454824f049c11c407f96b201fe073807f81b601fe0a7807f824e01fe368807f85aa08e200dc01b19d9003e007802385a6008e011807f9a82353200dc07f0037006c144c32119dd01fe144807f850a01fe629807f855601fe03f82b385160ace14982b3854e0ace06582b38036334a142c2b3050b0a1415bc307056f305415bcc13056f0c2415bcc25056f2e046134023856e008e011832786460c9e67f832799fa0c9e19385339a2e14ce5da8d188a633794298c2471bcd0c16298830596ba0c16299830596be0c167388305860a39ba298c5310a6b2dc429ace710a6b220c73745339ce214ce24e8e6e8a6339c4298c3131cdd14be799852f84ca3cd2296cf7f0a5b001c7c045299f2214a65b48529940e3e3a293cf970a4f00247cc45258a4a149e5ae852796de149e7eb852787063f52292cfd70a4b12047ea42379f8a08de1c48fc6843b149410ec21d16dd03ce07f80f381e62dd210ec4c1043b2d6410ec21d046f088c11bc2fb046f2da411bc48d046f24cc11bc247046f2d9c11bc07d046d149610e85258446148e5b4852394062a1a290c08f0471147e752851f91563a9a28eceb90a3b3aec28ec8d10a3b23145ba451981be14660708b728a2f2a9c56f41a996ca06a611d81a9875e06a656e81a98352239a28ac03f0905144e5ad8513810a144e04182968a2320e45ad450f96ba143e368850f8fc20fc2286c61916ad14265b38509924a1426375892085e3001411d425d8fba097612e8b5a82230444178c2f10a132d64284c2fb16dd0bc608882f184460bc65b482f1843a0bc61e882f1950e0bc625f82f180120bc628482f196be0bc61788b6e8a13300c284c7d10a132dbc284c7110a130bdc284c2e50a132d74284ca070a131424286ca0316c914265ee8509809a14260e38509821214260e4850982f614260bc8509818a142640a8509896214263eb8b5a8223088c088c21d02232da4088c3d1022312fc088ca870223300c088ca07022308d4088c1110a132d64284ca030a132d94284cb6f0a13091c284c5cd0a1316fc284cb5f0a13223c284c4e10a132b1c284c04d0a13108c0e345059f7a141654b8fbe89671f5c25942cf859e2d7211bc4d3045104461118111843a04465b4811187a2044625f8111846a04465438111980604465b781118f42044612381118b9a04465af8111911e04462608111940e044611b8111940604465b28111879a0446285811182221416117850588c214161cc8505958e141628684e082230024088c2350223088c088c4c1022308dc088c21d0223142c088c50902231414088cb67022301ec088c4cd02232484088c4c102232dbc088c223022308d4088c5bf02230644088cb6f02230024088cb71022312ac088c46b02231384088caa5022306fc088cb5b02232b1c088c23b02230444287c80b0a1f05ec287c22d0a1f133c287c4b1039d14365b785be8a171bbc285c6ed09791426260850996de14261118509846a142600485098a0a142623a8509958e142627085be8a0b2dbc282c1750a0b08b4282c4cf0a0b1424282c46b0a0b14145ad450996de16fa283c1750a0f13ec282c4b1039d11d64088475902611d6062847597fe0efa0cfc18d033f067c12043d187a211d2281c4cf048114065b48501940a138a273c4e716e113fe4998a8689ef08bc27bcb9d045913d66b984f58eba35d225cc4b9045913ce5b484f3940e138a278cb8b029913be21284ef809a0422275c5ef16ad13a65ac84e9898a053a273caa709c10dd656384e086df2d941b7c04506df08fc1b7c24506df0e441b7c36f06eb0dd45b944e5855601fa1b9c3730481138e5428b68898f2d64263c075098d13865a88b7089bf3a9426fc8b91d4d105e1ea841689bb22a45ab44db847e2dca246c48d16d1105e2248417881a119205ecb59017b12d405ec239017b02f40a7404396b2010e5ae8043896a010a165cb5905972d74165c41705971314021c14f00870b2c021c2d100871544021c04304710f561ea84be89b32d6426cc46109b3053426cc0d309690f561ea84d996d213662468b6489ab2a9c5aa44cd80f6133603e84bc898f033c23044c5881a131620b84b489872d4c5b844c18f2e13060f38b5c897f2a045b444bd923e2d9a255cb4d16e11276255849c89772d9c25dc3b909772e3c1dd44b9971a08a2222c86f088b21dc222cb5d088b092c5ad443d887a11162228238896f20ec5ad44218e7a108205bc0b7096f0f94241c483096f039c08544b5823a12d6091823889672d6c259c869107512c60cb84b183120902241c47309070424241cba7090512be12584af84ba2052256c8f3095b23f45ba44ab863612ae4388b5c89472d7c251c71111390c96388846086270c4c192c32509472d7c24ec87916b5052603e8148816f036c05bc0b702250ed65528ae2825f04bc1dac135047100865b38021876a008601083ba8937063c24dc19516e5))) (q (q (ReplayFast.packedGroup 6 0xc3e142830e89cb0a142724419850a106220ac2850829104e1428412866f0a1419b432b850a0caa152c285054918064468ac48bff26ec4d745fd9376261a2fdc9bb0c4517e6535879a8b4b2afc4c242a9957e1d4200dc01b0551165e00d8d0686430c842cb40cb8196340a2cbc0cb1a110a9606582a48a4b14947f142379f5a08da203c4071f490f6e1ed85968b27164c2cb45a387b63db216ccefb05b1164677d85908b433be42c8459f9d9e3b8a2cececd1dc5166e7678ee48017002c75b458780163ad22bec5871d690d062be83408b0b15f42c2457b8af616122ccce051c3514b67028e1c81e336ec078440f9b7614b2007c00f1b410cbe0078d9e86470c8c19742a98552103a065c0cb19d50d1e7f38fea860f30941834281984a0a021a1c3470685165e1a38f6e8b2b0d1c7b4434386863daa065c0cb19a5006e065801a8a4b3f4429242379f6a08da203cf77080d0f6e79583da8b273ca41ed42d99e1e0b622c8cf0d05b10d76785835c8b1f3c241ae435b9e0e0d6a2c6cf0506b50d4e78183528b173c041a945898b123afa135c26b1d5916261358ea880173a5400545879d26002a13bce8f04ed09d6745827484df3a24137426d8b0e09b2145ce8504d909ae145826a8b0f0a2c74343419cbe0d022c2ce5d06810cfe72d833e8b07396419f433d9cae0cf22c0ce5506790cc672983308aff394419843058afe0c12194ce4d06090a2e14583288aff0a2c727457d9c6e161a2bdce350b0d15e671985888aeb38c42c445739c5e162a2b8ce2d0b1515be715859e8adb38a42cf455d8aba168218fce250b410a2e145831e8abb389c145c28b1c1114c6706828b851637e2297c28b1bf903c66e880f08a5b374c078431d9b9e0c72294cdcd06390c666e583188a4f372418c43119b8e0c42282cdc506210c3e282830e86173704187428b85160c2a282cdc305170a2c6d344e59b560a2e1458d8c88333644145c28b1aed10566bd828b85163592209c28b1ad10cee6a5833a8673352419c433788260cda153cd45066d0a2e14582a688270a2c6a3432f9a4e0cba207cd25065d0cb6691832c88133484196432b88120caa149cd1d06550a2e149828a8813347c149c2931a010a961498d0480370a9400d43218642006a149cce905270a4c6684285850a13921b0cfef06c10c1e6098306850330541834237846e0a061408504880f149c203c529080f103c203cf7d0a590f6e1ed8572868f0d1c2ba4343868616421edc413080d0d1e1a3840886870d0c1ed441388263d3a1a3c3471e990d0e1a18f4a882714bc20a4347868e10621a1c343082514be7988578868f3cbc2bd43439e5a14ba135ce8304d50d062c0856e867f160c2be433d8b0a15fa198c5990b290c162cd83048653164c194ce4b0b2d0c7e711859c81e303c42b8431d868e163218cc3430b1d0c461a085a2861f0cfc2d2430b8a620c2e6df833c854f350c198428b9a360ca2065c28b01950a4e149831e85170a2c153429386160c72145c28b05250c2e18c830b99160c2e188830b98a20c3a183c30b060f0c1c61442cb881a0b2a24cc7490ad9053e0a78b5887af0f5c5b443fb8b9a0fea23fc6710ab90fce1f98b688357001c0d5447189322d7a174c49d08e1058e1748b6881e7058c079430d88fe0c320dbc1b716d117de44f8b5e8873001421c42d185a22d720b6c26302d90b1e1638b5c852f0a5c5ad45f590ca2d722f9c89d16bd17c65438b688bdf21745ae45ed90be2d721c8c39116c9179e5a58b708bc720d45ad45e190c62d722e7c83316b5172e41e8b5a8b8f20ec5ad45c58df62d622e1c00914410b5e001866081bb037416b425f84d227aa0afc25f02bd0b261648b5c8b7b24845b345bb800e275a181c5f116ad09561c48302814309540504345868a2d7a2dcc6f916b116de2fc8b568b6b17d45ab414d829a2d622d9c14f16b105460a88b5887730ee45b343f784ca0fda1ddc3bb16cd005600a8b568b6323ac5b2422391ca2d920a5c22302950dae0f6836a8b5f09442d7c7eb16b516b654985ad93f22b82240c91b16cd0e0e240838387062d722d5c0db0b57039c11c45a984ca25622d3c08b097514d652d853594ba2dd20a5c20f0295098637c8261891609860c0826183aa14d211ec26104790a161428c528a6314c46f445a58a6237aa2d1c5311bd9168671c8e3c8b3f38e471f459d9c7238ea2cdce611cc916667308e668b2f39847314305860a39d22cac3051ced164e1828e728a5f14bc79b45919eb63d722c7c5311bdd16362988df08b1738e472045899c72390a2c3ce391c8916167308e688b07398473545819cc239b22bfc3051cf115f61828e7a8af714bc79c45798a5e3cea2bacf5b1ebd15ce7ad8f608a5b14b47c245298a523e52293c5271f3915c62988df28adf0c1473e45258a4a3f6a011c0231add14162828fc2846f08dc7e5400f801e36222b6c8af0adb28cc4eb456b8bae15ae2e98b748acb01342b2c04f11c9158e03e856389a60892166c4b5059915860898561850607422afcb590abf048c0a7455d818a157633d855d8212157601f8b568ab71cf42adc73b0ab72d5c2adc0750309156639e8b568aaf2dc42abc19b0aaf06845a745558e96155639c82488aa72d742a9c4490aa726cc2a9c45f0aa708ec2a9c7e10aa7143c2a9c3f10aa70b540a7454b940e) (ReplayFast.packedGroup 6 0x16263a185898aaa162631885898c6e1626260858996ce162648585c281f72fd407dcb7101f72da407dc0d101f7188c07dc20901f705ec07dc71101f72d6407dc38301f703ec2c4cb650b13118c2c4c7fb0b130e1c2c4c7a90b13223c2c4c2470b13158c2c4cb670b1322a42c4cb570b132e2c2c4c14d0b1308bc2c4c2c10b132d742c4c36b0bc10e1e2e683878c520bfa169c17b05a7098c169c73905a70904169cb5705a71284169c045039903ee5fa80fb96d203ee06880fb8c4603ee0bd80fb8e2203ee1c180fb81f60b4e3d482d3848e0b4e2c482d381620b4e5ad82d38962181207dc5cd01f715a407dcb7101f7082407dc38301f703ec169c2ff05a718bc169c86f05a718ac169c74305a71cd4169c7a705a70e1c169cb5705a7124c169c45505a7170c169c90b05a518ae5b8862b8b9a18ae1f1862b96b618ae258862b8c9a18ae5ae862b81f618ae2b4862b841218ae0bd862b96b218ae1c1862b8c6e18ae5b3862b8c56193e308864f844a193e0f3864f80ea193e5ab864f8e72193e2aa864f88aa193e2e1864f921612fa315cb710c571734315c3e30c572d6c315cb5d0c570bf4315c4b10c5715a4315c17b0c572d64315c3830c570914315c23f0c57189c315c2270c570b2c315c3690c5701a4315ca4d0c57138c315c4f30c570f54315cac70c5718ac327c4650c9f130c327c03908a71134229c45316e519362e6864d87c619365ad864d96ba193617e864d95be19361c4864d8c96193624a84128c9709c417746499dd2192647d8ee68c673b2c319cec70c671684319462382f6188e388862396d2188a323c9ed0c8f2a8c57040d181a2191e0bd86478e22191e5b486228c8301d4320c07d0c81188e26b86238f62188e5ac86238706188e2df86238b9a188e5b886238c46191e4478647848e191e538864789c2191e11286478ac6191e551864780ea19065b3864196ae190651285548c47135c311c7b10c472d64311c3e30c470bfc311cb5b0c4718bc311c86f0c472d74311c2fd0c4718dc311cb670c472894311c3690c47189c311c2250c470e04311c0750c4709a4311436996ba0da6113836980ea0da60a0836996ae0da616883698aaa0da612c83688c6f2d6431bc07d0c6f158c31bc627044d034635b80d08c673b7c319cedb0c673bd4319cef10c67163c2d1c58d0b473c942d1cf230b47168c319c5950c673dd4203463196ba18c617e863196d218c606286318e7218c63a586318e8618c622a8631844e18c62718631828218c6569863185a218c6125863184ba2042311c55516ad17be43485ef90ee0c9a068c0d10b9103ee5b480fb93da03ee27180fb841a2b7206bcb6701af0e0c06bc4ad01af16f406bc92f01af2dd406bc0fb01af03fc06bc5ef01af170c06bc54901af11545b840d18c46034606880d782f6035e38880d796b2035e2df80d78ad2035e2e680d796e2035e30880d785fe035e43b80d790de035e31480d781ae18c65ad863196ba18c65b28631896218c60ee8631848218c6250863182060732311c5c90c470344311c2430c470bfc311c6230c63152c318c4f30c632b74318cb3d0c632dc45fa462381a2188e121862385fe188e31186318c5e18c65ad8631896218c60bd86318206072a317c5450c5f153c316cb710c5b21bc5ae462b82f6072a314cb690c53280c314c48d0c532cf456e462783e6189e160814c8c4b2d94312c2cb0c4b1194312c38f0c4b0e44312c0650c4b0204021462387c6188e43483268c3b1ebc112461b90f6186e43583268c2308b4308c2310c231d0c1de460b8206071a0c0c481030316f40c0c1810c17074c11d46038a92180e5b8860388aa1382068c0d10b910636499822281a303440c6cb69031b05ec0c6c7a9031b091c0c6c0b1031b223c0c6c18d0c071a94301c97d0c072d94301c6030c17067c302c2470c0b100c302cb97039d180e5ad86038b96180e2f186038fae180e5538326831b03440c6cb69031b05ec0c6c7a9031b091c0c6c0b1031916265b8858988d6162653982da831b091c0c6c88f031b05ec0c6c103031b1a9c0c6c403031b071c0c6c54b031b02ac0c6cadb031b09040c6c7fb031b06342e540d196d203463e180d18e2203465ac80d182f603463d480d1848e03462b180d196ce034605880d1911e034606280d18e2a034638780d18706034625880d18b9203462df80d18ad203465b880d1845a034611280d180f6034603a80d196ae034639c80d18e96034622a80d189c2034655180d1954a03462aa80d1898203462e180d191ee034625680d18c0e03461c680d18ba2034611d80d192f6034654a80d195b603462a581ce817702ec068c0d1047115be76a8eee8abb3b5477545539d563af2135c26b1d850c167558ec285170c14145432986520a2a298ce0b0add0c7e705831e861f0c3c6fd430b861637ea297cd8f1b5113966c78dae8933359c6bc42a79ace35fa142c285054d0a4e14982a684db1624135c26b04db09b4182c305083310642ae44758882154a20cc531083314bc187c30f082b139420ac3370831104e23a8b58866f105419bc413066f0a1419b432b93f612620a7c711029d0a16152832a81970a140654321850a0c8200dc2850035165e14285968b130a142c4426b850a09aa136c28504d90c1614283048abb0a142ae4531850a14c2297c2850a5d)) (q (ReplayFast.packedGroup 6 0x12fc280c4f10a030574280c5d70a03176c280c5d30a0315ac280c8150a03205c280c5350a0324bc280c0d30a0302f4280ca950a030e9c280c2670a0308ec280cac70a0326c426144f196d213c638a84f18e1e13c622a84f189e2140606b8501874e1406512850193da0922278cb6909e31154278cc0f09e30d9c278c24909e3170c278c90b09e312b4278c60709d512fe18184bf8b6e12fe45c84bf809e12fe25f84e9848213a625884e989420732260c04f098318541c944bf894e0ff21d6ca93075b27e41d64355890a0d562db8355809e0e3a08acb69022b2d6408ac613022b1f2c08aca05022b1dfc08ac227022b01d408a4227829a089e1608227844e0d565dc8228822b2da408aca05022b01ec08ac07d022b13ac08ac5b7022b2d9c08ac8b7022b055c08ac455022b1404068cc0f074d010e02180d18e2203465ac80d18ad203461fd80d18ab6034629980d18c4e2d72021c0430b9101fe160822680872da4021c0d10087001c021c71100872d64021c5bf00872dc4021c04300ff1d0c03fc73500ff1f1c03fc49300ff2d5c03fc44700ff0b4c03fc3d100ff0da403fcb5d00ff2d9403fc4c500ff011403fc4a700ff0d541c740438b7e010e5b880438ad2010e021807f96d201fe068807f800e01fe0bd807f8e2201fe5ac807f870601fe112807f8ac601fe116807f80ea01fe5b3807f96ae01fe0c6807f8e7201fe253807f88aa01fe235807f96b601fe25f807f96ba01fe437807f895601fe270807f834a01fe551807f8c8201fe124807f898201fe2e1807f8bda01fe47b807f8c1601fe026807f884a01fe03f8114897f1c4425fcb59097f05ec25fc043097f158c25fcb67097f15a425fc225097f01d425fcb57097f034425fcb69097f063425fc4a7097f08b425fc2c1097f053c25fc17b0c15010e5b480438fa2010e02184bf96ba111e2df84478b9a111e2448b70888724cc5b340438a92010e5b8804396d2010e3e8804381a2010e003804382f6010e38880438ace010e2b480438b9a010e244804387c6010e5ad804385fa010e02184438e86110e39a844396ae110e169844396ca110e253844386aa0ff2169c97d05a50da6388836996b20da6278814e80871524021cb710087001c021c17b00872d64021c63700870914021c23f0087189c021cb670087089c021c075008701a4021cb5700871ce4021c18d00871154021c4a700870b2c021c36900870ff4021c3d500871234021c35100871194021c0430887111c221c443097f020425fcb73097f00e41c8448990de0bfa06bc455097d03462e480d181a2035a0c6cb65031b25f40c6cb65031b22a40c6ca03031b18540c6446987f22d721ebc3d715c11136551844d93e62b72209c8cd081b230c5ba40d78e22035e5ac80d78b66035e04880d782f6035e1c180d78b7e035e2b480d796d2035e5b880d781ae1036447840d8f8e10363e8840d845a1036244840d858210365ab840d96ba1036287840d8e7210363a5840d86d6103622a840d8bc210362f6840d89561036270840d88d610363fd840d8dae103608f840d834a10365ad840d84761036132840d92f61036231840d96ca10361f2840d8b561036026811481af16fc06bcb7101af173406bc71101af1c5406bc70f01af0bfc06bc3e301af186c06bc62f01af21bc06bcb5b01af12c406bcb5d01af122406bcb5901af16cc06bc11d01af0b0406bc2bd01af173406bc5bf01af2dc406bc3e301af2d6c06bc2ff01af0c6c06bcb6901af15a406bc56701af024406bc46101af05ec06bcb5701af1ce406bc74b01af1d0c06bc45501af18dc06bc22d01af2d9c06bc36901af12fc06bc48d01af0d9c06bc4e301af0f4406bcb6501af092406bc4e901af119406bc0d7081b144c11c40d796ae035e11f80d796ce035e5ac80d788c2035e03880d796e2035e3a580d78e72035e22a80d78cea035e0bd80d78b66035e15e80d784fe035e09280d78232035e00e80d780f6035e1c180d784ca035e1fb80d79172035e06b840d88261036206844d8d661136566844d92e611361c6844d898611360968417936608ea06bcb7101af2d5c06bc74b01af1ce406bc45501af19d406bc38301af1fec06bcac701af130c06bc9b301af26d406bc44d01af08ec06bcb7301af093406bc0d7082f0e3420bc6a305ad103656f840d882610361c4849486d32da41b4cc0f06d319041b4c9ed074d0b4e50182d395ba0b4e2df82d396e20b4e1c382d39546124207dc04501f7103407dcb6901f72fd407dcb7101f7115407dc49301f70f4407dc46501f715a407dc08101f711a407dca3b01f724cc07dc4f3072103462e480d181a203ee0bd80fb8e2203ee5ac80fb870603ee31180fb96d203ee5fa80fb81f60b4e4be82d396ca0b4e16983698f520da64478369848e0da62b1836996ce0da62b4836996e20da610483698c220da6112836980ea0da65ab83698e720da622a836989c20da6566836995460da62f883698aaa0da648583698982170a169cb7105a70824169c17b05a72d64169c56905a71734169c3e305a70bfc169cb5b05a718bc169c86f05a712c4169cb5d05a70bf4169c41705a71154169ca4d05a71cd4169c2d306d3189c1b4441796ba105e2a8841796e2105e1b3841796b2105e1c1841789c6105e25f8417959a105e2618417882e162605d858996ae) (ReplayFast.packedGroup 6 0x3ee03a80fb864a03ee05d80fb86d203ee15e80fb8b9a03ee3e380fb8a9203ee5b880fb87c603ee5ad80fb85fe03ee18d80fb8a9e03ee07d80ff96ca03fe4be80ff940603fe07f814195ba050651d81418712050659e814196ce05060db814187a20506247814186be050625881418a26050614b814180ee119207dc71101f72d6407dc54901f72dc407dcb6901f71f1c07dc5cd01f70bfc07dc07501f70da407dc2c101f705dc07dc23101f708fc07dc24501f70c9407dc0c501f7033c07dc81501f7154407dc0bb01f7046407dc12101f70af407dc3e301f72d6c07dc31b01f7153c07dc71501f71c3c07dc4c501f7053c07dc0fb028328ec0a0c263028305640a0c50f02831ed40a0c63b028303fc0a0c36f02830f2c0a0c3d502832dcc0a0c24d0a6903fe4be83868027010c009cb6900271734009c07100271f1c009c54900272dc4009c3e300272d6c009c675002712bc009c71100272d64009c2ff00270c6c009c61b00271224009c5670027153c009c71500271c3c009c383002703fc009c2c10027004c0a0c07b028301d40a0c07d028305040fdcb6703f714cc0fdca3b03f706340fdc3ad03f7202c0fdc81503f70d9c0fdc7b503f713140fdca9503f705640fdc39703f7035c0fdc45503f70f440fdc92f03f7138c0fdc4f303f711940fdc35503f72dd40fdcac703f717440fdc4c3006726d420b40138e22004e2e6801396d2004e3e380138912004e1f1801396b6004e17f80138636004e33a8013895e004e07f80138e2a004e3878013864a004e0098033806607ee5b281fb85a607ee00381fb95260caa019c71100672d64019c32500672da4019c5cd00671f1c019c3e300672d6c019c675006712bc019c2ff00670c6c019c4890067053c019ca3b00670eb4019c0d700670b4c019c45500670f44019c4f30067013431240138cea004e2e6801387c6004e5ad801385fe004e18d801396d2004e019801396ca004e0c6801392fa004e30a80139406004e1c3801395ba004e3d98013967a004e0db801387a2004e4988013891e004e2b58013802616da019c26300672d64019c11900670484019cb5b006712bc019c4c50067143c019c14f006728ec019c643006700cc0fdc7b503f7131c0fdc1591029053e262814f96b6053e5b3814f879a053e232814f891e053e032814f8696053e25a814f8962144a019cb5b006712bc019ca3b0067190c019c7b500670564019c15b00672054019c43300670d54019c14f006708c4019c3cb006700cc24d414f89b2053e325811581120a8207fc14d01ff080416840718e2201c65ac807180e203fe5ab80ff80ea089a038c71100e32d64038c3c100e31524038cb7100e32da4038c56700e3153c038c04300e31c54038c70f00e30e0c038c22700e301ec038c07500e301c407fc06901ff01f407fcb6701ff063407fc3ad01ff045407fc88f01ff1f4407fc7c301ff03fc0a7c2c1029f05040a7c4c5029f08b40a7c16f029f05d40a7c179029f202c0a7c815029f09040a7ca95029f0dcc0a7c269029f11540a7c249029f11ac0a7c4ab029f13840a7ca25029f2d6c0a7c1a5029f2b1c0a7c2cb029f17c40a7c12d029f0f440a7c23b029f26cc23240ff8f8603fe3e880ff911e03fe38880ff96b203fe03e80ff96ce03fe1d680ff831a03fe03480ff80e203fe03a80ff80f603fe1e080ff96e203fe38a80ff8e1e03fe0a780ff860203fe22a80ff88d603fe25580ff89c203fe5ad80ff834a03fe55180ff849203fe51280ff859603fe07f81fb845a07ee0f381fb8b8607ee47b81fb895a07ee30381fb8ba207ee27581fb916a08ea07fcb5b01ff12bc07fc39901ff05d407fc1fb01ff2a5407fc81501ff04b407fc23b01ff23dc07fc5c301ff214c07f42cb944a0b2e24282cb86060b2e2db82cb91720b2e02782cb8c0e0b2e25682cb8b860b2e0f382cb82220b2e11682cb82de0b2e0ba82cb82f20b2e28782cb902a0b2e12082cb86aa0b2e1ca82cb90a60b2e165837186e20de61bc84bf862a12fe18b8b7286031f0c180c88f06032dc4180c71506031c3c180c301097f057425fc5d7097f176c25fc5d3097f15ac25fc817097f14d425fca95097f12ac25fc4e1097f069425fc9b104750c06388830196b20c0603a830180f60c0635a85b6822b010c08acb69022b1c4408acb59022b152408acb71022b0f0408ac1150603089c180c07d06032d9c180c3ad06030634180c075060301ec180c5cd0603159c180c54f06030e0c180c4bf06030f8c180c2ff06031224180c2c106030af4180c14106031314180c61b060314cc180c81506030dcc180c4f1060303fc180c6b50b6d03fe09680ff81fe0c0618084c18f3213062fc87f686e7098c1b9c50f06e705741b9c30306e716dc1b9c4c106e722e41b9c17906e70fdc1b9453382ea09fa260c50f09830c0c260c5b7098322e4260c3f709830ff41b9c4c106e70dcc25a450f894e143e250824086ab0c0c1aac8b906a914067d4850194be3e9a25fc14f097f010c25fcb69097f1c4425fcb59097f01f425fcb67097f0eb425fc18d097f01d425fc07b097f0f0425fc5cd097f159c25fc549097f2dc425fc551097f153c25fc715097f1c3c25fc383097f0f8c25fc2ff097f122425fcb5b097f186c25fc31b097f12bc25fc2d1097f07ec25fc1f3097f079c25fc1dd097f)))) (q (q (q (ReplayFast.packedGroup 6 0x19fe7d0867f8cd23e7a011c0230c633584318c17b1ac5003e6c2800e8647165c191434f869e18c63188b648323064411d467d842e12aa33cc1cf0cf32e5c0e8464d891219363268b5c81db3334076c0ed199d19de45485b486b33a941acc3591d4d0b361668b5c803b118400ec01d0b6514ee29d8ada8ce70a04339c5d9060d0d2e253834a876f0edc339cbd9077104362da810d821a13aa337c3b70cdf015c247466989ae2dba067c0cf16e1199e67f86678da233f2332cae10ccb303456f466382ea158a155c3130555198636f866186d617d232fc619044512963f08810893f129424f41db82520e320d3c1db034f2cbc0d3cb37034d19760c3865d83460b520eecb5d03bb09640ee465b87962dca32cc1e5059d195e75d865797b63ae232acea50cab0d8c7534653863e0ca206ec59701bb33fc06eccfd01bb1b3c06e465199fe19463668cfc8c9f37fc707464d9b4a19361b58da28c973334325c0e9199d037667380dd8642037606e8ccc8c873ba4321cbdf1dcd037667380dd864203762cb80dd999e037667e80dd826a037231dcb710c77092431dc4550c772ad4270463783c618de03582288bbb0a042eec5dd060d18c6752863191663a9a2ddcb690b7709242ddc4550b7727bc2f843a5915e16ea1cecee9073b3b9c1cec3a5073b0e745b9449f893e0902216c04d085918ae5ae862b94aa18ae22a862b87aa18ae3ef85e086ef3aec1bbc3771d7117462ea85d18ba22dd2314c57f0c533c8c314c26f0c531634314ceaf0c533bcc313cec11dad037634b80dc8bbf0a042efc5df060d18962308625976a054a216c42d02110e8e77483a387463b9a311c5ab021d187643f861d954e171a309cccd0c271a5c66745a3860a168e76e85a39dee168e2c785a38aa6168e76c85a39de6168a308c9ed0be10cae003832a8c1f27b4307caad15c116a645685a88c170134305c3eb02111826035860980e62dca178c41d05e31094178c2f115b9181e097846e8b9f2a8c57142f194162d92155c2ab16e103ae5ad80eb809a03ae21280eb83a203ae08580eb8a2603ae2e780eb8d2e03ae07582f18d3a0bc617882388a271dac2894601806a18060858601802e07421e4cb730793114c1e4c3c908c90c0e5ab830391520c0e181843687433ba41d0c3a11dcd095644582558c0209522fcc07b0bf301f42e2420f8cd2083e33e823a82972d740a5c20f0297052c2fcc2490bf31fc42fa45d781060a720accb7102b30fc40acc5ed02b3056406745d3890a2d922c4cd750b13067c6b9455b9ec6156e7b2855b8882156e22482388ab301342acc50f038d144e3b082488a2304a411d43b592de0ed2128c2510a23092c1f844f98c1e13e6304853489e319ec5ab44db817e136e2ac880a89b3043c26ccb930225130636784c18d8a08ea1dfc66d077d07760ee82ce88f31af423c44bf879a1192256c2370a490d3e752834f869e3a9a244cda50913079c6d144798d822dd2228c2f308a312545ae443586361252219cb59086712d42d943c1878210ce3388b58886321bc218c44508632d74218c31b05dd105e0bc841782de105e25884178a1e07221a5c34b07f90f563cb83d58f2209221baca0506e90ef623c83bd85d20ef61898b70872f2d641cbc2d508ad0e5633883958cea0e561de8b58870f31341c3c04f189d0dee6fa837b84ba37da1bccfa906f310c47d343758a960dd65018375838e0dd60268b64864f21b4193c87d064d0dce6ba8373833235ca1b8cb5d06e307741b8c25905a10d465ab835180f60d4603e835189d60d4645c8b6681df13e4077c35107f903b607780ed81da08e21b4c3d10a7d0d365b3834d80f20d32092ccff024b049467e43679d760d9e1bd8eb8815f0a74057c0af05410d361a68b6686bf2dc41afcaa706bf11ac1afca7315c10d5e1c683578ba20d5e2ea853486ab04fc1aac13b0b8d034606884e2860705141c64039940a00e62a5803982ea00e624d803987ce00e60e780398072136a180c15f09350b4e258829885972d5c165c2b305972ff42db42bd954e144214bc07b0c39093645482228027004c2b4422788aa17c210ec56b08a9080653983748027004c2e441fb944a09220d2cf63034b00cc7b2414f9f52053e2288fa6808701ec021c07d008701d4021407180e22d5a07dc1750449010e275804391522d9a009c01300872d74021c04301f71c4407dcb5901f70e0c07dc56701f716fc07dc44701f70fec07dcb6901f72dc407dc88f01f71f1c07dc7d101f70f0407dc0fb029f2a4c0a7ca95029f05040a7c815029f1f7c0a7c7e1029f11540a7c4ab029f13840a7c1a5029f2a8c0a7c23b029f09240a7c9b3029f077c0a7c5ed029f04440a7c465029f08740a7c42516c90506549814196e205065ae8141900205060ba81418bc2050611681418f2e05063c880cf8492033e22a80ce81f72d6407dc7c701f70f0407dc7d101f703fc07dc0fb0283202c0a0c81702832d940a0c17502831f5c0a0c225028302c40a0cb5b028301ec0a0c605028312c40a0c4a702830ff40a0c1c702830d5c0a0c04f09d503fe4be846281f72d6407dc3c101f7131c40540cf95461382038c6150869004e388801396b2004e021801380e2004e00980cf96ae033e03a80cf864a033e06280cf819e03ee40580fb952603ee38880fb96b203ee2a880fb96d2) (ReplayFast.packedGroup 6 0xe65ad8039954e12da013c807004f2004013c6e3004f112c013c6e3004f2dbc013c6d3004f2d7c013c447004f2d74013c2e1004f0bfc013c68b004f1b7c013cb71004f1114013c3e3004f2d6c013c279004f2d94013c039004f0304013c425004f0334013c0b9004f0134013cb59004f168c013c6a3004f037c013c0e1004f1544013c2cf004f11bc013c027017b023c05ec465017b075c05ec3d30cb500e6371803996de00e6369803996be00e6223803996ba00e6170803985fe00e634580398dbe00e65b88039888a00e61f1803996b600e65b48039802600e6388803987be00e6237803996b200e62628039824200e608c803981a600e605e803988ca00e61b4803987a600e61e5803884f32dbc13ccb6904f3280c13cc6e304f309e41e8c6d307a32d7c1e8c44707a32d741e8c2ff07a304dc1e8c6df07a32dc41e8c3e307a303041e8c0cd07a302e41e8cb5907a31c441e8c71307a30f441fec66907fb110c29f43d196d20f4650183d196ae0f465b783d185c20f4643d83d18d160f4622283d196b60f4654983d190120f4640383d1952e0f461ef83d18c5e0f462a883d18b560f461f283d18a720f4615083d182160f4635083d188ca0f460d983d189620f461e883fd87fa1bae1d386eb91661bae52d86eb88aa1bae2b582b28dc72dbc371c6d30dc72d7c371c4470dc72d74371c2e10dc71b7c371cb710dc70bfc371c4450dc72a5c299421f843e0f0a370c5b30dc302441ef46db807e1b6a36fc5bf16dd1b6e26e8564843b296c10e46d58dda1182369cb6f0b991b46501853e8d8f110c29f447589a62d9a03bc11300ef01dc2e542a3936a11d2016c02d0545008e0118d9c8d1f008c6cd401b80361a3a218c877086118163e5860481af035c5b4426184c22d621d8c03f0761198e3638b58889f113c5af42f985f2198a30ec61d16b5052617d814886a301d41a843698cd20da221ac81f0869120e54b8482852f05ec14b40d181a22da21d6c74b0759177e2ef8b568d57097416741fb946207ea348ced70d233b64348c6ab1da518a65af86298f9617da21bcb5f086f1f2c2fb43b1809e0ec602683b1886e2d9219cc9330761081e2cb82078812081e19c82078d22081e5ad82079c42081e32582078ae2081e06582078b02081e149820784ea081e1538207840e18a675886299b5a18a676286298a0a18a676d86299bfe18a677b86299c1e18a62c786298ada18a631483da8d9f068457041bb96b606ee43481ba833b16c40cec19d044506ee3eb81ba8d9b2d7c366c7cb06c91b260bb8b568a3f0d3c28fc51f16cd1b1e38886c78ce216e235fc04d0d7f065c35fc4a103950ea60ba83a885bf0b7c5ac46bd96be1af643485f28d73282c56d46b396be1ac643b85f28d5f01e41154077821201de03b81128d5b2d6c356c24b0d250b4e1698b5a8d573b44355c6570aa50b7e16f84328d53010c5ab411f823e049a353c35d0d4f0f6c353cf230d4f1634353c35b0d4f190c77644c796b2131e17a84c688d311945f5444997821ed2175c44905d50af615e8b5a85d71104175c03305d7000c11c42a389360a8e18a82a384960a8a05ecb59017b0bac05ec2ff017b0f8c05ec68b017b21bc05ec445017b02f45ae42eb85d611a616f8468817b175c05ec0bd0d4f12d4353c08d08dd175e04285d687632d9c1d8c8a90761172e0248238840f3654103c373093104ee103813b827609220ddc5c7037706ec2e546a38b561a8e1f5810a8d43013c08540ed8b2e03b619080ed826a03b2097ccff025f33f4097c651025f04bc5ae413599fe04d609a8cfc8d3f0ce434846938b560a721b1c36316ad16566d285958f0e368a1edcf2507b70f6c2cac5950d251a6e75d869b919e3ae234cc7df102919563a186558cf6202a1a7c655069f0d3c5ab46939eea101a340cd750d03144c6b94543807e150a1bdcdf506f737dc1bdc37b0d031f8c5ae467f9d7619fe4658eb88887134c221c44316d118ce03a863396ae18ce39e80428c630f445b445038992140a08bc5b9022f045c24545a387da042a29cc2390a7310f429cc0830a732dc429cc8770a73111414e44838a96120e29c8ada870f010424140dd870e037220cc67f08331a042d144158cfe1056340863286871a041a1426d8c6209b61c3826c881f18c4207c38708310cde1c383378c621052078c63101e30e1c19b400f801e03c219dc00f081d032e1c380ca86430e1c19042a5870e0a92153c631054d0a161c382848037006c19d4597870e165a2c9c6810b2509ae318826b870e09aa1edc68107b512663188498880f19fc20345958d021652145c387051718c4145430f870e0c3e318830e8d2318c46b5468f8c6235b2011c0231b0d1a36042868d811a117a08bc1170d1b075411d452b871214ae2958adc8d170c4c345cb710d1721dc345c86f0d172d6c345c2fd16b91a265b785cc8cbf2d9432fc8a90cbd01561128055845a015600f805580aa2dca343c3f30d0f08141eb44d789ae138a342c9730d0b2abc56f45af96e216be55385e68abb19ec2aec73d102d0cbe774832f91fe3b9a191c16f064705e412042bb8c86157212bc257057716bc5ae400f8046003e197800f9b16003e00782bb9ae60aee5de8d7480370e1c00dc01b0577346415dcd1705770aec19146439dfa190e3218efe8d033d1c340c42b1e91)) (q (ReplayFast.packedGroup 6 0xe561ca84c7845a131e0f684c78baa131e57084c78c5a131e2df84c796e2131e55184c78492131e2e684c78946131e5ac84c78292131e263868596ce19d61d68b568c5b2d74316c7df0c5b1174316c5f50c5b2d5c316c2d5098d17562a585d593da17564fc85d5838e175612485d5808a175622e8b568b6f0ccc2dbc2fd0b6f1f2c2dbc7c70b6f19e42dbc6170b6f065c2e9454789da151e5b48547952e151e07f854796ca151e18d854796b6151e2b38547979a151e139854784f6151e27d85478542151e14e85478712151e23e854795c2151e2d685478a96151e4f685478962151e00485478492151e2ea8547838e151e2a385b7808a16de5ab85b78cea16de2aa85b788ba16de40b85b7859e16de0ae85b78b6e18b6165862d80f602ca2eac31b0bab2d6c2eac4fb0bab13b42eacb690bab152c2eaca970bab03fc2eacb650bab091c2eac5cd0bab0d942eac4ad05fd137635b84dc86372da418dc31b0bab2d942eac4ed0bab2a5c2eaca030bab2b842eacaa70bab2dc42df431b89da0c6e13d831b84fa0c6e27d831b952e0c6e2ea831b96d20c6e316831b89de0c6e342831b8d2e0c6e352831b86361aa65b885be8d4b27e4352c97b0d4b1a94354cacd0d531734354c5bf0d532dc4354c8770d530f8c354c2470d5329cc354c6790d530ecc354c44b0d5308ec354c7db107d1a5e5708697954e1a5e5b885be8c5b2da4316ca050c5b2b84316caa70c5b2dc42df4507883a141a2eac5cd0bab17cc2eac8770bab2dc42df45cb89061752042c08f010b02142e5461f85de187e0e7861f8712187e2a58ae08c2f12c433c45d5809a071a283c04d02110c4e5ae8313979a0c4e189850790ee141e167850796b6141e0f2850783e6141a2e9c4c907010c6e5538ade86270c6c189c3130ba72d6c2e9c88516e1168e01f81088897112c0cf43338666168e12385a38d160bfa2b5c67b0ad700fc5ab400b9c42002e00d800b9b02002e011800b9b2e002e6db800b8a52002e701800b9c2e002e2ba800b8b06002e007800b8b32002e2bd800b84ee002e005856b9d6615ae2cb856b881215ae34f856b9afa15ae6c9856b9b6615ae293856b9c0215ae709856b8ae215ae2c0856b84ea15ae758856b9d9615ae2cd856b819615ae149856b893215ae272856b8a0a15ae6ff856b9c1e15ae2b6856b8afe15ae137856b9d5e15ae763856b9dc215ae2c882068ac32abc56e45478c2e151e30f854796ae151e0228b648a73106c1fb408381060a6a26ec41d021d12de5b484b794aa12de22a84b783f612de4fc853e895b12dc256cb6f095b18bc256c2f7095b223c256c68b095912de0ba84b7896212de02681ca84a7280c12944ad96de12b62df84ad888e12b65b884ad96ba12b62228658876f091c1dbc175076f18141dbc4b1076f065c1dbc4c9076f0e041dbcb5d076f21bc1dbcb710b7d03965b880e5868e039628084ac81672d9c059c0b301cb03941db42538cd21b1a0b8c17104a7094c13f444b8012144a1fec4b107fb067c2e343d1848e0f46121836485f30df41174091859e024604882d085c33b4c170c6571da109e65048b64843b01f4230415f8baa2dd2013c04d004f009c5b241418a92139a075c38301d71544075c0bd07e1034e01c80d3819a034e05c80d38b56034e1f2810a817b151c05ec5510c5900e60848039822600e606d83e4804f013c013c03f004f1374275401f803e009e5b7802796d2009e369802796be009e01380398f9600e63e3803982ea00e617b8039848e00e644780398b9200e636f803996e200e654a8039952600e64048039900e00e64008039952e00e613f8039807202f627780bd96ca02f650180bd81a602f65ad80bd857a02f655380bd95ba02f64b780bd883a02f608780bd821202f634b80bd817a03ae11d80eb87be03ae11680eb876603ae1c180eb857218aa069cb6f01a70bdc069c17501a72a5c069c27f01a72da4069c80901a7201c069c3d901a71584069c0bd01a70f7c069c383028102f601f80bd809e02f626980bd96ce02f61d880bd96b202f63548460803f2dbc00fcb69003f1b4c00fcb5f003f009c00fc7cb003f1f1c00fc175003f0bdc00fc247003f223c00fc7c3003f1f3c00fc6df003f202400fc807003f200400fc039003f030400fc0c7003f033400fc0b9003f2d6400fc70d003f034c00fc01f017b0f7c05ec4d3017b133c05ec4c9017b2d9c05ec4b10179007e5ab801f82ea007e5b7801f85ee007e5b4801f96e2007e54a801f9526007e404801f900e007e1c1801f8ad2007e0a0801f844a007e116801f855e007e2a8801f8582007e0eb801f80f6007e00f80eb8b5603ae1f280eb821603ae35080eb8c0203ae02380eb876203ae2db80eb96ce03ae075815f843a12aa075c2eb01d7057c1e440d396ae034e5b880d396de034e54a80d39526034e5ad80d3954e034e2e380d381a603ae1ef80eb844a03ae1c180eb80f603ae27380eb949a03ae52d80eb88aa03ae07582798ad6174a069c4d301a7133c069c4c901a72d9c069c19f017b0ec40e8403996de00e65b480398da600e65af8039804e00e63e3803982ea00e617b8039848e00e644780398dbe00e65b88039900200e62518039802600e65ac8039898e00e61ef803985f200e65ab8039899e00e6264803996ce00e60c680398c0a00e62588039833e) (ReplayFast.packedGroup 6 0x15c419dc3210677102419dc69f067735f419dcd93067736b419dc505067737fc19dce0f067715b419dc33d067709d419dceb106772d7419dce490677049419dc57f0677032c19dc26f06770a4c19dceaf0677126419dcec7067714bc19dcedb06770c2c19dcef706770c7c19dc2d906770ca419dc30506773b5c093cef30d4d012e152804b8196012e183804b99fe012e67e804b825e012e0258127824e2d62007c023001f0cec007c4ad001f2d74007c00f098f16546de44ad804612b6244833a8047006c011c023095b3604256c4ad098f0dcc5ad44ad803612b601184ad9b0212b6347835989ea362a1a7c51f069f2d941a7c34f06b30d645b3433b9b6a0cea243ca93101511f65b785be830b05ec0c2c6af030b01e40c2cbbf0309006e6a0801a86cf0c841b3c40906cf0cb41b3cd1706cf049406540898626022676980899d96022676f808996ca02261bd80899c0e02262d08089882a022675780899dea022613780898b1e02262bf808987b602262b680899e46022670780898b1a02266ff80899de2022628280899db602266d680899d8a02266d280899b4602261b3808888eb0c4c23ac37b08eb381c23acdad08eb0c6423ace0108eb384c23ac57108eb160423ac27508eb3ac423ac41508eb3abc23ac26f08eb15fc23ac52f08eb15b423ac3110c9d0d6626f835986b22d5a233c31308cf3b2c233cedf08cf1644233c37b08cf381c233c41508cf3bd4233ceaf08cf163c233c26f08cf0f6c233c57f08cf3c8c233c56d08cf1634233ce0f08cf3bc4233cdff08cf3b6c233c50508cf3b14233cdad08cf3aec233cda508cf368c233c21107a910e65ac8439817e121a20ec7db102108861198221844213821dfcb5d077f1f5c1dfc2d507e10ee633f83b98a3a0ee6482823a876f1b5c5ae4395891236b21c2cecb070b3b7c1c2cee1070b3b441c2c6571d890d8e7098570863722cc1b143139e3e0c4e3188f1c85d7152c175c4a915b50b7e03682df8b56042a158c01d04fd08d630483b8810b16ac042c08504690ab631f847483272d640c9c0c5077d045e2dc81178326045a13ec0ab04fb089413ec09b08cd09ee501827b809a2d92139cec104e71634139cedd1de108d62a8846e803b007411acb5f0b99044639881118e7e04465b4811188aa03fe50280d0811307841204077846a17d202bc0770b6501465ad805189620bba00ec4ed003b2a5c00ec01d00a32b6c028c05100af28145b44055940a2da2028ca9700a313b4028c01d00a32b6c028c05100ab2d9402aca0316d1014600e805180a2015618d805596b601562418055848e015627d805587a20156121805585fe12b2028c01d00a309ec028c05100ab172c5b2405189da014600e8051952e014656d805194062da200ec01d00a313b4028c41d00a32da4028c31b00a309cc028c27d00a32a5c028c05100ab1f2c02ac47d00ab042402ac05500af1a2c02bc2ff0b9901560da82ee80a30074028c4ed00a30c6c028cb5b00a3159c028cbcd00a309cc028c27d00a313ec028ca9700a3014402ac50700ab2d9402ac66500ab0e2402ac44700ab2d7402ac2fd00ab0bbc02ac2cf00ab0794258405196d201463e38051848e014600e805189da014620e8051863601465ad80518ace01465e6805184e6014613d805189fa014613e805189f6014654b80518a0e01460878051821201463008051870a01465b280518b560146023805196ae0146332805192ee01464b78051800a01462df80518712014611d805196e20146551805180a201564478055811201565ae805580aa015e30f8057859e015e0f284b080ab2d7402ac5ab00ab037c02ac31500ab015402bc08500af10ec02bc2c900af078c28c405588ca01562bb8055845a015602a8057855a015e02b8438811319b4044cb7101132d6c044cbcd011309cc044c27b011313f4044c4fb01132a5c044c7e10113205c044c55501130024044caf901132934044c4b1011312ac044c2ef01130bac044c465011315dc044c111011308b4044c2b10bc101462768051883a014613e8051803a01462df805196e201465b480518a0e01465b28051952e01463328051871201460848051848e01463e38051863601465ad80518ace01465e6805184e6014613d80518aee01462e68051844a014623880518be601461898051836610c200ec4ed003b107400ecb69003b0c6c00ecb5b003b2f3400ec273003b09ec00ec4fd003b09f400ec4fb003b2a5c00ec0ff003b1adc00ec4c7003b0e5400ecb65003b0b7c00ec01d00a30144044c7c701110b7e36685cc81130edc044c5cd0be50146388805186ca173200ecb5b003b0074028c5b300a30214028c05101131194044c3cb01130f4c044c49b01130bbc044c6790113022416fc24705bf0b7c2a3c44716b90e56276839596d20e5654b839581fe0e565b2839586360e565ad8395979a0e5613d839584fa0e5627d83958b6e0e561ca854796ba0fea263c4ed098f2da4263ca97098f03fc263cb65098f0c6c263cb5b098f2f34263c27b098f09f4263c4fb098f151c263c5b7098f2d74263c3fb072b03fc1cacb65072b16dc1cacb5d072b21c41cac395098f1f1c263c2ff0b990e5607f839596ca0e5619983958c2e0e5600483958cf20e560cb83958b6e0e565ae839590e20e564bd839592e60e5623383958992))) (q (q (ReplayFast.packedGroup 6 0x56e0fd815b8dea056e0ad85d59026175600e85d582ea17561ec85d587ba17561c185e08a0f0f04283c0c509dd08761e0821d843a141e06284ee8a0b01d41b344f18a9e196210ecb6f043b0874278c5cd16bd08765b2821d96de08765b4821d818a087617d821d843a13c62e684f18b7e13c62e484f196e213c650184f18be613c637484f1887213c60a484f188c213c60c984f196ae13c65b384f180f613c634184f1915213c649984f18b7a13c624084f183a613c61d784f1847613c65528adc86cf05dc1b3c03f06cf09d41b3c27d03a109d601f8506843b087413acdbd04eb2d9413acb6f04eb2da413ac0c504eb3dc413ac5cd04eb16fc13ac5c904eb39fc13acfb104eb2dc413ac86f04eb2d7413ac48904eb1c1413ac24704eb09d41b3c52306cf24cc1b3cb6706cf05241b3c6d709e109d65b2827596e209d643782759c9209d643b82759c4209d601182758a5209d630082759b1609d65ad827586e609d62c682759b2e09d66d882758a4e09d630f82759c3209d62ba82758b0609d613b82758b9609d61e082758c9609d6673827596ba09d61b382758b3209d66be82759b2609d66d682758a0a09d633f82759c2a09d62b882758b0209d613a85d58baa1c1e1c287078a5a1c1e2bd87078afa1c1e76887078b3e1c1e50187079f9a1c1e1b08707967a1c1e5a287078cca1c1e56e87079eca1c1e7ef870790121c1e215870781ca1c1e703870788fe1c1e68c833a8e0b1734382c0c50e0b1344382c3650e0b24cc382c6e90e0b05245b3434f80ea0d3a10ecb6f043b2da410ec7c7043b0874382c5cd05fd08765b4821d8f8e08765b2821d96de0876062821d8b9a08762df821d89a208765b8821d92660876437821d889e08765b3821d96ba0876374821d85ce08720e5c1c903972ee40e544d1940614fa265c4d10997132c258470383921c0e0e3870382f212c2207ced1081f2d94207cce7081f362c207c64b081f0dcc20744d989b21c0e06d860a8e03074c77446ff96be1bfe43b85f28dfb0a6437ecbcb05351bee01a86fb832a072237cc54f07bd096e24e825b90de096e14e825b84b62d7237bcaa70cc9012626c80498092182a37ac15d0deb16d437ac07b08c11bce14986f288cf119c19446f386521bce24c846788ce0c7a378c5990de31024378c32d0de33464377c65101951bb61498498816702cc12046ab8d562d72329c6530da5161e2c38b688dd70f745f946d785f61b5e0bb85628caf369432bc1e11b4509be297826f84de195e18586578cae1b5e18f86d79d8e1b5e19486d68dc719fc371c3110dc7122429746df96b61b7e3eb82bc8daf3b84369c3050da73b74369c6850d8f3bdc363c2d9024d0ede1db823a8d5f001c120458b8b16193a354c2750ba9137e6d284df87aa368a263cb65098f3b44263c51d098d047e67f811f823e33f2263cedb09bd106620c84c7860a131e17084c79dba131a353c5050cfd1a4613a869184de1a462ea86908d4b032c14941bb833e06ea34fc57f0d2f09bc32b46918cae09ca347ce070d1f0c84347c4090d1f1664347c01b0d1f365c347c62d0d1f35f4347cd930d1f36cc347c31d0d1f1804347ce170d1f003c347c5750d1f0d04347c57d0d1f2d74347ce490d1f0494347c4890d1f160c347c0cb0d1f09dc347c2930d1f172c347c4990d1f167c1bd468b876e33f223ac57f08eb0cc423ace4708eb0c7c23ac48908cf14bc18543c18782119e17d8b6e869f091c1a7c177045d02261a7808886f70d3c23a4313869e119a005c31300170dec005cd4100170d3c0054685869e1a422cccd410d3d081e1bd82079a82081e1a782078626081a20cc34f08330c4c20c426d86f609b66a0826d869e09b219bcd41066d03c66a080f0850b350414242939a820a4a2a9c34f0aa5164e189859284d70dec135cd4104d50c161a7830485170dec145cd41051515f61a7857c861f3504187c37b061d0c2e1bd830a801f003c2ccc37b0b3114b61bd852d801e14b233fc37b1bfd195e1a78eae8c9f0c4c7904023804636d200dc01b1b0518b60118db68c3f0dec700460186f6380a2eac34f1d61172e1a78eb28b6f0c4c79145a186263c922c6c01b1b01161e7d880e48a8f3b6c2a3cec1098f3bdc26345378cfe189a1dbccff076f04941db451f967a2b82283c177038d10561be8b5c87b702e429b4273862609ce76582739d8e09ce77082739dea09ce2c7827385b209ce1ed8273882a09ce791827385c209ca27ac1750701109e13d842689db0ecc11d44919466124208ac11505dd103e007840f8036103e011840f869e103e6a0840f86f6103e6da840f8a52103e701840f9c2e103e2cb840f8812103e34f840f9b06103e6cb840f9b62103e293840f9c02103e709840f8af2103e2c1840f84ee103e759840f9afa103e6c9840f9b5a103e282840f9bfe103e707840f8ae6103e2c0840f84ea103e758840f870a103e2cc840f8b0a103e2c3840f8b3e103e5ab840f8196103e149840f8932103e297840f8616103e298840f8afe103e137840f9d5e103e763840f9db6103e77b840f85b2103e093840f9dae103e760840f860a103e28e840f8652103e339840e89bf3b04263ced7024f0c4c09344ad80fa08a219dc01b0677350419dc37b06770d3c19dc3130677360419dcd97067736c419dc5270677380419dce130677) (ReplayFast.packedGroup 6 0x19b60bd866d82ea0c22335c5bf0cd7158c335cb710cd72d9c333c4550b75197e504865f8efe197e1d3865f82aa11522e8c5d116ad0e3e032838e8ba3174416b4659834a1b4a27fc45509fd193e7b1864f88a63d92316c7790c5b0adc27145bb9266148a19ac49d066b0cd417f406985c601a603485bb8242054a165c93305970b2c2ddc15d0b7510664058419902e1066060841982ea106612b827e86a3069420c411d802a0476230811d86a20472230c62d08c3117c23040bb817618b6091814c817701d405dc0bb08c112ce2598b5a8c3f14145ab427d84fa0742309c17b0c271cf40e345a196ca168650485a180fa168603a85a196ce16862d08b568c2309745ae460b8d420e320c9c1930949180602681088bc31f5c408427d835e09f22dbcef7098d1686499865e8b0f0ae411643618b0e0d82072c0e506c10d1e1a383608b3304b4159459380fa054a2c6cb690b1b09242c6c4550c21043608681808b171abc1ea456f8d722d92166c5d7059909ae136826b84d615be76c856f9de60aea293cdb10639101e6be801a857715bc15d4305850a0c16233830486b709ec0e34353860a1a12059c7cb06c9029602680a5816602960e580a5814a0d4e337849a86370c6c27543439de60d0e2b7834386ba0aee1ad82bb880e0aee7ba82bb86860aee2c582bb85760d4a203c593080d0d4e1a9864e863b18b418e40238046149a294c62d0a4d006e00d8d988933006c6cb42a78b1a365a149c293054d0a16142849886bb0d742d0435b86b616da18ec31d0c01149e294860086330c6430f432d8a4e187a042c32d0b3100b60428b5c805300a4016425b84b62d6a2c8c59116bd05460a88b70869f1f1c1a741938cd6064a2eec17b0e9d176e318893a8bab19a452343c7952e0f1a2e7c6fd16b5172e3758b6e81671afc05945c19b4a17060f68da28a8f2dbc2a3c4fb0a8f133c1ee437796ca0dde769837786ee151a2dac5db059516ce30b85b381320e022c8c7110be5163e76f858f870a3b4a188c3110cfd087e5b8821f954e087e10f85ae85cf053c173c24905cf0b9c11b45658b1e168213bc2770b95157e76b86c68a6f17745ab43a3874609ca28fcdad0a3f06a413743b799fa0ede33383b689cf2dc4273caf909cd141e2a581c689cf2dc4273c87f09cd13664f685ce8813102426cc04d09b31364283c0b50d45134606185aa85b3164416cc2d909a3190c77a43a196ce0e8677f83a082b706940ad44158fca08ea204c05b08130174204c0c30c150fde30983f784760fde66683f78d3a333a1f0cb6907c31154246421b87c22d7a10bc2170437086c235401587820052137cb5d04df391c137c4df04df15fc13741a9835215b2173c32f04e5055e06586f28293013c0a4c619071d04761fb8432802b2dbc00ac5cd002b172400ac015023b04740a4c6e902931b345b4411d818a04760a4811d96ce047600a811d96be0476204811d823a055e5b481578f96055e502815785fe055e28f80d082a32bdc33e411d818a04760a4811d96ce0476204811d882a0476173811d8abe047600a811d96be0476401811d9526047621c811d82a20476230811d96ae04765b4811d823a055e03d81578f96055e502815787ca055e068815788aa055e0848157809e055e02681578efe055e5b2815782ae19da0a8c5b302a32e6c0a8441596de105620a84d18b9a2d7a20acb6f082b173420ac015082b2da420ac7cb082b2d7420ac409082b21bc17f425584aa221a204cb71081316fc5b743ff881216621d0c3a104e50e964ff83a4868b28ec1a2c93309a10aae5fa83dc849b0134126c04f049b09ec126c24d16c908f63528498843b075c11e401596de00562e48014842336b40d4c6a71c1d015e03a846c802b015c00ac21d002b19a400acb6f002b2da400ac0c5002b0bec00ac1a9002b2d5c00ac03f002b01d400ac177002b0054108c21105571704155c24305570aac1a2c3ff068b2dc41a2c275068b08c41a2c345082b21bc20ac09f082b02ac20a421196ae084603a821185f60846334821196be0846236821186ca0846374843883532dbc0d4c5cd03532da40d4c21d035303140d4cb6f035319ec0d4c14903532d9c0d4cfdf0353303c0d4cefd035334640d4c683035319b40d4c2fb03533f340d4c05703530d840d4c3c10353339c0d4cd8b03532d7c0d4ce7f03533dc40d4c5bf03533ec40d4cb71035303940d4c1a5035321dc0d4c86f03532d6c0d4ce2103532d740d4c64b03530dcc0d4c55f035313bc0d4c03903533b440d4c04f035309ec0d4c1a904231924108c68f04230074108c17507b1056e093815b8a6e08ea02bcb6f00af172402bcb6f00af015c0adc5cd16bd015e5b7805785f6015e10e80578cd2015e5b48057818a015e02b815b96ae056e03a815b88da056e451815b8dd2118202bcb6900af141c02bcb6500af280c02bcb6f00af0bec02bc21d00af19a402bc3c100af031402bcbff00af19ec02bc66d00af052402bcb6700af303c02bc8a900af056c02bc46300af159402bc6e100af042402bc41b00ad056e0a4815b96ce056e607815b96ca056e501815b85f6056e334815b8856056e1d7815b8b46056e084815b809e056e2e6815b8b7e056e2d8815b85fe056e5b8815b88c2056e538815b80f6056e1d9815b8b6a056e564815b954e056e108815b96b6)) (q (ReplayFast.packedGroup 6 0x54e3358153944a0b8a08ec04f023b005408ec3b10239053e0bd814f8e72053e403814f845a053e703814f83ae053e707814f8c9e053e2b6814f8d3e053a0a2c593028b0b0425640fd809a03f65b280fd96de03f65b480fd84f603f600a80fd8d0e03f65b880fd85f603f600980fd81fa05164be8145831a05162f981458a5605165b3814585d20516337856280ff2dbc03fc2fb00ff0f7403fc55100ff2da403fc01500ff1a1c03fcb7100ff0d9403fc01300ff13b403fc4f300ff150c03fc60100ff042403fc10f00ff2d5c03fcb6500ff09ec03fc5ab00ff14e403fc8b300ff0e3403fc4eb00ff051403fc17b00ff1d2c03fc45500ff034403fcb6700ff01f403fc07f0b25010e18380439b16010e5ad804386e6010e343804396de010e17d80438b92010e7e680439fbe010e1b0804396d2010e1ee80438706010e00a80439b7a010e5b880439ee2010e73f8043888e010e23880438cee010e12380438f9e010e02b80438026010e279804396ae010e67380438c02010e084804396ca010e13d804384de010e0d48043858a010e161804382a6010e116804382f6010a137cb6f04df2da4137c44704df015c137cb5704df091c137c5c904df0054137c50d04df191c137c2f504df1174137c22504df1d2c137c6410cd506a65ab81a996e206a643781a9952606a654a81a9803e06a670381a9854606a60d4826f959209be270826f949a09be52a826f88aa09be2aa8698835338840d4c2a7035314a40d4cb5b0353192c0d4c32103531bc40d4cd7d0353364c0d4cdb303530cb40d4ce19035315d40d4ce470353160c0d4c27703532d940d4ce13035315c40d4c58103531aa40d4c38503533b2c0d4ced1035314b40d4c341035315f40d4c59f03532b740d4c44d03532a940d4c4df03530edc0d4cdad035306a413742a39ec60a8e1518f64860f2d6c183cb6f060f0bec183cb69060f0054183c3dd060f1a1c183cb71060f0fec183ca05060f1b34183c7cb060f2d74183c013060f0cd4183c2ff060f1544183c543060f1024183cb57060f2d94183c73d060f1864183c2f5060f12bc183c77f060f2a4c183c01f060f0664183c815060f10d4183c115060f197c183c52b060f117c183c8dd060f13b4275410196b604065b7810188560406212810196ca040608083078cd20c1e269830789920c1e221830796d20c1e5b3830787e60c1e501830784a60c1e12383078db6028a080c2fb02030f74080cb6f02032da4080c41102032d6c080c28102030404183c45f060f02f4183c54d060f0bfc183c247060f1f2c381428196b60a0617d828186e60a062158281884a0a065b2828196de0a065b4828194060a06295828188220a0620d82819b7a0a06343828196e20a062d082819b160a0608f828196ba0a062a88281896a0a06219828187ca0a062d582818b260a0612d828196ce0a06251828192660a0636d8038823f0a9c08fc529023f14b408fc42b023f109408fcb65023f2dbc08fcb69023f280c08fc52b023f10a408fc477023f2a4c08fc459023f3d8c08fc687023f3f3408fcfdf023f0d8408fcb71023f113408fc411023f106c08fc11f0503165c140ced105032d6c140c64b05033884140c2fb05033dc4140ce7f0503111c140c4710503137c140c67705031f3c140c0570503004c140c01f050336c4140cce70503381c140c32d05031bc4140ce170503384c140cd7d050315d4140c5710503364c140c34105030cfc140cdad050315f4140c27705031a9c140c59f0503383c140c56d05030cf4140c6a905033b2c140c385050309bc140c55105030afc140c2b50d2509be16c826f819609be5ab826f9da209be723826f84de0a062bf82818dda0a0614282818d2e0a0668c8281860e0a0614085b79d8e16de38685b78bb216de76d85b68b432da42d0c3fb0b431684346cb5d0d1b12d40a9468796de16fa342c66907e50bee17d8b6e89e7013c279c6b5021110b6062842c89db01ec36a41c98216072634681088147071c051c1c90147028c25844c58952072a23dcb7108f71f6423dc7db08f71154276436f86460e02189c01f102d0b3e25782ce829b2a5c0a6c01d1015048605682ee81772da405dcb71017721bc05dc6990177202c05dc8150177115405dc24901772a5405dc7e1017716ec05dc47b01770cbc05dcaf90177069405dced301772a9405dc4ab01770c4c05dc23b0177076405dce470177214c2e1404580ea01163e3804588aa01165b780458b9a0116223804587da011606b804587c20116279804596ba01160a680458c6201165b280458176011608c804582420116022836f898a0dbe1b781c682830e0c0a0468383c608ba33fc01d102108f611e852e8c3f2d7430fc8110c3f0bf435542e796de0b9e00482e789920b9e02b82e787be0b9e5ab82e78c8e15520a7c14f05cf08dc173c38505cf3b1c173cedb05cf3bdc173c2d905cf0b9c30fc61f024d18ce49986d08c4f2074570461f8d36189a286c17b0a1b05d440544db818a136e06084da885b01d4216c50d0c650b8e33282e395460b8e2aa861e81770b8c05dc075017509f613e81c68833281420cc7cb0833005420cc8110833202c20cc13f0d0d0bd640582f585ea10621d5c42d07570e641d5467d8fb219f639c88148cef1f0c33bc86b05fd0be617182f88cdf05ec337c1751029) (ReplayFast.packedGroup 6 0x1265b780498d9a012617f80498026012605e80498812012601c8049885a2d9201dcb6f007702d401dc57700771a1c01dcb71007702d401dca9700772dbc01dc2fb007703f401dc5cb00772da401dc6470077005401dc0690077007401dc03b00932d6c024c3c700932044024c80b009304fc024c10f0093111c024c36500930cd4024c61f00932d74024c1dd00930794024c1e300930974024c46f00930464024c11d00930914024c1f300930124038c46500e318c4038c071014b2d5c052c74b014b035c052c3d7014b07ec052ca03014b02945b24071817e01c6192854280932dbc024c44700932d74024c46f0093048c024c0150093116c024c2cd0093030c024c06300930c94024c04900e3168c038c4ed00e3123c038c07116c904765b4811d96de0476112811d8ac604762ac811d8c8204765b3811d8c662d92087cb6f021f2da4087c5cb021f091c087c057021f0b9c087c703021f0894087cb57021f0134081c64102071d2c081c66b16c904061c48ae081fb02d407ecb6f0acd01a605a806996b600c201dc4290077109401dcb65007711dc5b4403196de00c65b480318f9600c6223803196ba00c654b80318b9200c6502803195b600c62b38031802a00c60608031803a00c6343803196e200c617d803189b600c620c8031902200c640580318d9a00c619a80318c3e00c603480318c6200c612e80318e7a00c615b80318d6e00c60eb803188ca00c6237803196ae00c60688031821200c608c8031807600c601880fd897603f602c8b7281cf0b0424b40c18856030621480c1884a15ba05acb5b016b1a1c05acb71016b0bec05acb6f016b040405ac0b5018319a4060c4cf0183134c060c4c901832d9c060c4b101830054060c0c101cf1324073cb5b01cf133c073c4b101cf134c073cb6701cf2da4073c66901cf039c07ec24701fb1f2c07ec27501fb028c07ec1cf01fb2d5c07ec04f01fb013407ec17b01fb19bc07ec3ad01fb2d9407ec2cb01fb29342dd40e796ba039e2b480e78992039e5ad80e7899e039e25880e796d2039e33480e784a6039e19a80e796ca039e0ee80e7809a039e12080e78396039e34280e78c5a039e31880e7895e039e090839081832da4060c3fb0183111c060c1cb0183091c060c04f01830134060c03f0183073c060cb6501832d5c060c17b018319bc060c5bb01830eb4060ca4d059501c65ab807196d201c65018071926601c60688071896e01c639c807180e203060138108816b1a1c05acb6f016b0bec05ac5c9016b3f3405acfdf016b0d8405ac3dd016b040405acb5b016b192c05ace21016b36f405acf71016b39fc05ac373016b0c1c05acd8b016b0a9c05ac529016b14b405ac0e7016b030405ac0b501fb030c07ece0701fb156c07ece1701fb15d407ec34101fb15f407ec0fd02071544081c4890207153c081c45f020716ac081cdb102070cb4081ce13020715c4081c33f020709dc081c0af02073924081c58102071aa4081cecb0207166c081c0810207091c081c70302070134081c103021f2d94087ced1021f339c087c385021f0cec087cd19021f051c087c225021f08a4087c179021f0c8c087c2af021f146c16940819cfe0206710808196b602061b98081854e020629480818182020670380819c2e02062ba80819b62020619680819c2602062b88081867e020613b80818a5a02061a080818afa020672480818b02020635480819d9602062cd8081818602065b780818aa202062d5808188be020609280818b2e020605a80818ab6020634380818b9202067e680819fbe02061b080818c96020617d80819ee2020619a808186ca020617f80818026020609b80818c3602066738081881202060858081819602065b280819da202060238081810a02061c28081867602066be808185b2020668c80819b2602060a180818e2602066d680818d4e020670780818ada02062bf80818d2e020676380819db6020677b8081824e020626380819dae020612780819d82020675d80819d72020604380818102043e1bf810f8602173a057c54f015f111c057c2c3015f0afc057c2b5015f091c057c22d015f02bc19140fd81ce03f605f80fd820203f65ad80fd96de03f617d80fd87ba03f618380fd9b1603f61b980fd8d0e03f62e480fd9f9a03f67ef80fd86c203f65b480fd870603f600a80fd9b7a03f65b880fd9ee203f673f80fd96ba03f622380fd88e203f633b80fd848e03f63e780fd802603f667380fd81fa043e5b2810f9406043e0d4826e81fb2dbc07ec04d01fb102407ec54d0e05039e6de80e796b6039e08080e796de039e17d80e787ba039e1b980e7860e039e6c580e7854e039e29480e78a5a039e7ef80e78d0e039e1a380e78b92039e7e680e78a4a039e7d880e796d2039e32580e79c42039e5b880e79ee2039e73f80e78086039e5ae80e79c92039e09280e78912039e2a780e780d2039e2bd80e78b2e039e6d880e78afa039e19680e79c32039e2ba80e78b06039e13b80e780fe039e12380e780ae039e37d80e78e06039e5ab80e7808e039e02680e796ca039e76880e78b3e039e07e80e799ce039e08780e78196039e073811d810a04766be811d9b2604766d6811d8d4e047670a811d8ae204762c0811d8d5204760a2811d96ce047677e811d823a053e1d6814f82f6053e39c814f829e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d65b280759da201d60c680758b7601d66738075949a01d652a807588aa01d606580758aaa01d613180758bbe01d6042807585ea01d62578075848201d614280759afa01d654a8075814e01d605480759b2a01d6297807589ca01d617780759d7201d618580758d4e01d624e80758b3a01d670880759c2a01d62f980758ae601d62b6807580e201d600f8075867e01d619e80759c9201d67038075902a01d613b80758d5201d62bf8075863e01d63f28075870a01d676280758d2e01d6194865880d32e5c03440718e7201c622e8071803e1a62024c03b0093010c024c09b00932d6c024cb6f00931324024c4b10093134c024cb6700932da4024c669009300c4024c54b00931a1c024cb7100930bec024cb5d009321bc024c2ff0093091c024c50500932d5c024c3ad00930054024c04900e305ec038c1b900e305d4038c41700e31a64038c66716c9012600a804996de0126269804996ce01265b48049848e0126282804996ae01261d6804996ba012633480498cf201260e88049809201c65b28071809e01c657d8071888601c645480718cd601c61118071875e01c639c85b480732dbc01cc04300732da401cc03100732d6c01cc03b00731a1c01ccb7100730bec01cc0710073154401cc03900eb091c03ac3d100eb094c03ac01300eb10245b2403996de00e62a88039813600e65ad8039899200e6258803989a600e65b3803996d200e62a580398a0a00e65ab803980ea00e60dc8039864600e620b8039814e00e60c680398b9e00e604f803981ee00e203acb5700eb134c03acb6700eb2da403ac66900eb19e403ac1d100eb2d9403ac04f00eb110c03ac8a900eb16ec03ac19d00eb088c03aca4d00eb295403ac55500eb043403ac07b00eb18fc03ac0e7045d01c65b78071870601c601d8071808601c604d807196b601c62648071896201c626980719dfa01c65b380719f6201c65b480718cd201c66de807186e601c601880719b1601c615380718a5201c629680718a9601c632580719c4201c6343807196e201c617d80719ee201c673f80719fbe01c65ae80719c8e01c6437807188e201c62bd807185fe01c600980718afa01c6123807199ce01c62828071864201c6378807196ae01c66be8071875a01c66c980718c9a01c66d980719b5a01c619680718d4e01c670c80719c2a01c62ba80718ae201c62c180718b0201c613b80718d5201c676580718b3601c6024807182f601c60dc807182de01c60ba8071843201c61918071882e01c624f807184d201c65b280719f9a01c62dd807181ca01c65268071817601c60ac8071818a1892024c4d300932d9c024cb6900932d5c024c3ad0093091c024cb5d009321bc024c669009319e4024c40300932d94024c04f0093110c024c8a9009316ec024c19d00930934024ca4d00932954024c62b00931554024c22f009301ec08640438062010e01d80438d0e010e5b8804385f6010e02180498a9601265b780498b9601261ef804995c20126551804987ba01262418049834201261c4804996d2012604e8049803a012600a804996b601261e38049829a01264088049827e0126024807196ba01c60388075835e01d6199845080e32dbc038c50500e316cc038c22500e3040c5ab404996de01261ee8049802a01260a6804996d2012600e804987be01262e58049888e01260c98049848e012602b804985ce012630b80498ac601261128049852e01265ab804996ca01265b380498c820126454804992660602021cb69008700c4021cb5b008700ec021c2fb00872dbc021c04900871544021c54f0087159c021c04300e3091c038c07500e30294038cb6500e3129c038c4a100e3105c1c04043808601c65b780718aa201c6018807180e201fe2b3807f891201fe6c5807f96b601fe6de807f810201fa052cb6f014b1544052c2fb014b00ec052c031014b01c4052c567014b0054052c54f014b2d6c052c54b014b1414052cb57014b01d4052c09f014b004c052c615014b25f4052c5f3014b1aec052c52b014b1274052c0e9014b0ef4052c29d014b19bc2c3409f8212027e268810a80eb2d6c03ac1b300eb06e403ac22d00eb0abc03ac2b900eb0bbc03ac2a100eb029c03ac0f500eb16ac03ac36f00eb027c29c404396de010e2a8804385f6010e03880438ace010e5ad8043815e010e268804280e31044038c45f050101266de804996b601261b98049806201266c5804980760126343804996e2012617d80499cfe01267ef804996de01265ae804990de012623880498cee012617f8049820e01260098049848e012602b8049802a01262e480498ace012608f80499f9a01261b08049809201c65b28071894e01c65cb8071881201c62a68069882e185a024cb6f0093004c024cce700932d74024c38300932d6c024c3730093152c024cdbd00932dc4024cf71009309bc024c1a900930e2c024cb97009307242324031807600c62a580318d0e00c65b8803185f600c65b78031838600c60de80318ac600c65b380318062012604d804989920126342804996d2012622180498f9601265b2804989ae0126223804989420126287804996ba012617c804984c6012603a80498cea1152018c03b006306f4018c1c300632d6c018c2fb00630894018c049006300c41ee4049838a01265ad804996d201263e5804985f6) (q (ReplayFast.packedGroup 6 0xd4c054cef30151049618a8125862e0e72091cb6702470f34091c349091d04865df822a823f3b7408fcedb023f0b84760411d96b6047606d825a8233154c1a140b585ca02d2087c07908d9043657d83f081f701ec07dc24701f719a407dc7ab01f5020624e8081819a02061ed8081817a0202083cb6f020f00fc083c04d020f15ac083c107021b2d5c086cb65021b0ec4086cb71021b1ce4086c74b021b201c086c5c9021b1994086cb69021b2a8c086c933021b1154086c1fb0a45041e5b785be820718fc36440fd8b2e03f61ff80fd893203f66d880fd865a03f66be80fd9b2603f66d680fd8d4e03f670a80fd8ae203f62b980fd9c3e03f670880fd861603f6325823c81ef2d7407bce4901ef122423340f596de0aaa073cb6701cf0f341a640d790de1642061cb6f0187134c1ee40bf864202fe1ff80bf893202fe6d880bf865a02fe70980bf8ae202fe2c080bf8d5202fe6be80bf9b2602fe6d680bf8d4e02fe70780bf8ada02fe2bf80bf8d2e02fe76380bf9db602fe01180bf9c2e02fe2ba80bf8b0602fe13b80bf801e02fe2bd80bf8afa02fe76580bf8b3602fe02480bf85b202fe29b80bf8d8a02fe67f826a8177059405dc20d04a902d62788b5c815f0c84057c3ff015f1264057cdb1015f0cb4057ce13015f15c4057c581015f1aa4057cd7d015f364c057cdad015f1a9c057ce0f015f15b4057c57f015f1a5c057cec7015f008c057ce17015f15d4057c583015f09dc057c00f015f1614057c57d015f3b2c057c59b015f0124057c2d9015f0ddc057c6d3015f04bc0ab40a99ee20aea053ca3b0c6502962bf80a588ea029672480a58dde1bb204fc2dd013f0df427b409b83b6122a040c60716b901fe24e807f887a01fe5b8807f90ee01fe222807f90de01fe2eb807f8a4211ba03ec29b00fb06b4085407596d201d63188075879a01d613c83a680af1a0402bc37316b50126765858e808b0b7427a404388de010e5df82c680770ce45b3401380262d7a018c49d006321dc018c86f006307745ad401589620056191840280272da4009c03100271a1c009cb7100270bec009cb6f00271f1c009c3e300270fe4009c2ff00272d6c009cb5d00271274009c013002b005401dc5690077080c01dc03b059d004e01880138d0e004e5b880138f8e004e1f1801396b6004e17f8013889e004e17d801396de004e00a80138b92004e01d8013829a004e1ee801385ea004e0098043817a010e5498043803e010e2048043902a010e5b280439406010e1a2804396ce010e03e8043808601162a18045813e01160278045808a01260db804989c6012631880498f66012618d848e808b2cf4022c455008b2b74022c15d008b1214022c2b3008b1ecc022c8dd0a7d010e5ad80438856010e20d804387ca010e29580438b56096a01dc7c7007705ec01dc74500771cd401dc73b00771d0c01dc7b100770f8401dcb5700772d9401dc045007710942a1403196d200c65b78031807600c6269803196ce00c62648031899e00c633480318d0e00c65b880318062010e43b804385f6010e37f80438436010e12380438f96010e02180498092015e02b8075802a01d62e480758aee01d603a807f88d601fe2d7807f8b7601fe5b2807f884a01fe026807f85ea01fe5b3807f875a01fe334807f96e201fe553807f952a01fe00f807f8cfa01fe40a807f8fb601fe23d807f806601fe133807f833601fe232807f95ba01fe318807f8a9601fe2c6807f8e0601fe110807f834e01fe285807f833e01fe230807f8432073203aca7300eb0a2403ac01f0a81015e5b7805789a6015e5b3805796e2015e3348057899e015e12380578f96015e26480578092015e1d680578e72015e22a80578b76015e5b28057809a015e2e4805782f6015e123805790ee015e55380578c26015e20180578a96015e1fe80578ff61502024c50516ad010e3e58043848e010e5b8804390ee010e553804396de010e5ae80438fae010e1fe8043802a010e2e480438cda010e2d68043808601265ab804980e2012633580498cf22d92021cb5d008710e4021c661069d00ee343803b96e200ee018803b90ee00ee553803b85f600ee5b7803b8dfe00ee10d803b848e00ee02b803b96ae00ee01d80438b96010e1ee804387be010e00a804395be010e00e80438c8e010e2a08043829a010e40880438a1a010e53b804394e6010e53d80438aaa010e14b80438fb6010e2b18043844a010e2d780438766010e11080438336010e2668043832216f201dc05700772d5c01dcb7100772dbc01dc383007711ac01dca4d0077295401dc5550077005401dc56700770bd401dc01f051100e622a8140806300e4018cb6f0063010c018cb6900631324018c03b00632d6c018c68700632dc4018c2fb006300c4024c24700930ccc024c25300930bfc024cb65009321bc024c1dd0a1d00c673f80319b7a00c65ad803186e600c601880499b16012615380498a5201260248075891201d66d88075865a01d670c80758a5a01d671080758aea01d61a080758afa01d609280758b2e01d601d8075808601d604d807596de01d62648075896201d6269807596ce01d67d8807596d201d633480758c9601d6343807596e201d617d80759ee201d67ef80758a0a01d65ab8075875a01d600a80758b9201d62bb80759f9a01d6072807580d2) (ReplayFast.packedGroup 6 0x27e003809f96ca027e0d0809f8d12027e5af809f837a027e04f8171840a05c60ff8171884605c65b4817188ee05c62d68171871205c623e817196e205c637b817196b605c62588171880605c617f8171886206ca04fc689013f2d7404fcb5f013f0b4c04fc1cf013f2dbc04fc09f02e306840b8c1bd02e30b3c0b8ca9302e32d940b8c9ff02e300740b8cadb02e30a8c0b8409f858e027e344809f96ba027e5af809f85a6027e0e7809f8342027e0de809f96de027e167809f9526027e5b2809f93fe027e56d809f8546027e211809f813e05c6163817185ca05c65498171884605c60038171813a05c60e8817184fa05c61be817186de05c6258817180f605c627b8171888605c65ad817196ce05c60e28171914e05c60bf8180813f001c04fc2e5013f027404fc241013f027c0b8c17105c72d9c171c0c705c719d45b442d3837a0b4e54982d396ca0b4e4ff82d38d120b4a16ec5bf16dd0b4e5b782d395c20b4e2fb82d385a60b765b885be85a72cf424642cf96ca0b3e0de82cf93fe0b3e34482cf848e0b3e5b482cf89c60b3e23e82cf96e20b3e17f82cf967a16b20dec5c916dd06860d081bd96de17220d0c1eb034307bc0d0cb5d034306840dec555037b00fc5ab41a196ca068654981a18cca068601f81a196ae068645781a1874a068616781a185a603ee16380fb82ea03ee33480fb96ae03ee1c480fb809e03ee2b580fb902e03ee27580fb850203ee07d81a1834206f612181bd835a06f65af81bd85fe06f619a81bc85a70b1c169c56b10150b3e16382cf85ba0b3e2b5880a859b1724166c5bf059b1bdc5b842cb8026345a163cb5900250b1628c829c8583013415fc417012d05be0e5816f880605be0b7850e857b2d7c15ec1cf05fd0ade39f8486841719a4105c44307e507c60f8820b83de082e549820a812f156404bc0970c2d0ad60f284b881cf2d9c073c4d301cd0ace1b38b5685570e5418c4227844e2da212dc25b16bd07de19681f7863207de6de81f78b2a36b20a3cfb1028f2da40a3c1f7028f1a6c0a3c379028d08861108b5c854b1994152cae1054b2d94152c54b054b28141d441fd80f20d9a090c65516ad02ae0908224813b071c04ec0ab03a101160ba8045848e01160e78045838e01160e88045813a011605580458312011602281fd8a062dba030c17b00c307f4030c6ab1029017602e806180c20a9605c862283930a940e4c6ed039314bc0e4c30b03930c7c0e441dd82f607760bb81dd82ea07760ee8b5685471b3c56d4285875e118a0ddca970cfd01a65ae806980d206ee33681bb882e2d6a034cb5d00d319e4034c1c700d3129c034c069037706ec142cb5b050b21a4142c5e1050b2a541df40a7814e2da2135ca9704d50a063f1861084f30e0c301426b885614ea009c26b002509d612482758aaa121a137c01f0dfd09ae2e68b6e84bb0c4c40a411f9d8e047a045cb7101171154273402f81162d9a014c02f0051035e06b8b5e84b7073c1f64235846a2d7a101c169040502ee5ab80bb807e1882050c137014100ae59e80ba805300ac01442558d622d7a126c42905e108f62dd8b68846b073c1fc422f8cee2d7a111c42b130502d605a8b5c8087010c5ae420382d6080a0f6c49903db0d6420341e183da0782110c2d502b1086e01b821b81c2042a10cc54b06b504fe405813f827e2042108c42b04231adc084420f96ce083e77e820f8c920282101c68b0407054c5ac4085864202161ff8085810a080e1018d18841b19c4106c3c116b1080e0a980ca83e7019c34141e183c2162a03bc07707e1077633d830883b711dc1f441cf8f8e2da20ddc4b10375072619481c9851607263288e488137268404dcb5701370f1404dc20f013507164b781c5875e07161f7841c837b207417741b9954a06e64b78adc836f077c0dbc1e9078506ce23f880a835312c40e841a7855a068207cc5c701f303e415e41a180f6068631e8224833f109425f40538cf2014e6d1805380a6067e2e0855883272d9c0c9ceff0745064667381918c960cda011ce4700472d74011c4df0047008c0c8ce17032315d40c8c583032309dc0c8c00f032315ec0c8c57d03233b2c0c8c59b0323362c0c8c3730323364c0c8c6ed0a3d055e5af8157893a055a0b2c01d1c0d055e2fb815796be055e3e38b6882a733fc0a9c4c119f9053e0c7814f8996053e258814f891e053e1dd814f873618220a3c127046d05164bb85a8811710ec045c08b028b10fc11a414381be042a09bc321026f0ffc09bcd7d026f364c09bcdad026f139409bc489026f1bb409bc6ef16b904be2c0812f867a04be723812f8ada04be2448210824f3b24093cec1024f3b7c2af40a1854e028619080a187fe02866be80a19b2602866d980a1863a028670b80a18aea028618c80a19c2602862b880a1867e028613b80a18d4e028670780a18ada028619e80a1814a1a42039c04700e70914039c07301430f3c05040bf96b602fe18b80bf81be0a82054c2a701530c84054c3ff015335f4054cd93015336cc054c31d0153385c054c575015336b4054c3190153384c054c57101530cfc054c27701531a9c054ce0f015315b4054c33d01531aa4054c04901533b1c054c11f01533bdc054c5650153003c054c341015315f4054c59f01530b64054c537015302fc054ccfd01530a2c054c26d0153))) (q (q (ReplayFast.packedGroup 6 0xb1c000c71100032da4000c5cd000317cc000c49d000301ac000c00100c3280c030cb6500c30134030c2c700c3152c030c6cd00c30834030c5bf00c32dc4030c6b300c3035c030cb5b00c32d74030c37500c305ec030c4af00c302d43814001858e00065b480018e2200062e680018d9a00062f98001893a00060358001841a000629580018b9200062df800195b6000656e800196e2000654a8001967a000655280018d66000606b800196b600065ae800185ca000600080618cd2018626780618992018626980618ad201862f88061896201865b3806180620186221806188620186056806196ca018603084e88003004c000c2c70003033c000c5cd000316fc000cb710003035c000cb5d00030b94000c71100031acc000cb5b00032a5c000cb6900031b34000c5f300031274000c3ed00031f3c000c7c3000301ac000c20d00030f74000c62f00030524000c5b90003122c000c11700030754000c6bb000308ec000c1ff0003013c000c12b00032d94000c66f00031854000c60d000309f4000c22d00032d5c000c479000301bc000c06700030ae4000c1d700030004162414996b6052603d8149844a0526337814982f205262588450819f0b1c067c5cd04b502b601f80ad96ae02b6026818c80d70b1c035c24700d7090c1f6405187d601463518051871e0422012c2c7004b0094028c38300a31734028cb6900a30144035c1ff00d71c44035c06b015b2d6c056c5ef015b2a9c056c3e3015b091c056c0cf015b2a5c056ca95015b03d4056c2010159033e1d58ade80d70b1c035c42500d70144035c1ff00d71c44035c04d00d7042c035c10900d72da4035c02500d71734035c06b019f033c0a4c2bf029312c40a4cbb90293072c0a4c3e702930bac0a4ca950159033e16380cf88fe033e38880cf8706033e00480cf8c5e033e2a780cf8a9a033e2a280cf85fe033e15e80cf96ba033e1c380cf848e033e05880cf96ae033e1cc80cf80e2033e54980ce815b0b1c056c5c9015b07c4056c5bf015b1094056c1ff015b1c44056c04d015b042c056c383015b14ac056cadd015b2a94056caa7015b2d6c056c06b015b02b40a4c009029318bc0a4c54f044102b65ad80ad809a02b615f80ad896202b612380ad866602b60e580ad85de02b622380ad8a1e02b612c8b5c80d70134035c5cd00d70254035c17900d7129c035c2bf00d703bc035c24700d716ac035c0bd05fd0146163805196d201462128051804a01462e680518d9a01463148051940a01463888051893a01462f780518c5e01464378051817a0146026805196b601465ae8051870e0146084805182160146069805196ae01462d58051883e0146032805180da014614080518a560146028806b83561252012cb69004b0b1c012c0ad004b0094035c42b00d70e0c035c5cd00d71b34035c62900d71f2c035ca0500d70134035c71100d71c34035c71300d71274035c5ef00d718bc035c86f00d702f4035c10900d7042c035cb5b00d72d74035c38700d70314035c5ab00d7037c035c21b00d7034c035c54900d72d5c035c26500d70194035c42100d7107c035c2b700d71cf4035cac900d70404035c77f00d70554035c45500d70e9c035c8e100d5040621581018c320406035810194be040622a810189f204061318101849e04062878101829204061e5810187a604065b9810189360872035ca0500d502b616380ad804a02b621580ad870602b62e680ad848e02b61f680ad85fe02b61b280ad87c602b631780ad90de02b605e80ad96b602b65ae80ad870e02b62a480ad96ae02b633d80ad8e7a02b6034825c80d703fc035c3a700d7130c035c16700d7176c035c19b00d724f4035c5a5044501a61638069870e01a65ab80698e7a01a633d8069843601a61238069809a01a65dc8069847e01a61228069838601a60d8806996d201a62778069821601a60698069828601a61f38069886a01a62d58069856e01a61c4806980ca01a6077806980d201ae22a806b84c601ae0aa806b848201ae3bf806b815a01ae30c839280d303fc034c4c300d32d9c034c12300d301ac1e44025858e009621580258b9a0096026802596d200960ff80258e22009623f8025821600960348025848e00965dc8025847e009612280258666009617f802587c60096317802590de009605e802596b600965ae80258b5600960698025843600960a180258d7e00960b78025839600961f380258952009625380258a1e0096080802586fa0096131802586e2009612c8025952600960b6802585de009622a8025804a06be18681af81a206be1e48b6682032044080c101086905be0d7816f81de12c2034c2c700d310ac034c1ff00d311fc034c71100d32da4034c04d00d31734034c2cf00d30bfc034c2bd00d30b4c034c2bf00d305bc034cb5b00d32a9c034c39f00d301a4137c42304df0eac137c50715c101a61638069954e01a61c180698b9a01a61378069952601a613c806885a70b1c169c38305a70024169c54f05a702c4169c54505a7108c169c55705a7061c169ca9304410b3e02682ce83ff01340ffc5cd03ff17cc0ffc6ff03ff0f440ff42cf8bde07fe31781ef857e2d6a0f5c5bf03d72a5c0f5c54116e106f64b7856083430b940d0c2f7034317845ae41818852076a0b8c2c702e319ec0b8c1ef02e307ac13a409f858e) (ReplayFast.packedGroup 6 0x57e5ab815f809a057e5b2815f837a057e16a815f8176057e447815f8f86057e0d7815f8356057e074815f852a057e148815f851a057e179815f85d6057e2df815f859a057e12e815f85a6057e5b8815f9592057e2aa815f82c6057e22a815f8766057e41f815f8476057e3b3815f82be0b5a09ec13d03a106f600081bd8ac206f60de81cd885607365b281cd809a0736302813d8522042a05dc5cd01770d3c05dca71017702ec09ec2c7027b11ac2df40bb8b9202ee2e680bb86b602ee1a780bb94e202ee53c80bb94ee02ee3e580bb911e02ee3e180bb848e02ee0d780bb835602ee00080bb86b202ee1ee80bb8b7e02ee17b80bb85ca02ee5b880bb842e02ee23580bb8b5e02ee5ae80bb954e02ee2a080bb95f602ee3eb80bb83ba02ee56e80bb8b5a02ee54a80bb885602ee0cd80bb85aa02ee11d80bb856e02ee16280bb8bea02ee09e80bb849202ee13780bb96ce02ee05d81cd8572073648881cd839a088e10a82238c3a088e41f822381d2088e08d822388e6182a0e6c1dd039b29c40e6ca77039b097c0e6c513039b29e40e6ca77039b1f2c0e6c247039b100c0e6c679039b013c2d840bb827a02ee12480bb80f602ee0ff80bb84ca02ee48a80bb845602ee5ab80bb8bba02ee1b580bb807e02ee3a980bb8bf602ee2fe80bb844602ee20980bb84be02ee28980bb8ece02ee0e680bb81760aa625385b084df0924137c19b04df0adc137c23b04df0b54137c7d704df0dc4137c5d504df292c137ca4904df17f4137c5ff04df0aa4137c22304df26b4137c5dd04df08c4137c26f06df17941b7c2d706df1a541b7c40d06dd0dc648c8371922e0ae21b7c5d506df292c1b7ca4906df17fc1b7c2a906df26b41b7c5dd06df08c41b7c26f06df17a41b7c5eb06df2dd41b7c5b106df26dc0cf435b8b9a0d6e2f9835b8d7a0d6e2f7835b96ba0d6e17283dc86b3073c1a7cb6f069f0f8c1a7cb710b7d0d363a1834d82f2202a1a2c5c91f990d0e1a183458b9a0bfa1a1c87706850b6e16d8b7086872dc42df433b85aa2d72187c175061f00741ec429783860a5e14b814c85cf05e45ab409981320b9e5ae82e7816a0b9e17282e787020b9e14082e7819e19ba169c7df05a71ce412e42b380f60ace0d382b2859f17245b742cb848e0b2e1218364858f0e0c5b7401f803e0b1e09482c784fa0b1e5b785cc821b2d74086c12b021909f65af827d839e0d92094cb6f02531734094c8090253007c094c2c702532d9c094c2d302532da4094c8010253201c094ca9702532d7c094c5f302530d94094c6cd02531274094c24702532dbc094c66f02530c3c094c2f7025309f4094c07b0253035c094c5bf02532dc4094c47102530954094c445025302d4094cb5b025309fc094c2bf0253031c094c08102532d94094c26702531214094c129049d0b1e5b782c796d20b1e00f82c790120b1e40082c7900e0b1e54b82c785ee0b1e26982c785960b1e2e682c78be60b1e1b282c78d9a0b1e12382c7821e0b1e5ab82c78cde0b1e54a82c7844a0b1e0d382c785ce0b1e08b82c781ea0b1e1ee82c783aa0b1e5b882c7859e0b1e23882c7888a0b1e5b282c784fe0b1e163808085972d7c2e642c7890a0b1e133851083930b2c0e4c1c9058d07760ee82c6855b108416341b383660b1a12dc25b058d088611082c6834f069c163409b855a0b1a009c0130137026c16340238596008a107c2c7041f0b2c10741c5838a0b1a0c8c2cb03210ce626082c6820f041c163410382060b1a054c2cb015302a4163403b80760b1a050c2c701430b2c050408181020b1a052c2c7014b0b2c05240fd859603f209bc2c7026f0b2c09b40af858e02be16580ae82a7054c163433785961bb2149c2cb05250cce16583fe864b0b2c207431b877e0b1a005c2cb00150c4e2b582c68623004c331430f87620b1a103c2cb040d04d609a82c681db03b416343098cf60b1a183c55d058d0c0e32e82c681bb037416343018ca20b1a17dc303058d0be6009839684db0b2c13640f1859603c2145c2cb05150bd6165830e84c3004c13042f188460b1a177c421058d0bae23f82c685ab0b5416342e98a120b1a173c53d058d0b8e20f82c685a7004c22b42c588160b1a15cc01308010ade1f782c684df18d416342658c720b1a12cc9a7058d093e1e282c68463004c2e2421d93420b1a100c645058d07fe31f82c683e318f416341c38dca0b1a0d8c6e7058d06be38982c683571c34163418d8e220b1a0bcc67b058d05be36082c682db1b7416341498db20b1a095c6cb058d048636182c6822f004c24540d7802616e2067c2c7019f05dc067c67b16ad02b62e68b6e802f00d400bc017021501ae163806b846201ae116806b80f20482033c0130b7101863538061862201866de80618b2a14ba018c0f516e100065b78001858e000603580018e2200065b48001819e00062e680018be600063668001800200c62df803196e200c64be803181ae00c65b2803196ba00c61728031859e00c6018806180c2019e5ab806782ee019e01f8067838e019e28780678942019e25385d280c30b1c030c01300c325f4030cb6500c325cc030c20d00c31c44030c06100cf1324033c4d300cf0ab4033c50f00cf2d9c033c26100cf02b4033c66f038d01861638061802601861ef806187ba01862118061837601860d382608003)) (q (ReplayFast.packedGroup 6 0x664019c45500671144019c2a100670e9c019c075006714ac019c30d0067036c019c8dd00670f94019c465006716640194027804e00f65b885be804f0bbc013ca97004f00c4013cb5b004f07fc013c179004f1cf4013c027007b173401ec437007b127401eca05007b1f2c01ec2e3007b0a0401eca95007b2a4c01ec5c9007b063401ec1af007b06ac01ec86f007b2d7401ec0b5007b16fc01ec0ff007b115401ecb35007b2cf401ec263007b055401ecadd007b093401ec77f007b084401ec10b007b050c01ec619007b00f4028c0e100a32d94028c50f00a30224028c05b00a30194028c05100d30404034c36900d102265ae808985ca0226018808996b6022624e80898b5602260168089817a0226232808986d20f7202bc4e500c100e601f80b6806316fc018c08b00631f2c018c03900632d74018c1dd0063073c018c247006300c402bcbc700af0acc02bc5c900af00c402bc08b00af1f2c02bc03900af2d7402bc4cf00af132402bc4d300af19a402bcb7100af2a9c02bc7cb00af077402bc86900af091c02bcb6700af16b405d4039806200e6000803981ba00e6199803983da00e624480398a4e00e629680399b6200e60458039839e00e66de8039848e00e62678039899200e62c480399afa00e626980399dfa00e65b380398cd200e67ef80398b9200e67e680398b9a00e673f80399b1600e66c980399b5a00e615580399c3200e601c805780ae02260bd8089819e02260bb808985e20226191808983ba022608180899c0e02263538089804e0226337808996ae022654a808984d2022672480899c26022670780899ee202263ec80898fb6022613a80898b0a02262bc80898ae6022619780898afa02262c180898b02022613b80898d52022676580898b3602262df808996e202261b08089851202260d28089847a022604480f396ca03ce15f8e1e81171734045c3e307e900e60e78039806200e601c808b89a6022e5b3808b8992022e267808b978e022e334808b8b92022e159808b811603ce44780f38b7e02ee10c80bb96e202ee55380bb95c202ee56e80bb830e02ee21580bb85d602ee05d80f3809e03ce02680f3807e03ce5b280f3847a03ce17d8454817710ac05dc0010177100c05dc13d0177112c05dc3fd0177178c05dc1a308f5022e2e6808b84aa022e5b885be80af172402bc01f00af0a9402bcaa700af2dc42df40398b9200e64fc8039952600e62a0803996e216fa018c5c9006300c401cc9f900732a4c01cc54100732dc42df403186b600c6018803983f200e62e68039869e00e644780398072015e5ae8057811616fa01cc2e5007303d401cc3dd007300e45b84031817600c62e480318b9a00c61ad8031869e00c6447803186b200c600080318062015e5ae805785ca015e07a805787ba015e5b88057858e015e0a080578aa2015e55380578786015e31d805786be015e53a805794e6015e52a805795ba015e0cd8057830e015e21580578252015e07980578fb2015a079c35501e71554079c51516ad015e12e8057858a015e0bc80578386015e0d8805783b2015e5ab8057821e12f2018c5cd00630d3c018c7cb0063091c018c1dd006300c402bc54b00af09ec0e340318b9200c6018805795ba015e553805796e216fa018c5bf00631724018c03100af173402bce7f00af000402bc0dd00af0ccc02bc1ed00af0d6402bcdbd00af14a402bc35b00af0d3c02bc7cb00af362c02bc05701e735f4079cd9301e736cc079c32d01e73864079c52d01e703cc07cce1f01f315d407cc34101f315f407cc1dd01f30c0407cc0bb01f3223c07cc7c301f3091c07ccf7101f306bc07cc1ab01f33f7c07ccfcd01f3339c07ccb7101f32a9c07cc54101f3057c07cc2f701f30b9407cce0701f3391c07cc7d701f31b7c07cc4b301f3384c07cc58301f303e4082c10d020b0c0c082c1a3020b15c4082c277020b0fdc082c23b020b0b14082c5f5020b04bc082c0cb020b04dc082c14b020b04ec082c6a9020b0cdc082c6a7020b17c4082c5e7020b0854082c361020b0124082cecb020b383c082c167020b3aec082c59b020b15b4082cb75020b0b64082c0a5020b04140b1c79502c71a5c0b1cee902c7368c0b1c11f02c73bd40b1c52f02c73bc40b1c30b02c70d740b1c31f02c70ca40b1c35302c7154c0b1c2bb02c73b4c0b1c8e11da1057e1ee815f845a057e163815f8586057e2ab82208063062c018c18700630684018c541006103ce2e480f38b9a03ce1a780f38f9603ce0ee80f3848e03ce00080f381e6057e0af81638856058e4bb816386da04f20afca9515b503ce2e480f381e6057e2df82da81e71734079c35b01e70d3c079c7cb01e70774079c00101e7091c079c42b01e704f4079c03f01e72d5c079c15f01e71374079c0c501e70b4c079c5c901e70924079caad01e70d6c079c00101e71734079c34f01e71f2c079c15f01e71374079c0c501e7091c079c1dd01e710ac079c13d01e70134079cb6501e706f4079c2d501e702ec079c88f01e706bc079c1ab01e71f5c079c5bf01e72dc4079c63b01e7058c079c58d01e71154079c2c701e72bec079c8d901e7097c079c3dd01e708ec079c83101e70b94079c2d701e703cc2fa415f8b92057e2e6815f86b6057e1a7815f8f96057e000815f848e057e0ee815f8856057e09e815f807e) (ReplayFast.packedGroup 6 0x39fc025cd8b00970dcc025c2a70097339c025c0ed00970ccc025cd7d0097364c025cdb300970c74025c64b009704dc025c31900973864025c52d00973924025c585009715f4025cb5d0097031c025c05f0097012c030c33700c31b8c030ce1500c315e4030c58300c309dc030c59f00c30bdc030c55100c3151c030c13500c32d94030c48900c33f7c030c01f00c3156c030cb6900c33f34030cf7100c316fc030cb7100c300ec030c6f700c30f74030ce2100c30594030c57100c30d84030ce0f00c31604030c56d00c31aa4030c57f00c30124030c69700c33b1c030c0830ca5014e5ae805382ea014e17b8053884a014e10d8053809a014e35f80538d46014e08580538286014e2a880538a8e014e1be80538122014e1648053862a014e1438053811e014e09880538cf2014e2328053848a196a022cfdf008b00cc022cd8b008b0dcc022c051008b0334022c18d008b339c022c64b008b02e4022c55b008b2da4022c5c9008b05d4022c2f7008b3f34022c5cd008b39fc022cf71008b0184022cb65008b1094022c04d008b1afc022cfb1008b16fc022c0e5008b2dc4022c86f008b0194022c025008b0594022c069008b091c022c1cf008b0114029c13d00a7014c03acdbd00eb391c03ace21015d01a62df806996e201a643780698b9a0bfa012c02507b901962e68065899e01962648065802a0bfa030c5cd00c339fc030c03300c3362c030c37300c30a9c030c05100c30334030c18d00c3339c030c0ed00c30ccc030cd7d00c3364c030cdb300c30c74030c64b00c304dc030c31900c33864030c52d00c30c04030c0cb00c30cdc030c06100cb3854032c57900cb0d04032c57d00cb3f7c032c05d00cb007c032c0b900cb156c032c0c700cb0314032cb6900cb1724032c17500cb3f34032cf7100cb06bc032c1ab00cb280c032c06500d316fc034cb7100d30d84034c03b00d30ed4034c6f700d301a403ace2100eb1a5c03ac57100eb0cfc03ac27700eb01d403fc16500ff13ec03fce0f00ff15b403fc33d00ff1aa403fcec700ff047c03fc04900ff3b2c03fcef700ff166c03fc6d300ff0b6403fc07f0177020c05dc31f01770ca405dce470177030405dc193017712c405d40c1860203060ff80c1814e03066de80c18516030629b80c1849e03060a280c185aa08c2053c1cf014d02ee05c80bb819a02ee2ad80bb96ce02ee77f80bb874202ee03980bb84e602ee1ed80bb81a602ee08a80bb806a0492041c3730107192c041c18d0107339c041c0cb01070cdc041c52f010702e4041c0cd0107156c041c0c701073dc4041c2f501070c2c041c5df010736f4041c1cf01070cac041c0a70107124c041c3a10107064c041c63101070f94041c3db010716ac041c4b10107020c232407f9b4a01fe6d1807f8b8201fe32b807f8f2a01fe3c6807f848201fe35f84c680eb280c03ac01f00eb0ed403ac17500eb0bdc03ac5cd00e901a65b88069940601a60ba806985ee01a66c580698b9a01a61da806980d201fe0b28075807a01d617f807587ba01d615e80758c8e01d6570807592ee01d61238075858e01d616a8075845a01d616180758bda01d61f8807583c201d61ea80758ffa01d604e8075915e01d607d83a480d32dc4034c6f700d33884034c13700d30c04034c0cb00d30cdc034c06100d3383c034c56d00d315fc034c0a500d30cc4034ce4700d336f4034c31f00d31224034c1cf00d30cac034c2f500d3177c034c53700d30f84034c45500d31244034c4d900d32a8c034c3b3075d00ee5b4803b940600ee028803b818e00ee062803b8b9200ee0ba803b835e00ee0d5803b8cd200ee269803b899e00ee264803b84a600ee04d803b888600ee01d80698a4601a65b38069896201a610e806984b201a64548069880601a60dc8069809e01a61ab823a80cb223c223405d84e201465b480518b9201460c6805189de01465b28051940601460ba805185ee0146028805d8212017600f805d803a017601e805d820e0176151805d84fe01764bb805d96ce0176269805d8186017607a805d80620176163805d96e201765ad805d888a0176187805d86760942028c18d00a313bc028cb6500a3280c028c42b007b007c56d4033804e00ce019803d819a00f627e803d85ee00f6299803d803e00f612b830680672da4019c18d0067009c019c7cb00670d0c019cb5b00671724019c033007b173401ec437007b00f4028c05d00a30bdc028c06500a32d94028c06900a302f4028c05100eb01fc03ac36908c901a60c680698f9601a61a1806996b601a602680d280cb0634032c02700cb1f2c032c34300cb2d6c032c5c900cb00cc032c5cd00cb10dc032c03d00cb1274032c20b00cb0144032c5ab00cb034c032c06500d30e24034c1b50531019600f8ae080a30634028c34300a32d6c028c05d00a30bdc028c5bf00a302f4028cb7100a301fc028c46500a318c4028c3a700a32cf4028cae100a32a5c1ee403d803e0302019ca0516d1009e5b48027804e00ce5b885be804f009c019cb670067134c019c2ef00672a5c019c03100672d6c019c5cd006710dc019c49d00672814019c7cb00670b8c019c28100671cf4019c17900672a54019ca9300670634019c86f00672d74019c2e50067030c019c551006700e4019c02500672d94019c61900671dfc019c1550067)))) (q (q (q (ReplayFast.packedGroup 6 0x1f65b4807d8c5201f659e807d8f96034203acb5f00eb01b403acb6f00eb01f403ac01700eb2d5c03ac07500ff2d9c03fc3fb00ff09ac03fcb5d00ff2da403fc03100ff0b9403fcb5b00ff030c03fc551007101f65af807d81662da203ac00116bd01b6505806d884a2d92034cb5b00d302fc034c1ad0285019e050836080cb15c4032c57300cb387c032ce0f00cb192c032c1370d4d00ae5af802b8bee00ae1b2802b903a00ae0d5802a80c72d6c031c0df00c70c5c14e405d8196017202fc22716e1014e2cd80538b3e014e1708ec8808b091c022cb5f066900ee2aa81b2806b0b7c084401d90de014a006c00d16d100660558b5c802f00cc5b740118642004619980119afa004609b80119b2600466d98011825e004618c8362801b005c006cb65001b017c006c035001b0384006c011001b003400cc0e30033036400ccb5b0033019400cc2f10033280c00cc46300332dbc00cc013003300c400cc1c50033001400cc239003301b400cc0630033006400ec179003b007401dc03b0089019654b8065806a0196070806596b601960188b6e80c300c45b74035800200d601a806180c20196062811280c30184032c03500cb005c032c06516c900ee123803a80cb280c032cb6f00cb0004032c10b00cb09ac018406180be01860008061806a018600b806196ca0186501806196b601860ca806182160186215806195ba01861c480618536018614c8061893a0186029806188060186140866e808b280c022c5cd008b17cc022c0450061017e2e48b6e809f0b1c1ef403d8992026200bc425002f000400bc017007b086c01ec2eb007b2d6c01ecb69007b1f2c01eca05007b2dbc01ec5cd007b172401ec031007b01142fb40379eca00de2208f6280531014014c1a516e1005e01b801785d6005e10d8017802e00a65ad8029898a00a60e580298a9600a65b4802996de00a600e8029880600a61e38030803b014c00ec0450061004e00e801396d2004e0008013802600a6014803d96ae00f6063803d803e00f60c085a280270bdc009c5cd002705d4009c013007b2d5c01ec0c7007b0ac401ec5f3007b111401ecb710b7d004e1e8801380c2004e5b4801385ee004e0ba80138062004e5ad8013802600f60e7803d8f9600f601e804f96ca013e04b804f81620f7201ecb69007b05d401ec2f7007b069c01ec031007b004c01ec1cf007b08b401ec04f007b1f2c01ec2190079013e5ae804f83ca013a01ec2cf007b0c2401ec067007b045c01ec1d5007b048401ec3af0079013e5ad804f96ba013e125805e802705d4009c30900272da4009c4d30027133c009c4c90027026c009cb67002700c4009c06700272d6c009c4b100270194009c24700271814009c4030027109c009cb650027013c009c03f002724cc009c8a90027067400940658b9a0d9202ac0550545017e17b805f8b9a017e158805f818e017e5ab805f8052017e2f9805f859e017e5ad805f80ca017e04b805f96ca017e00f805f85ee017e158805f818a017e063805f96ae017e014805f834e017e08b805f819a017e5ae805f893a017e040805f80be01a6356806987121992032c2f700cb0ac4032c0c700cb2d5c032c02900cb1734032c36500cb1f2c5b440618b9a0d9202ec3370095014e2fb80538b9a2dba028c5cd00a311c4028cb710b7d012e09b804b854e012e190804b8666012e6be804b9b26012e6d9804b8632012e709804b8ae2012e097804b8d52012e353804b9c1e012e2b6804b814a012e34b804b9d8e012e18e804b9c2e012e2ba804b867e012e13b804b8092012e007804b8682012e2be804b9d96012e2cd804b85b2012e5ae804b9c92012e07b804b8912012e0548350807700cc01dc2190075011654b80458c4e06ea01dc5c9007700c401dca970077150401dcb710b7d00a62e48029806600a65b4802982ea00a6014803b96b600ee1a1803b848e00ee10c803b83d600c2014c04500533924014cb5d00533f7c014c03300530174014c01f00530634014cce70053362c014c64b00530dcc014c13700530144014c0b900530334014c0c500532da4014c5c900530bdc014cfcd00531734014ce7f0053014c014cb6500533b44014ca030053012c014c3db0053099c014c5bf00532dc4014c03b00531bdc014ce210053011c014c0cb00530cdc014c6e300530184014c54700530f74014c1650053383c014c361005315b4014c69f005101861f28061831a018606980618b56018600f806182ea018617b80618b9a0186083806195c201865b380618712018603e80618d5a0186157806182ae13da023ccff008f054c023c16d028900a6724802986e600a61538029819a00a60c6802999ce00a60768029866600a66be80299b2600a66d98029863a00a63258029826e00a618c80299c3200a671080298aea00a62c1802984ee00a670980298ae200a62c080298d5200a602480298a5a00a62c280298afa00a62cf802981a600a60238029806a00a62d5802987b600a65ae8029891200a605c80298ab600a67b880299d8e00a608f80298da600a60938029865200a675d80299d7200a618f802986fe00a60438029810600a635680298052018667f806199fa018618b806182662dca025c18d009700cc025c5c900970144025c0cd009702e4025c05d00970114025c05300973b44025c5cd0097) (ReplayFast.packedGroup 6 0x13e70b804f801e013e045804f9b66013e196804f9c26013e2bc804f8682013e2be804f8912013e6d6804f8d4e013e707804f8ae6013e19f804f84ee013e029804f85ca013e028804f835e013e0d5804f8032013e5b3804f9ee2013e768804f96ca013e7e6804f89a6013e77f804f82fe013e0b4804f8052013e54b804f809e01d61ef8075806201d67ef80759c4201d61b08075825e01d62b680758d5201d603a80879c92021e00e80878586021e1fd8087848e021e1148087845a021e6c58087819e021e1b9808780f6021e38080a080eb012403ac2d900eb2dc403ac00100eb339c03ac17f00eb05a403ac02900eb080c03ac57f00eb081c03ac69700eb3aec03aceb900eb09cc03ac8d100eb3ba403acee700eb076403ac90500eb0ee403ac53500eb186c255405196de014600c805196ce01467b88051810a014603c805196be014600980519c0e014600080519cfe01467e6805189a601466de805182fe01460b480518052014610180518596014603a805186ca01462f9805182c201465b480518f9601463e78051810e0146172805189120146055805188da0146178805187be014602880939fbe024e23e8093864e024e7248093864a0d82043c079010f2dbc043cb5d010f11c4043cb710b7d01ee09585f880f32dbc2e6407580f601d603c807585ce01d2042cb6f010b1734042cb5f010b073c042c085010f2dbc223408596ba0216042808785ca2dba042c087010b2d5c042cb6f010b0214049cb5f012705e4049c74301270064049cb670127004c049c4d301270d34049c14d01270204049c5bf01272d94049c02516e1021e042808784b6021e0028087807e02da042cb6f0b9901d603a80d680332dbc00cc019010b1724042c5bf010b3f34042c3611fbd020e1b08fde80fb132415a4019810600665b780198b9a00665af801980260066703801980fa006626980199cfe0066002801996d200667b880198b7e006600c80858066021610180858b2e0216199808599ce021632580858196021614980858036021604580859b66021618e80859c2e021629680859c9202162c280858afa02165ae80858556021670980858af202162c1808584ee02160298085891202166d6808596e202160b5808582fe0216127808582d202160148085800a02166c5808586e6021601c8085866e02165ab80858dc602162978085812602167078085810e02162b980859b7a02162c080858616021635480858a62021602480858afe021634b80859d8e0216369808581ee0216710808590ee021655381b6803316fc00ccb7100332d7c00cc2350033021400cc01d00332d5c00cc2470031020e000808396be020e2e68b6e803305ac00cc17f0033093c00cc005003305a400cc177003300e400cc20d0033063400cc31100330be400cc07b003101f65b7807d80fa020e5b885be80fb01f4041c08316dd02160b5808582fe021612780858256024a041cb5f0b9901f65b7807d8b9a01f673f807d80fa020e7038083810a020e10180838b2e020e199808396d2020e000808399ce020e32580838196020e14980838036020e29480839c2e020e00780838116020e6d98083865a020e70980838af2020e1a080838afa020e1b98083800a020e01980839b16020e0328083867e020e13b808380a6020e09b808382d6020e0bf8083849e020e0b480838052020e7b880838072020e107808396ae020e7108083875a020e0bc80838126020e43b80838cfa020e0f4808383be020e22a84d480671734019c0b3006700cc041409383fe024e0bc823080fb004c03ec07d16bd022e6ca808b86e60cda042c16b010b05fc042c24f010b0014042cdbd010b0804042c08501170c44045c087011708c4045c179011700e45ab40878256021e5ae808782d2021e0b580878672021e100808782fe021e12780878622021e002808796de021e2e6808785ca021e5ae8087839e021e1008087810e022e13e808b96d2022e0a4808b9476022e01c808b96ae022e3a1808b895e022e22482d0810f073c17e408596be02b2041c03916ad02062e6808184fa0206000808199ce02067ef8081839e02067b88081952a020654980819cfe02061a280818b92020600f8081801e020654b80818102020e2df8083888e020e5b480839da2020e045808396e2020e1b0808396ba020e72480839406020e129808396b6020e71080838372020e244808385ca020e2bd80838c96020e0a98083810a020e027808387be020e2be80838196020e2a880838526020e00d80838a4e020e70b80838aea020e2c1808384ee020e02980838002020e325808399ce020e042808382a6020e06580838526020e00d80839b62020e05380839dfe020e5b8808396d2020e2e680839cfe020e0098083839e020e1b980838072020e19b808396ae020e6ca808382f2020e019808383e2020e3a18083902a020e6c58083890a020e0ae8083825a020e22a808387c2020e01480838476020e248808386f6020e55180839dd2020e0ec84c281032dbc040cb6901031734040cb5f0103073c040c44701032d74040c2e5010316fc040cb710103094c012407f812a01fe049807f86460d2a00fc01f1c0d01f65b785cc80eb075408b406d96de01b62e6806d885601b6214806d80da01d65b7807580ea01f65af807d8b7e01f656e807d96e2)) (q (ReplayFast.packedGroup 6 0x362c003c181000f0af4003cdbd000f3dc4003c247000f3f34003ce07000f00d4003cce7000f2d6c003ce21000f0014003c373000f192c003c01b000f1454003c05f000f0274003c4a5000f016c003c037000f16fc003c007002b0a1400ac01500871704021c0af010500be5b7802f8b9a00be2e4802f802600be17f802f8f9600be000802f807e00be178802f9b1600be0c0802f857a00be6de802f9ee200be123802f9f9a00be703802f806a00be673802f801a00be318802f94ea00be03d802f96b600be710802f86e600be325802f803600be28a802f82e600be0e8802f813a00be239802f902200be02d802f806e00be2df802f831e00be141802f850e00be281802f88ca00be0178043811a010e04780438882010e021807f895601fe499807f90b201fe428807f9c8e01fe6d2807f9fbe01fe057836080f72dbc03dc5c900f7173403dc2ff00f729ec03dc63100f7060403dc54100f711a45b8405996de01662e6805985fe01663e5805985e201661238059843201665b78059802601662e480598b9a016617f8059848e01663e5805985e2016602c807b80be01ee5ad807b8a8201ee5b885be80bf2dbc02fc01b00bf086402fc13f00bf16fc02f405996de01662e6805985fe01661238059857a0166172805980fa01663e58059807e01661788059800e016602c807b83522d6a02ccb6f00b3173402cc01300b30bfc02cc24700b30af402cc2e500b301f402cc7cb00b3016403dc5e100f7027c03dc0e700e101665b780598b9a0166009805985fe01661238059857a01662f98059838601660d8805980f6016602c881280f7082403dc48100f7134c0c240798cd201e60fd8079821e2d9a03acb6f00eb05e403acb5700eb031403ac5c900eb000403acb7100eb145c03ac6f700eb10ac03acb6500eb0104084407196d201c65b780718b9201c63078071802601c62e68071902201c609f80718bc201c60d080718fb601c60fd807196ba01c6038807596e201d628b8075954e01d637f807590ee01d61f180758a8201d62d6807584f201d6123807586be01d6539807594f601d61248075846601d62d78075833601d6127807588f601d60c1807585d201d6493807589a601d614b80c280e32dbc2df405996d201660098059830201663fc81b280a32da4028c21900a3033c028c17b00a3152c028ca0300a32d94028c3a900a309ec028c9f900a327b4028c69900a32054028c24900a31f5c028c00903dd006e189801b800a006e0e3801b80360ada027c5c916dd00ee27f8b68806b39fc2e6402196ca008676881468037152c151401996de00662e6801996be00660e78446800b2dbc002c5c9000b0064002cb67000b2dbc002c4d3000b001400dc07900372d7c00dc00d0037004c00dc0010037006c010c03b00431094010c3cd0043039c010c19f00432d5c010c02700430134010c0730043042c010c143004300d4010c5ab004301fc010c3490043048c010c14f00430eec010c021009f0164027c519009f08fc027c2bf009f0744027c0d5009f084c027c3df05e100ee042803b96de00ee03c803b96be00ee00d803b96d200ee165803b8be600ee366803b893a00ee026803b857e00ee04a803b807a00ee238803b96e216fa00dcb6900372dbc00dcf710037021400dc07900372d7c00dc0130037381c00dcdbd0037080c00dc59700370ccc00dc0010037192c00dcce70037032c00dc2930037006c01dc08b007736cc01dc32d0077384c01dce7f00773f3401dc17f007705a401dc0290077001401dc16b007700ec027cb5d009f04ac027c04f00a32dc4028c01d00a321bc028cafb00a30434028c7cb00a30c6c028c7df00a33884028c03900a315c4028c12f00a32d5c028c6a900a305c4028c15900a307d4028c02300a33f7c1b0404f96de16fa01dc47d007701e401dce7f00772dbc01dc08500772d7c01dc0130077381c01dcdbd0077080c01dc59700770ccc01dc0010077192c01dcce70077032c01dc2930077006c01dc5290077385c01dc08b007736cc01dc32d0077384c01dc5790077122401dcdad00771a9c01dce0f007715cc01dc33f007709dc01dcb650077280c01dc05100772dc401dc04f0077191c01dc1db0077150401dce21007704bc01dc56d00771aa401dc0710077392401dc57f00771a5c01dc07500773ba401dcee70077240c01dc00100772dbc01dc0130077001401dc515007700ec5ab4075803201d677f807596de01d603c807596be01d600080759cfe01d60428075802601d670380759b7a01d610180758b2e01d619980758c9601d66738075819601d61498075803601d629480759c2e01d60078075811601d66d98075865a01d670980758af201d61a080758afa01d602980759ee201d67e6807582fe01d60b48075805201d6139807586c23f7a038cb7100e301e4038cb5f00e3191c038c08500e32dbc038c2e500e3004c038c01900e32d9c038c4d300e30074038c86f00e32bec038c24700e3043c038cb5700e30bc4038c2eb00e301c403ac17100eb089403ac4f700eb01ec03ac27500eb115403ac1e700eb06fc03ac1d300eb05442e1404f96e2013e03c804f9cfe013e5b7804f810a013e5af804f8026013e703804f9b7a013e101804f8b2e013e199804f8002013e325804f99ce013e065804f8526013e00d804f8a52) (ReplayFast.packedGroup 6 0x563258015888e0056724801596e20056710801585ca005624480159ee2005673f80158596005600f801599ce00561758015802a006e39a801b8e72006e6de801b96ae006e28a801b80b6006e01b801b817a006e057801b84a60f7200ac263002b001400acb6f002b0b9400ac007002b2a5400aca97002b097400ac7e5002b08ec00ac1b9002b2d9400ac6bf002b140c0124009800e002654b8009848e0026121800985fe0026030800996b60026000800996de0026223800980da0026019800983820026398800985d6002602d8009821600262578088800f0004003cb6f000f004c003c5c9000f001c004c009002b2dc400ac877002b2d6c00ac0150037223c00dcb690037060400dc01b005b0ab4016ca05005b2d5c016cae1005b2cf4016c4d7005b0e9c016c0d1005b18c4016c465005b169c01c401b96de006e00a801b8026006e00d802d96d200b6000802d830200b62e4802d801200b65b8802d8c8e00b67b8802d800e00b6447802d99ce00b643b802d96b600b6325802d864200b6199802d806a00b6703802d801e00b6710802d90de00b6724802d8af600b62be802d96ba00b6244802d893a00b67e6802d801a00b66c5802d85e200b61b9802d848a00b611f802d893200b6175802d8a4e00b6408802d827e00b670b802d850200b62ba802d80d200b62c1802d84ee00b6029802d805600b6570802d967a00b65a0802d81a200b6271802d9eca00b65b3802d9dfe00b6248802d873a00b67ef802d9b7a019a015c0b500572d6c015cb5d00570b94015c54b0057280c015c27b00570f9c015cb650057042c015c1890057065c015c28f005712c4015c503005703bc015c5ab005700b4015c09100571194015c1e300570f2c14f401b96de006e2e4801b8012006e5b8801b8026006e5b4801b8c8e006e00a801b9ee2006e003801b911e006e000801b99ce006e43b801b96b6006e325801b8642006e199801b806a006e703801b801e006e710801b90de006e724801b8af6006e2be801b96ba006e244801b893a006e7e6801b8b9a006e006801b805e006e6c5801b85e2006e1b9801b8932006e00d802b843200ae293802b902200ae09f802b95c200ae151802b9c2e00ae140802b805601061c48041968201062ba804181a20106271804188a2010603180419eca01062c1804196ce010677f8041892201060c7804184ee010603980419fbe01066de8041873a01060298066805f2dbc017c013005f0054017cb69005f1724017c009005f2dc4017c007005f223c017c86f005f2d74017c877005f2d6c017c005005f0ab4017ca05005f2d5c017cae1005f0a8c017cb3d005f0adc017c4d7005f0bb4017c80b005f0614017c11116cd00565b78015800e0056004801596e20056437801596ba0056172801590ee00565ad8015800a00562e480158b9a0056165801584fa005600a802f82f200be15b802f96ae00be151802f954a00be03e802f8a9600be332802f96ca00be020802f80aa1c0a00acb6f002b173400ac013002b09f400ac2cb002b001c00ac009002b2dc400ac86f002b2d7400ac2e5002b172400ac811002b202c00ac17b002b2da400ac0b3002b086400acadb002b0acc00ac2a304c100265b785be800f2da4003cb6f000f004c003c5cd000f1724003c2ff000f091c003c2bd000f0034003c2f1000f001c004cb57001305e4004c13f001305c4004c009002b183c00ac5e1002b068400ac249002b2d7400ac015005f2dc4017c21f005f1bdc017cb65005f01c4017cb67005f134c017c073005f18dc017c19f005f01ac017c1d708a500565b785be80132dbc004c5bf00132dbc004c03500133884004c0130013381c004c5cd00131724004c2ff00131f2c004cd8b00132d6c004c37300130a9c004c0010013339c004c2bd001336f4004c64b00130044004c6a9001304dc004c6a70013383c004c56d00130294004c6970013047c004c5290013385c004c57500130c84004c333001335f4004cd93001336cc004c32d0013384c004c57100130cfc004c27700130124004cef70013003c004c341001315f4004c05300130b64004c24700130bc4004c21900132b84004c2a300130014004c00700132d5c004c179001304fc004c17100132044004c5f300133dc4004cfcd00132dc4004caa300130924004c009002b025c00acb65002b3b4400ac285002b011c00ac7e1002b14dc00acb5d002b392400ac0f1002b122400ac0f7002b09b400ac353002b3bcc00ac35d002b0aec00ac3611fbd001e5b780078026001e2e680078b92001e17f80078f96001e17880079b16001e00080078302001e15e80079b7a001e7b88007848e001e7e680079c0e001e01a800799ce001e003801594ee00565708015802a00be5ad802f9c4200be1b9802f8c9600be00d802f8a2a00be153802f864200be008802f836600be09f802f826a00be01b802f8b7e00be199802f8d5200be102802f819600be5b8802f9afa00be551802f80f200be172802f9fbe00be0118360802b2dbc00ac5c9002b173400ac2ff002b001c00aca77002b150400acb7108f9001e5b780078026001e017800780b2001e5ae8007800e00562f0801580ea16fa003c02f000f0164003ce47000f2d74003cb6f000f1734003c5c9000f004c003c2ff000f1f2c003c001000f00fc003c2f1000f))) (q (q (ReplayFast.packedGroup 6 0xdcc001c0cb0007101c001cd7d00070cdc001c08b000714a4001cdb3000707dc001ce170007384c001c57900070d04001c57d0007008c001cb7100070d1c001c501000721bc001c1b900071494001c62900070b54001c23b00070adc001cd8b0007000c008c7e10023015c008c06500230d84008c66f0023383c008c33f002309dc008c05300230084008ce210023004400dc56d0037006c012c6a9004b0294012c037004b0124012c697004b00e4012c3e5004b0b64012c11f004b2d5c012c537004b0094014cef700530b4c014c191005303a4014c11b00530c2c014c6a100530c7c014c0290057391c015c07700570ca4015c24900570d4c015c69b023100a65ab802996de00a61728029856600a61c68029915200a65b38029818600a616184f68043001c010ca970061006e6c5801b8002006e1b9801b8c96006e003801b9526006e01a801b803e006e673801b8022006e2b6801b8042006e354801b814a006e01f801b8072006e0b9801b8d2e006e04e801b81d6006e00d80298a0600a617283de80472dbc2df40219f62008611b802196ae00866c58021802200862b680218d52008605280218092008634b802185b200867638021823e008600d80218da6008677b8021891200860e480218ce6131a00ec021003b1f2c00ec01d00472dc4217402196de00862e68021845e00867ef8021809e00867e68021801600867b8802180120086011802196e200861b08021804200a60008029884a00a60268029821600a61758029800e00a600f8029803200a66de8029860200a62cb8029866600a66c58029893200a629480299c2e00a654a8029806a00a60d78029835600a60078029952e00a667380298c9600a615f802986e600a60748029819600a62e08029899200a607e8029826e00a619b8029806200a635380298a5e00a671080299c1e00a618580298aea00a600880298ada00a618f8029868200a619f80298d5200a619880298afa00a613b8029809200a634b802980a600a67638029804a00a63698029865200a6723802985ca1be2012cf63004b3d94012c037004b00a4012c9b7004b1454012c121004b1f842e8402396de16fa010c00700432a5c010c03116b5002e004800b80160086502802180a200860058021940600865b780218b9a00862f98021893a008613e8021801200865b280218042008a005cb6f00171734005c5f30017002c012c86f004b2dc42df400b96de002e2e6800b8be6002e24e800b84fa002e027800b9ee2002e004800b8042002e0058025804600965b28025837200962df8b7080471734011c6cd0047001c011ca9700470b04011c03116b5002e5b7800b8b9a002e366800b800e002e54b800b8016008e160802380622d6a010c0950079002e003800b952a002e0a9800b96ba002e244800b9c92002e6de800b96de002e2e6800b8d9a002e6c5800b806a002e7ef800b809e002e7e6800b803e002e54b800b8002002e673800b96ca002e768800b8016008601880218b7e00865ad80219c4200865b8802186c2008600280218c9600861b980218196008609b8021866e008600a800d8c86012a005c00700172dbc005c5cd00171b34005c36500171f3c005c7c300172a5c005c031001705dc005cb5d00172dbc005c2e5001707cc005c001001700fc005ced100172d94005c00700172a54005c15300171224005ce49001736f4005cd8b001700d4005cfdf0017013c005cfcd0017007c005cce700170034005cb5b00170014005c64b00170dcc005c36700170adc005c23b001707f4005c2b300170744005c06f00173bf4005c1170017063c005c2dd001704e4005c16f0017193c005c36100171474005401b9b16006e1b9801b854e006e294801b9c2e006e007801b8aea006e1a0801b8afa006e029801b823e006e01080228013013c0044015864200561998015880e005629380159c2e00562ba80158b06005613b80159b62005618c80159c2600562b880158b02005635480158092005677a8015801e00562bd80158afa0056029801585b2005635380159c1e00562b680158afe005634b8015823e00560ad80159de200560be80158a6e00561ae801582a600561368015860a005676c82ba8013090c004c24700130004004c009002b280c00acb65002b109400acbb9002b091400ac27b002b011400ac007002b2a5c00acb6f002b018400ac447002b2d6c00ac3e7002b042c00ac143002b0a0c0154009848e0026004801596ba00562238b6e80133f34004c2430013091c004cf71001339fc004c0070013007c004ca9700130004004cce700132a4c004ca9500132dbc004cfdf00130184004c5bf0013111c004c2e500130d84004cb5b00133884004cb710013192c004c37300130054004c0090037115400dc4d70037034400dc3df00373bfc00dc551003700e400dc0330037362c00dc01b004b2d94012ced1004b06e4012c081004b054c012cdbd00b9006e172801b800e006e54b8024802b090c00acb6f002b16fc00acb71002b091c00ac007002b2a5c00ac2ff002b018400ac42b002b109400ac52b002b2d9400ac11d002b094c00ac3e5002b02f41ef4009848600265b780098b7e00267e68009800e00267ef800986c2002600480159b1600565dc8015952e0056123801585fe0056030801596b60056000801586e6) (ReplayFast.packedGroup 4 0x36008800d8a9e0036160800d8e0600365b2800d9da200362a5800d810200360dc800d9b7a00360a9800d802a0036065800d866e0032008c00700232a5c008c00300232d74008cb6f002316fc008cb710023002c008c00f00232d5c008c017002305e4008c00500230b94008ca9500232a4c008c04f00230024008c3df0023030c008c66900231324008c4cf0023028c008cb6700230b04008c4b10023152c008cb6500230744008c1b9002300ec008c4150cdd003e5b7800f8006003e5ae800f85ca003e004800f800e003e000800f801e00460bb8011807200460b98011813a00462a880118a060f7a007cb6f001f000c007cb5d001f0b94007c5cd001f001c007ca97001f0004007c7cb001f2814007c06d001f10dc007c109001f003c008c0c90023004400ccb71003300cc00cc473003302f400cc0890033030c00cc4af003304445b3401196de16fa007c0c5001f00fc084400396de000e0038003952e000e001800f80622d6a001c01d00072d94001ca0300073b44001c3010007165c001c33300072dbc001c019000736f4001c5cd000708bc001c00700072a54001ca93000700d4001cfdf0007013c001cfcd0007002c001c1af000706ac001cf7100070024001c01f0007003c001ca9700070004001cce700070014001c64b0007)) (q (ReplayFast.packedGroup 3 0x2dbc006ca95001b00d4006cfdf001b013c006cfcd001b3dc4006c01f001b2a5c006cce7001b362c006c373001b0134006c03f001b04dc006cb65001b3b44006c081001b36f4006c6a7001b383c006c031001b16fc006ce21001b2dc4006c361001b15b4006c1b9001b0054006c57f001b08ec006c697001b190c054400996de00260058009801e00265ab8009802e00266c5800980020026325800999ce00261b98009826e00260028009800600265ae8009891200267248009800e002654a8009806a00267ef8009809e00267e680099ee20026004800d803e003654b800d806200362df800d9c4200365b8800d86c2) (ReplayFast.packedGroup 2 0xb6f00031734000cb5f00032da4000c00700032a5c000cb6f00030004001c03116b500065b78001802600060058001801200060008003804e000e01f8b5680030004001c009000709ec001c64b00070014001c003001b2d74006c489001b3924006c007001b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x11200000100000000112000000000000200010002100000000100220102000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11200000100000000112000000000000200010002100000000100220102000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x11200000100000000112000000000000200010002100000000100220102000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 32, 41, 45, 56, 92, 97, 112, 129, 181, 184, 188, 224, 249, 252, 256] 0x11200000100000000112000000000000200010002100000000100220102000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 46 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
