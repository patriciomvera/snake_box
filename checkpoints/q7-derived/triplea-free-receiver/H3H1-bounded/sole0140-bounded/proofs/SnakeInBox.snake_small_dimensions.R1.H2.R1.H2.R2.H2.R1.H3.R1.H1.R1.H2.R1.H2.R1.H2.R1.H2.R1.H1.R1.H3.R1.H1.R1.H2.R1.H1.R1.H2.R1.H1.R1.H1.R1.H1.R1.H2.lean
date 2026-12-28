import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1c619c31823) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16a2644a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x7f07e)) (.fork (leaf 0x1da2b45588d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b42682d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023e46c879)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x400708de1b836050060)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x14226444819) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1322540c815)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1e2384688cd)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15626c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x119882)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x2023045c841)) (.fork (leaf 0xde19c31847) (leaf 0x11e80c))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e23b468871)) (.fork (leaf 0x16e27c4c897) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1c23644c859)) (.fork (leaf 0x1f21e434859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce12423807) (leaf 0x9a11406805)) (.fork (leaf 0x1622bc5588f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1c43782f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1161fb)) (.fork (leaf 0x1822844e899) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ea394718a5)) (.fork (leaf 0x12e23c44887) (leaf 0x131832))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2023e4608b9)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19231c43847)) (.fork (leaf 0xde1ac3182b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1151df)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ea2d459895) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1ea1f43a835) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x42004)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e27c4780f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb65652c8)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x2023045f8b1)) (.fork (leaf 0xea19431825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23bc74871)) (.fork (leaf 0x1aa2644a885) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21dc3a869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2a04c02803)) (.fork (leaf 0x15a2944682d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1c43786b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ce38c51863)) (.fork (leaf 0x14621441803) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1ee2e45b897) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ca35462885)) (.fork (leaf 0xf21a424829) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a26c4981b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1141b3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1b635469853)) (.fork (leaf 0xfa1e43a855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a29442825) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15a2744888d) (leaf 0x10be10266))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11a804)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21a433829) (leaf 0xc458123c))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x16e25c43817) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xda1341680d)) (.fork (leaf 0x1822c456891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21bc36851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c629c528a3) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de39c718a7)) (.fork (leaf 0x13224444885) (leaf 0x107607262))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023c4708d1)) (leaf 0x1f23045c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1b43582d) (leaf 0xd259d244))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23746c8d1)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ea2e45a835) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21dc33857) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xc3)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23b45686d)) (.fork (leaf 0x1a625c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb8d6a2d2)) (leaf 0x1822fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 2 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xd219431845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23bc768b1)) (.fork (leaf 0x13a2644a885) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1c23646b899)) (.fork (leaf 0x101177) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1da334658c5)) (.fork (leaf 0xda1942682d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ce39471863)) (.fork (leaf 0x12622c42883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1722dc4c897)) (.fork (leaf 0x1722dc598a7) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e438869) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x108133) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e2744d893) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0x102a03) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xba13425845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1c234464851)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16a2b452885) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a464869)) (.fork (leaf 0x19a23445885) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb1d5c2b6)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x20230450841)) (.fork (leaf 0xce18c23827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23a468871)) (.fork (leaf 0x16e25c49817) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1322240c809)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x19e32c6388f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1c22844e821) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239c718c7)) (.fork (leaf 0x14e25c47887) (leaf 0x105603404))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1c2364688c9)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfa1c43686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc74879)) (.fork (leaf 0x1422744d895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1c237c6e8a1)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1e43b867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x5b036)) (.fork (leaf 0x1d62b45588b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1a626c4a893) (leaf 0x10f617268))) (.fork (.fork (leaf 0x10215d) (leaf 0xb7567236)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 2 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822e4588a1)) (.fork (leaf 0xee1a433863) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23b4748d1)) (.fork (leaf 0x13a25442815) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c236464899)) (.fork (leaf 0x1f21e43b859) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x107145) (leaf 0x9211404805)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1c437867) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3105209411021441004) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ae32463887)) (.fork (leaf 0xda1ac3184b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1b62744d81b) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xa213424845)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1b634c49853)) (.fork (leaf 0xf21d42a835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e4788e1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19a2b446885) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb45612c0)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 1 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21c434865) (leaf 0xc6585308))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23d45a875)) (.fork (leaf 0x13225c4a819) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1e2384688cf)) (.fork (leaf 0x1e21c437851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19222442809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215424819) (leaf 0x2023e4788e9)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43282d) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23d46c879)) (.fork (leaf 0x1422744a81d) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c2364688a1)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x13a25446885)) (.fork (leaf 0x1ea2d44a835) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc33857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x73)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a62cc49883) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11c808)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x118a2f)) (.fork (leaf 0xda1a432863) (leaf 0xbc571238))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1c23646b8c9)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x129822))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x19a32c4584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23645c879)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x400708de1b836068060)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1422744c895)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1ca32462885)) (.fork (leaf 0xf21c434849) (leaf 0x120890))) (.fork (.fork (leaf 0x101133) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1b226444819) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746a89d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x13225c0c817)) (.fork (leaf 0x1762d459833) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e2384688c9)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15a29451885) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1f23c4748c9)) (.fork (leaf 0x13a23445885) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1822c450841)) (.fork (leaf 0xee19c31847) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c474871)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f236464859)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x11e21c07807)) (.fork (leaf 0x1de2c45788f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1de1fc3786b) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1c23045089d) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1de3a4738e3)) (.fork (leaf 0x12e23c43883) (leaf 0x104e02262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023fc608bf)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1d232462849)) (.fork (leaf 0xd618c2582b) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1ea2d459835) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba35469895)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x5602c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x340580a012223044010) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11b806)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1822fc50841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23bc58871)) (.fork (leaf 0x16a2744a885) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f21e43b875) (leaf 0x12a824))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x3205404805)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1a23344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3105209411822042804) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2dc59837) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1b435863) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec3685d) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1722d4598a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c69853)) (.fork (leaf 0x1ea1f43c875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc788c1)) (.fork (leaf 0x16e29c51827) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19a27446885) (leaf 0x10c611420))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb3d60234)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 1 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422644b895) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc34851) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c62cc528a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19226444885) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1c237c6e8db)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1c436865) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2023846e8d1)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe214424811) (leaf 0xf21d434865)) (.fork (leaf 0x16a2944a835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c69897)) (.fork (leaf 0xf21dc2b837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x6604c)) (.fork (leaf 0x1622b4558a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1da3945686d)) (.fork (leaf 0x1a626c49883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xb9d6c2d6)) (leaf 0x1fe3045f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(prev h 2 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1822fc5c841)) (.fork (leaf 0xea1b432863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1aa2744c895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646b899)) (.fork (leaf 0x108177) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1da2c45688d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3346588d)) (.fork (leaf 0x1da1f43684d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1ca38c51863)) (.fork (leaf 0x14624c42883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1c236450899)) (.fork (leaf 0x17e2e45b837) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1ca33462885)) (.fork (leaf 0x1d21c434849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a26c4988b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3846f8db)) (.fork (leaf 0x104a07) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1c628c31823)) (.fork (leaf 0x1762dc59833) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e238468851)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16a2b452825) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1181e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x133836))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x400608be1702c050040)) (.fork (leaf 0xf21c434867) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023c458871)) (.fork (leaf 0x16e27c4b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19216428849) (leaf 0x11e22c0780b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1de33c6588f)) (.fork (leaf 0x10a16f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1c230450891) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19222443885) (leaf 0x106605262))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1c2374688cd)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21b43582d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23dc6c879)) (.fork (leaf 0x13a26c4a88d) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xfe1ec3785f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1e43b837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x60040)) (.fork (leaf 0x1762ac5182b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a62cc4a893) (leaf 0x110619268))) (.fork (.fork (leaf 0x10c15d) (leaf 0xb8569236)) (leaf 0x1822fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1822e458841)) (.fork (leaf 0xd219c31827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23b474871)) (.fork (leaf 0x1aa2d44a885) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23846c899)) (.fork (leaf 0x1f21e43a869) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x3a05406805)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1c437867) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1822844f89d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1da394718a5)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1ce32463887)) (.fork (leaf 0xf61bc35863) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17626c4981b) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3846f85f)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe21a428849)) (.fork (leaf 0x16a2cc52895) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1d432835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e4708c1)) (.fork (leaf 0x1762b4558a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb55632c4)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x19a32462885)) (.fork (leaf 0xe21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1660dc19813) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1422644a819) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1a624c29813)) (.fork (leaf 0x16e2d459893) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e21c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1c62cc558a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13623c4688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf216424819) (leaf 0x2023fc7c8f7)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1c43682d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ba2744a88d) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x400708de1b034050060)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x107151) (leaf 0x19a31446885)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x7c078)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13a2644a893) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xbad6e238)) (leaf 0x1fe2fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 89] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 3 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1171bf)) (.fork (leaf 0x1c61ac31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13a25449885) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee19c2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca12422805) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1d63346584b)) (.fork (leaf 0x1da1c43682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023e45c879)) (.fork (leaf 0x1ba2744681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1aa32462885)) (.fork (leaf 0xd219424829) (leaf 0x120810))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1b22844c819) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1c234466851)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1962ac4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xb0559232)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 0 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x202304588a1)) (.fork (leaf 0xde19c31827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23b458871)) (.fork (leaf 0x16e2644b887) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f236464899)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x6a0940a805)) (.fork (leaf 0x17e2c45788f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1fc3886f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1c22844e899) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18e23c44887) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d2344648c5)) (.fork (leaf 0xf61ac3182b) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e47b879)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x116a2b)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe21b42884d)) (.fork (leaf 0x16a2cc4a835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xea1942a835) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x4e01c)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xb6d662ca)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1822fc58841)) (.fork (leaf 0xca18c22825) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23bc68871)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc3a859) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10a20c02803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x14227c4d88f) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1d638c51863)) (.fork (leaf 0x18a2944a885) (leaf 0x130830))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2023c4608b1)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x188f0a612)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21e434829) (leaf 0x121812))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1161b3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1aa34c49853)) (.fork (leaf 0xfa1e43a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc788e1)) (.fork (leaf 0x1ca2d452885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac718cb)) (.fork (leaf 0x15a27446885) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11a884)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1782e058040)) (.fork (leaf 0xf21a433849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12223c0880f)) (.fork (leaf 0x1e2304588ad) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e21c43786d) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1c62ac528a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19224444885) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x2023e4708d9)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023e47a879)) (.fork (leaf 0x1ba2744d88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c23746c8a1)) (.fork (leaf 0xfe1dc3783f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1d638c35863)) (.fork (leaf 0x1ea2d452895) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x64048)) (.fork (leaf 0x1131ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x1a62cc4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xb956b2d4)) (leaf 0x1fe3045f8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 2 5 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219431825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc76871)) (.fork (leaf 0x16a2744c895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1f23646b8c9)) (.fork (leaf 0x104177) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1622b45282d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1da374668cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d639471863)) (.fork (leaf 0x11621441803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1822e450899)) (.fork (leaf 0x1722dc59837) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1aa33462885)) (.fork (leaf 0xe21a424829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10b133) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10317b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc59893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e238468891)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xb255d2b8)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23a458871)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xd216424845) (leaf 0xd212414809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be33c6588f)) (.fork (leaf 0x108a0f) (leaf 0x12581a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1c230450899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1d239c718a7)) (.fork (leaf 0x13222443885) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1422744d88d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1b634c2d853)) (.fork (leaf 0x1722d452835) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1e43b857) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x5d03a)) (.fork (leaf 0x1d62b45582b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a625449883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10815d) (leaf 0xb7d68236)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x2023045c8b1)) (.fork (leaf 0xd219c31847) (leaf 0xc057923a))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c236464859)) (.fork (leaf 0xf21d434859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x109145) (leaf 0x11221404805)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1da394718c5)) (.fork (leaf 0x3105208c11021441004) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1ae32463847)) (.fork (leaf 0xda1ac3182b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1181f7)) (.fork (leaf 0x17627c4d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe3846f89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x19231c24847)) (.fork (leaf 0x1722d459835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762bc568ab) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15a2344280d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb4d622c2)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 1 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21a432849) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22844c895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x3205c0a813)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b434851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1c629c51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1e23a4738c9)) (.fork (leaf 0x11e23445883) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023fc788ef)) (leaf 0x1f23045c899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1c43684d) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23d45c879)) (.fork (leaf 0x1422744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x104151) (leaf 0x15a29446885)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf3)) (.fork (leaf 0x1622b45582d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11c888)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1822fc5c8b1)) (.fork (leaf 0xea1a432863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23bc768e9)) (.fork (leaf 0x16a25449885) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23846c8d7)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1622b45288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x12621c42883) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722d44c895)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x19231442845)) (.fork (leaf 0xf21c434829) (leaf 0xc958b240))) (.fork (.fork (leaf 0x103133) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746689d)) (.fork (leaf 0x10117b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x14226410819)) (.fork (leaf 0x16a2cc51893) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234464891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12689c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16a29451885) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23c474869)) (.fork (leaf 0x15a23445885) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x104159) (leaf 0xb155b2b4)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x20230458841)) (.fork (leaf 0xee19c31827) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23a4688b1)) (.fork (leaf 0x16e2644b817) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b23244c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb21240c809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1fc37867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822844e821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x18e23c43883) (leaf 0x105603262))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1a2334648c5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232444849)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd0599244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23dc748b9)) (.fork (leaf 0x11519b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1c237c6e8d1)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1722d452895) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1ea354698c5)) (.fork (leaf 0x108175) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5a034)) (.fork (leaf 0x1762b45582b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a625c4a893) (leaf 0x134838))) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x11b886)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x2023045f841)) (.fork (leaf 0xde1a433863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2744a885) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1f23846c8c9)) (.fork (leaf 0xf21dc34859) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x102145) (leaf 0x5209404805)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1da374668c5)) (.fork (leaf 0x1de1c43786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3105209411821441004) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba15429815) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16e2cc53897) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e32463847)) (.fork (leaf 0xf61b435863) (leaf 0xccd92242))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762744d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c237c6b85f)) (.fork (leaf 0xfa1d43685d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1722d459895) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1ae34c49853)) (.fork (leaf 0xf21d432835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc708c1)) (.fork (leaf 0x16e29c43827) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13a2344280d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb4561234)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xd219c24829) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22644b895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b634c6589b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x15e23c1780f)) (.fork (leaf 0x1171b1) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e21c437869) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13222442809) (leaf 0x108609264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc708df)) (leaf 0x1f23045c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43284d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f23d474879)) (.fork (leaf 0x1ba2844e895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x19231444885)) (.fork (leaf 0x1ea2d452835) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x70060)) (.fork (leaf 0x1622b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba56d2d8)) (leaf 0x1fe3045f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(bitC h 23 1 5 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 2 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1822fc588a1)) (.fork (leaf 0xda19431825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc748b1)) (.fork (leaf 0x16a2644a885) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x10c177) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x1201c02803)) (.fork (leaf 0x1622b44682d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3346588d)) (.fork (leaf 0x1da1f43682d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d639c71863)) (.fork (leaf 0x12621441803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x202384608a1)) (.fork (leaf 0x1722dc53897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a31442845)) (.fork (leaf 0x1d21c434829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1c237c6d85f)) (.fork (leaf 0x10c17b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x15a2ac1682b)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1e43a865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1ca2b452885) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15a24446885) (leaf 0x1338b6))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb355f2bc)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x400608be1782c050040)) (.fork (leaf 0xe21a433849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e234458871)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be36c698cb)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1e2304588af) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21bc36869) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c230450821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c718c7)) (.fork (leaf 0x19226444887) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1822e45b899) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1b43584d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ba2744d895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1c237c688a1)) (.fork (leaf 0xfe1ec3783f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ca38c32863)) (.fork (leaf 0x1722d44a835) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x128820))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x43)) (.fork (leaf 0x1d62ec5582b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a626c4b893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xb85692d0)) (leaf 0x1fe3045f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 2 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1822e450841)) (.fork (leaf 0xee1bc33863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023c476871)) (.fork (leaf 0x16e2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23846c859)) (.fork (leaf 0x1f21e43a859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x5a09406805)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1c43784f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1c23045089f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea394718c5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1ce32463847)) (.fork (leaf 0xde1ac3184b) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x17626c4581b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf21a42c849)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b235469895)) (.fork (leaf 0xfa1d42a835) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4708c1)) (.fork (leaf 0x15a2ac5188b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1f63ac718ab)) (.fork (leaf 0x15a2744680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb5d642c6)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x19a32462845)) (.fork (leaf 0xf21a432849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1161f5)) (.fork (leaf 0x1b22644a819) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1f61f43d83b) (leaf 0xf35df258))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x420740c815)) (.fork (leaf 0x16e2d459833) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233464851)) (.fork (leaf 0x1e21c434851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23c4748e5)) (.fork (leaf 0x19623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x119802)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1b63346584b)) (.fork (leaf 0x1da1f43886d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023e474879)) (.fork (leaf 0x13a2544681d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x400708de1b834050060)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10c151) (leaf 0x16a2944a885)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e07c)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe3c47786f)) (.fork (leaf 0x13225449885) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xbb56f238)) (leaf 0x1fe2fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 3 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30f41becc6d06fb313462e4027804e0df61b88c5e804f009c1bec32d189d009e1bd8027804e30fa1bdc37906f70dec617437986f20df61948c1886f30da41bcc379180d0da6191836986d22fb2191cbe506470c8c5f3436786ce324a00dc01b06fb0dc41bec32d06fb009c1bec37b06fb0ca41bec37906fb329c1becca906fb324c1bec01f06fb322c1bec16f06fb31c41becc5f06fb313c1becc3f06fb30bc1becc1906fb30141b3cbf906cf2ca45fd416f992605be631816f9682319200fcc93003f31e400fcb4518f5006e00f801b86f6006e013801b86e2006e196801b8652006e1b4801b991e006e648801b98f2006e63d801b82de006e60c801b985e006e61f801b989e006e62f801b98e2006e639801b98c6006e62e801b989a006e61e801b9856006e60b801b80360d9e5f6836798020d9e0708bf880372f9400dc01b17cd05be1bc816f86d205be602816f980e05be5fd816f97da05be0b78be6803f0d9c00fc371003f0cb400fc027003f0dec00fc329003f0de400fc369003f0d9400fcc75003f31dc00fcc63003f317c00fcc4f003f30fc00fcc2d003f30bc00fcc21003f306400fcc05003f301c00fcbf9003f2fbc00fc01f06fb2f445eb437b86520dee1be8c1a8653303c194c32918210d9e1b8836786ce31821b8cc5306e3000c62a4367865a0d9e1b38c50865b310c196c32d18890d9e013836786ce3102013c381004f0df4013cc31004f30cc013cc21004f306c013cc0f004f009c608436786ce0dc61c08c3486cf0dc41b3c367183d0dc61bd837186e230321bdc37f06f70dec5fb437f87060dfe1bf8be287073eb41c1cfab179d0e061b3838186fa30721b3c37106cf0d9c605437186f60dc61b88bf486f70dfc1bdc37b17c10dfe7d5837f9f522f321bec36706fb0de4604436786e20d9e1b38bf286e30dec1b8c37117bd0dee7d4837b9f4e2f2a1bcc36706f30da45f8436786e20d9e1b38bdc86e33e9c1b8cfa517910da61b3836986ca2f6a1b3cfa506cf3e8c5e343659f460d967d08bc486c30d847b543639ed20d8657c8f668017002c729435f801639421aec00b1c9d0d660058e4c86a3002c725434d9c92002e5778e4680130024005cb7300150d26004834996e2002a003c009000f2dbc0054005800a001e5b58006868f00141a3cb69000d0d16002834596ce001a1a1c00906872d340054003800a000e59e800680030004001cb3900050cf6000833d966e000a19dc00106772cd4001432d80020cb6599800286530004194cb2d00050c8e0008323964a000a18fcafb063f2bc4586431b95f20c6e5778b0a862f2bc418bcafb16110c56577831595f22c1a189c9df00150c3e4ee800a85ff276c00542f993ae002a17bc9d500150b9e4e9800a85cb274400542e3939e002a16fc9b700150b564da800a85a726cc00542cd9362002a15fc9ad00150af64d5800a8573269c00542a5934a002a150c9a100150a664cc800a852b265c0054283932a002a13fc00b04ff263c004427b801609ee4c5800884ef002c13bc989001109d649c800684e324dc003426f926a001a136c933000d099e498800684cb24bc0034263925a001a130c92b000d097e494800684af2404003425391f6001a126c8f9000d092e47b8006848b23cc003423f91de001a11ec8eb000d08ee474800684532394003422191b6001a10fc007043f2364002421d800e087646b80048437001c10dc8d500090866003821991a6001210ac007042b23440024209800e08264678004840f22bc00142039156000a0ffc8a9000507f6391800283f71c8400141f98d82002a0f8c6bd001507be35b800a83db1ac400541eb8d32000a0f3c5f9000d075e2fb8006839f17d400341c98be6001a0ddc5ef000d06962f68006834717ac00341898bd2001a0bec5e7000d05ee2e0800282f316fc00141778b76000a0bac5a9000505ce2d3800282e3168c001416f8b42000a0b6c465001105ae231800882c31184004415988be00220abc45d00110556213800882a7108c0044151884200220a7c41d001104f620b800882731044004413588160022099c409001104c6203800882530024094c4030015044600481118802002a086c009021b0ffc00540ff801203fe1fe800a81fb002407ec3fb001503ee00480fb87f2002a07cc3d7000903de1ea800481eb0f3c00240f3879a0012078c3cb000903b61e4800481cf0ebc00240e3875a001206ec3a90009036e1d38004818f0e9400240c587460012061c3a1000902b61ce800481470e6400240a1872a001204fc393000902761c7800481370e340024099800a02661c38006812f001404bc385000d025600280958706001a049c363000102461b08000811f0d7c000408d86ba0002045c2210001022610f8000810f0874000408584360002041c179001102060bb800880ff05d4004407d82e6002203dc16f001101e60b6800880cb05ac004405f82ae000202ec1550001016e0a8800080b3028c0024057813a001202ac09b0009014e04c800480a3025c002403b811a000201cc08b000100de0008037810e000a01ac001006b02140014033800200ce041800280630004018c081000500b6000802d80fe000a015c05b0001009e02a80008043014c000401d80a2000200dc03b0001006601c8000802b00d4000401180660002006c0310001) (ReplayFast.packedGroup 6 0x20ca244cb01091302b4244c0c30afd121e2af8afe890b28e4241c55b15fd120638b8ae484872bac121cae904871d34121447f9dfa11fe0028efe88a72b8c229c6af08a71aac229c10708a7114c0a343f98dda0fe223ec2c905e911ee572847b82c2084a23ccae508f305ac1094477951a2bf223acae108eb02e423ac19d00491016202847584b61dea239c957062d11c64a0847192920c5a237c18308df06a40ea446d958a2c02235c6dd063d11a639c878288cb0504231c06b15c111865458461977a2a1a22fc7390f051176567845d923a2a3222ac00708ab27ac22a445b8396116e0e6845b80ca11660a9831a88af245422bc90b062d115642689a288a70374229c0ed0629114602681ca88930ddc260444782c21322222c17d062d110657484418f4a11063cf84418e7a10fe12983168873253418b443595d210d639d84358daa1e92219c0b708671014219c2590ef510b618b842d8e7a10b630f87a2885318a43d144278f6e109e3d6842795da109e15d8ae8884b0aec212c2d9071d108e2ce8ae088432bdc210c94d084324fc4c0441f91922bda20eca4f083b291c20ecae9083b1404580441b87ca106e1f0841b92f6106645d8af4882f0f8c2ac44138bba2bd2208c6cb08231b0c18f440f8086103e05c8100881b25f457b440b8a6e102e54c8b0088132b94204c213080f076c203c1e3063510160c884058d9a2b92201c91f08072474201c91708070404200c04d15e50ffe05b83ff81661dfa1feca9507fb2a741fdc58116010fe637783f983be0fe618f83f986920c6a1fbc57f16010fd6307877a87e32bb41f8c16510550fb64158aec87d72b6457b43e995fa0fa654683e997722a2a19cc33915e50f9e7cf8fae8003000476443d780023b1a1eac0011d890f4e0008ec282df05bc6c843d182de363a1e7c16f1b190f360b78d8a879705bc6c443c982de361a00dc01b1a49037e06f8d108787037c68743bf81be34321dec0df1a150eee06f8d0886f70dec67543b786f633a21dac37b19cd0ec61bd8ce4875f0dec6714027804e33621d6c02719ad049e0938cba8757049c65c4125824a32121d4c125190502f605e8c68874f02f4633437186e231621d2c37118ad0cb61968c4887470cb4623407780ee30e2039c073184d0e860398c2486530ca460a439f8652304a191c32317d50e761918be886cb0d945ec439986ca2f5a1cbcfa117850e5657d8a5887272be4272431195de0c42121caf9048508a61148393927a0c5a1c8caf7072325ec1c8c97d072308a41c8cbb5062d0e3e4198aec805f00bc570424195d6090629a824183b6090612082b4871b1ce41c6c74507170a34574438985920e26160838995d20e2657583898e721e021c3c2bb05190e165228a8887072bcc1c1c8c1070723341c1caf506f30bec1984369892e0da624e831a80033afc000c0011d8105be6c1816f867a3612013c127004f32fc013c02702dd04ae06b812b81b204ae574812b862a04ae319812b868a0c5a093c125024f04ac09340278256009e0138c8c824b02f4092c12518d504ae092812b86f231ba05ecc63017b319405bc0b7017b2b8c05ec619017b02f457041279912049e64f81279942049e00f8c82824b0494093c37118b504960928127865a312a092c077024b0da461d407780e601de0958c2880e73084039cc2300df01bc039cae300e7175c039c5df00e72b84039c07315c901be037807780ee049657081258bb62b9200dc0df0037006c68940df9a0a037e1a18d068037006c06fc02701bf0de406fcd0101bf33bc06fc38101bf049406fcca301bf322c06fcc8d01bf31e406fcc6d01bf037c631412586f6049600d8125825604961b48125865a04961bc812586e20496680812587020496681812599d604961bf812599ae049665e8125824e0496614812598760496092838398960e0e62d8c6e870333c41c0ccef07032d1c649437f99e20dfe677837f998a0dfe5a58cc6824b04ac092c369024b0cb4092c371024b33c4092ccef024b32f4092ccbf024b32ac092ccad024b327c092cc89024b049c092cc29024b30ec092cc4b024b316c092cc6b024b318c092cc65024b04941bfc66915c5049e65681279956049e678812799de049e61081279846049e093837f8cd62b8a00dc37b0037006c676437b99be0dee19d8ce08037006c1bdc37906f7009c1bdccdb06f733741bdccc506f7331c1bdc37b06ff31b41bfcc8d06ff05bc1bfccbd06fb32ac1becb49195905be0b78ca286f7331c1bdccc506f7318c1bdcb4318c9009e1bc8027804e31ca1bcc37906f70dc462e437986f20dee1968c4c86f30da41bcc37b1879006e095801a86d304ac1b4c379185504ae09583698652305a095c36902570c8c095c36502573004095cc0302572fe4095cbfb02572fac095cbd702572f44095cb1b17a5006e00d812b86f204ae1bd812b804e04ae1b8812b865a04ae661812b82de04ae651812b998204ae656812b995604ae615812b987a04ae626812b98ba04ae639812b991a04ae636812b98de04ae631812b98ca04ae62d812b989604ae61d812b985204ae610812b984604ae095837d8cda2b8a0b7c02702df0da40b7c32902df0de40b7c37b02df0cb40b7c37102df007c0b7c16f06fb0d9c1becc7106fb30041becc8b06fb305c1becca506fb30ac1becc8706fb)) (q (ReplayFast.packedGroup 6 0x2bac32fc65d0cbf1d0c269465b95ea196e41e865b8bb2228a177c2ef15d9194e0588ae08c8b2bac322c7e50c8908e639f823984722ba2326c1870c9b068426b464b9f2e3e62324c51d15d1191639c84d2883b3dd420ec41d1eed18e67b686398aea3dba31bcb010c6f15fc31bc6190c6f2bb431bc7ff05dd188639c85da856b0ad457541ab816618820d3c1ab034f069c5814631831618c626e86318bae074a232c78108cb1e0c232c0b708cb2dfc232462f835a18be0de831a8c5b2b94316c18b042518ae57282128c3318645804627898a189e09e84c08bd32b942f4c5e904251136226862795fa189e4e48af28c472bd4311c8a10c472e9c44f4621809a04022cac59515c1187e160861f8576187e161861f9602187e5748619948a17fa19cc33306732c6419c4611938e2bf2304c32900e517fe5638b00864b3954192c84f1cad0c76733831d9cd20c7618e8325864a2c0a2fcc83d15c117ce2f985f08bef187c2fbc625062d17d652184768be72bd42f9cb7d114d17c64508af48bdf2b0c58045cd93921302057cae3015f02bc2e6c117028d171e2e685c68bdb13142f6c4c10bdb055c2f6c13d063517ae57b85eb95be0d6e462897a86ab2bd41aac35506b72c841ad45e995ca17a658f820e8bcf1fac2f3c7ef0bcf2bac2f3c22515d1179639982f28bc715d423045438a86178e06a81028bc304542f0c11b0629177e57e85df923a177e20e8a8c8bb72ba42edc7e50bb71ea43d245d7836a175e0d4831a8b57157457f45438b56150e08085439676150a2e8c2250ba308e43c245cf90ee173e4408b048b9b0b642e6c7ed15d5172e57b85cb927a172e4a7897e85c31aac57b42d185a20b8617085cb95da171e3f88ae8828301d40a045c5960217163e585c58dca17163de85c5958e1716520831e8153032c054c0a90215048e57e8123959a048e5218a9082430484091c1230629170e57b85c392fe170e11f897a835f06bc2e1c1b3160505163f5883082872b8c0a1c143028b2cfc0a2459795c2165e2cf859796ee165a2e0c0430b8302a4082428d95d20a3611c828c8b7f279418f435386a62bd22dec68f15c5142e037850b80d6142e038850b8a162bd22a1c0bb062914fe29f85438a862c0229fca990a7f2bfc29fc53f15d516ee2db85b9951e2bf22dbc41d15f9052e0a58ae28b6b2ba42dac28b0b6b1d142dac23915d516c657e85b1924a158a2d7ca8715f916ae08185ab962a041a145c28b15d116a63f785a98fd616a657485a995d616a611c828a8b4f1ce42d3c73f0b4b0acc57545a395ca168e0c6820a8b431ccc2d0cae50b3b0634105451780de145e03685178a2e2bd22c9c3e50b270f842c9caf70b2725ec2c5c8c115e9160639988368aff2c042bfcad10aff29142bfc7ef158d15d651c8afc8ae72b942b9c18d0ae701ac105457185f60d4a2b5c07d0635159657185658d1615965bc86888ac72bf42b1c9c5150d157e0a08ae28ab72b9410545578396155e0c7845a8aab02d42aac0a70629154636385518e821e1a2a7cae90a9f1ce42a7c7fb0f490cc61988af28a972b8c2a5c68b0a972e04347454993f215264fb831e8a8f2bdc2a3c97b0a8f25f42a3c9450a8f254c18b428985122ba22a2ca010a8b280c18f453795fe14de1ec85378a7a12f2297cae30a5f1344297c3170a5f193c345452d918a14b646484c08a572bb4295cadf0a571ccc41544e189c22bfa294caf70a5325ec294cbb71305149e05b852781721e12292c72d0a4b1cc4582452395fe148e29a856084b302dc12cc2590a471b343c2452186de130228fc9c7039914660c585188a3b0b4428ec2c10a3b134c28ec73915d5146e4e481cc8a33063428cc1910a332b8428cc6150ef5145e572851793de145e3998712889f113c0e64515830614560cc84d68a270734289c1350a2710c418d451195fe14461ec84e48a1f24941e0c3c115e50a1e1438ae8870b2bf41c2cacf070900a65708029964200a2286c56315fd00a60148ae08a172b8c285c9470a171a9434244fd89fa3bb227cc4f91e71142627e8eee8a0f13f4778450589f23cea280cae30a0324fc280c6550d1113f677484fd868e3baa27ccf3509f30d2479b44f795fe13de29e855e89eb1cf43c2446b8dca11aa279caed09e72b3c279cb0109e70b2417944f1859213c657484f1859213c616084f185a213c657584f18e721e8a23fc47f1e0113be23f8f0289db11fc78244a39eaa128e2518f5689d71304275c4c509d704c426b44e995c613a634284e98d1213a611e84e983120c5a272c5330ab9138e57684e3959e138e58084e385820bca270cad709c32c04270c5350ac11056003841489b3115c25844d78932135e248831a89ab1fac41944d38fba2baa268c60509a3186c18b44cf93920742147c28f15d1132e4a584cb95fe132e1f18af485ef2b9417bc71305ef1c7417bc2f708d50cde4668337918a0cde19b8af2897b2bfc2ae41238cae048e0918aea897728e425cc55915fd12d629a855c89672bb4259c6a509672b7441544b195ee12c635284b195ba12c64a384b1917625ea257c661062d12b657284ad8e2612b638e84ad85ee12b64f9831e866b2bcc19ac335095b2d7419b43b9877212b61d9831489531f94419449587d212565438495857212564df831e891f14d457f448d95da1236568848b8fde) (ReplayFast.packedGroup 6 0xe7661b839d87420e765fe839e872f0e741cbc39717a9114e35284528d731ae457145c58dba17122a3c4210a8d144e28981d4892b125457e47d78fae2b922acc55915fd0b0e16082c28b9b27142e6451780d6145a0a2c14515d9178e22685e28b53171c2d444f395ba13ca429c4a915d9138e56e84e288bb117457e4383918a0e0a079c0f315c520ce4198aec9093082c5724029805200ba052c0030149119e0048466856f0adc57542b185622baa2bdc57b16011f863f08aea906320c4576471b8e362b9238ac71515c91c5e38b8ae4906b20d4576482d905a2bb23ecc7d915d51f6e3ed8aea86af0d5c57a420d841a2b92199c33315e520fe5608b0090732afc580468b8d162b8a3cfc79f15d120be5448afc90572a4457e47df8fbe2baa3d3c7a715d11e963d28ae88f431e8457446878d0e2b8a410c98315ed207e4bf8af6903b261457b481b93022bda40ac8a515e917ee00185fa82570334095433b90da2bca0adc33b02b515f62be8b00855f0abc57545838b062c02409c8a315e920464398af2901b001c4d143958b6e0e52109c21315c90bb61768aec84230844572480b84162b92179c2f315d911862308afc90132a2c57e480785d62bb2178c2f115d91c762b08afe8d131c7457246858d122b8a2cfc68515c5166e2cf8ae08737166c5704147828e2b8a1a2c34507351ff64bd8af6804b009457047fb90e22bca3fbc86b15e51fc64348af288570bfc21543f983d20fe23eecae504151d36115874d8e9a2ba23ebc19d041504d65728135841e04d6105813583c604d60ed8135826a0c6a3eacaed0fab2b743e847d395c61f4e1f081428fa32bb43e8c6a510611f3e57e87cf946a1f3e4df85b88a7f227457a440b8a7e102e2058aea8d77032c35dc0d506291ac61a288ec86f30dbc1bcc04506f110ae16686b086931a141a4c5bd069308841a4c2630d750cf61a4833d88620cf627d842a84470cf411147cb8e7216d2191c32317fd1f1e6c98d948f8b364c6cb47c39b2636623e0cde71bd51e8e6f38dec8f3b379c6f447979c1e384a3cace0f1c291e467078e108d2f1a5c711478f8d2e38923c6c6971c411a5634a8ee28d271a4c78546918d223cc2347c68f1e811a363468f488c7318e47b8441d883a3de2341c6831f111e2e6c98d9a8f13364c6ce477d9bce37ba3bacde71be11db66f38df28ed7383c70b47699c1e38623b3ce0f1c351d7634b8e268eb31a5c71447578d2a3b923aac6951dcd1d4e3498f0c8ea31a4c787474f8d223cca3a5c68f1e851cfe3468f4a8e6f364c6cf47358d2e38aa395c6831f15009e0138d228e5318e47b94727883a3dea00dc01b1a751bae39984c08dc31bac370c6e1063d1c9636f87258ef61c9630e831686d706041b5c1950635022e260808b8992022e1b5808b81162c0a391c0e70e47030c083472195fe1c8629a8560894f2bf4253c91d094f1ecc54644a5894a129e253831a8e33013438cc04f10d11c4e572871380ea082a139c0e504e50ace2f082b28e0b042c139c27303a91bfe2ba8a8682372b8c08dc3db0237046c0a346fd80862b8211fcb01047f08fc37ec24515891bee36986fb8d8e0c7a379c91b15ed1bc62f48ae08dd302c408046df8f061b7e0d2877a8daf1edc17546c18b721afe5228b008d7b01bc35ec0750d0902fe05f8314870f0e1c574420f841e2b9235dc1d7062d1ae657b86b992fe1ade34286b78d121ade13684d08d6b072c35ac19508b51ace15d82f285870aec161c2c30d672c04359cae90d67291456246b183de0c7a357cb010d5f14d4575469d834a134a34dc1bb0d370724269469982c6184605981008b331ce43c243ad8c9e0eb632a831687331ce43c342cb8b322b820a4c2cb02931ffc57440f381e6052607c814887031e141c0cb990ef90dfe3d6837f8f0a0dfe3bd837f8e760dfe51a854886f71c4c572436795ca0d9e36e871a86cb1a941b2c6a905d50ca646183299182130208fc611039502be57180af815e047e0a380df823e0c52039c3651935006e00d802781be009e1b38027824a009e05e802786e2009e196802780ee009e03980278652009e191802797fe009e5fc8027804e0dee67e837b99de0dee1d4837b81ca31e21b3c36706f7049c1bdc02706f733f41bdc38119350d9e013836799fe0d9e1db836799fa0d9e1bf8cd286cb0d941b3c01f06cf0ea464e436586ce0d96191836597fe0d96194836580e60d9603b8365865a0d961b88365817a0d9600f8c7e86470c8c1b2c36506f70e5c1bdcbc106f72efc1bdc39906f72f441bdcb1317a5009e1bd8027804e0eb61d583ad995a0eb665583ad875a1a6666286999692331a34bc6970d332bac34cc6990d372bb434dce1f0d370b0c70e46978d2e1a6e580869b9c3e1a6e3fe8e1c8d33387c34cc5c71c391a5e70f869785a2387234acedf0d2b0d14770469395fe1a4e349869595c61a56783869587ca3c22349cf090d27132c78346919e5a1a460038f2e8d1f3cfc347c44d1e791a367a2868d80123d1a341c6830d1b2bac346caff0d1b3e1c346c40b1f091a0e7c386838a7e3e1220ec41d15f91a0626b83fa8cff01d410741b98aea15620d8c1b9036306c458146779caa19de41f8e568ce70754339c1cb0cdf10f42eb466b8086072a334c0cf0cd303445814667948a11da332c5d70399198e3d18ae88cbf))) (q (q (ReplayFast.packedGroup 6 0x229636e87de857316bc15cc2b908ed22862ca88a1907a2bd22a4ca350a932b942a4cb010a932bac2a4c7650a93062c2a4c7df0a93084c2a4c6ef0a931bb42a4c31f0a93152445048a38bae0e2a450ca410bfd227e073828e913b062c134489b8886226e21b831a88ab28d422ac9bf08a921c6109887190e2074a44cc30b0829225e2b18af2912b159c44ac56f051506c62a485ee834f069c0d8c1b10635224e22685ae91232904448c9bd105d22364de888d94962022445c6e5063d21ce5758873881621ce3578872910f055c264487f95d621fe1fc87de90fb3a5c43ec87f1d291f1673c87c59cea1f163e2887c910b112c260488187f221ca43ece8d10fb3a2443ecea310fb3a7c43ec78910fb1df443eced310fb3b4443ec7c710fb1e5443ecf2309f11abe3f286af8fde1aba43cc53110f314ec43bcb0110ef1fac57547118e22202a43ac7f310eb1f9c35748738e721f7a438c07d10e30c6c438c43110e3054c264486f945621be51787f090db14d4436cb0110db15242ff486b808e2b82434cae910d31e9c434c79f10d31ce4434ca450d5d2186037853e90b7013442cc44b0395215e57988578b5a215e3fd885782e60b2a402c173100b05e429242e7902a0b9e173853e8edb10343b6c24d07211ca648f8afc8e4f14b435cc37715e51ace22382128d1f3a0c74e468d9d063a6231cce5b1cd502f605e8e70873f396c738434d873e0d321d7c3af06990e9e6dc83a6873b0e746d346099a82355a2a6cd411ab90eee68d8d2c86e3346c6994125824a0dc2196c32d06e10d4639480bd817a0d461a8839f87760e7e393839f8d1e0e7e346839f873e153631c854d877a1822232c46515c50ef61de854c8a0b170c35c43bd8a0a0ef609283bc8763247457b4125824a0ec2191c6b315d901de191807687530c8c1d44073864601ca39ac32310ad1ca6191876c817b0c8c05e435186460d421ddc32307751c9e19187348d1f0c8c394468d86461c9a1cfc323073d18e6191868e8c130c8c346454d864618e2282c3230c110ef619183bc87630c8c1d844fd864613f2255c3230a09049619181248633201452d41f7895607da123c4ab0631049e2a6824680e701cc093485780e632d21d4c3a910ad13f627e8cb08a0b1414658407780ee32c242bc077196d049603b81248e571cac7c947978e563e421b0cf5b06c11e3e7ad878e89f313e47a944ed89da1e5a3c6c78d0f2d1f1e2768f1a80033aa4000478b9d521e2a3e2cea70f151f0e73e8e908ed739f4749400b801639923aac76b1cc90f3e3aa83ce8ea71d4c1e747678eaa1d9a3e0c7530ecd1a5e6d88dc88a1336c46e5416f9ace05ba1dbcd670d2d006e00d8d4e87570eac1db4127824e142227ec4fd192d01de03b8c968a0b01dc28247a39f2a3e621cbcbd1072d1e765e98396883b2f4420e479197a61072277c4ef1ea111fe23f87908f2f11fc78e479588fe3c5a1e8c3d11e291e461e88f1880ef01dc63f407380ee01ca27ec07709f91cae7c1872a8d073e0434143619eca0d823c7cf6306c10d8e7b0836289f33c9427c44ed9dae13b23c6ced509d9000675e80008f173aec00043d79d720f5a3c4ceb707ad0f5675a83d48efb3acc1ea43d39d620f4a3baceaf07a51db63b68e6c817b02f472e476d817a3962005ce4500151dae721800a86bf39041af47699c7e0d7a1aece3b06b90d6671b835886a31da41a8434d9c660d4205ec0bd06991da605e8e34879f38341e747679c160f3a1e6ce0907991d7670383cc879738141e547599c060f2a1e4ce0107911d5e6ff83c887771d5c1dd43af9bf60eea05ec0bd075d1d5e05e8dfc8eab37943b647539bc61db23a8cde10ee91d3e6ef87748e9737743be473f9bb61df239bcdd70f451cd639a87c0874f374c3e040bd817a0e9a39acdd5017b02f46db47299b7602f605e8da48e4f02f46d4416f9afe05ba34bcd8102dd0e966be83a48d2b35ec1d243a39af20e8a349cd7707450e866ba83a08d2335cc1d0439f8d220e7a1cecd6f073d02f605e839c8d2335c405ec0bd1aa91a3e6ac80bd817a34fa346cd43017b02f469546399a5e02f605e8d188c1302f468e43c399f60f0a1dfccf9077d0ef630483bc86e333d41de40bd817a0dc2304c0bd19ed0ede66a83b68a13334c1db43b599a20ed2283cccf07690ec628383b0865b332c1d840bd865a02f2283cccd065b0cb46574125865a32ca039c12500e50ea61d48072865b0cb464a450599320cb61968c7c89fb0cb46404323864618221f3cf9d07cd0e5e5df8396883b2f041cb436186c21c9a1b1c36308390d861b0872886c70d8c31c44f989f21cfa277c4ef0d1913e627c874a89df13bc34744f989fa1412277c4ef09f113f6795874e89df3ca434844ed89da1d4223fc47f0ea50f461e8869289db141c276447f89fa13ba1e8c3d108fd141e2838efa89fb13f477c43d187a23bda283c6970a0d13f634a850887a30f4427e46979dba1d5234acedb0ead0f4676c8694869b38c41a643cf8ece1cd21e6c7690eb10f2e3b5875c87931e543c743bb8f2e1a5a1d7c78d075f37e43c843a79ba21e720b7c16f0e6d0e961e8878887470f3c3c543a1879a1f0a1cfc3cb0f890e763e3839d9ada0f221b8ccf3077502f666483ae80ef01dc05e432d865a0e9a03bc07706e10cb61ce83a480ef01dc196439d8746) (ReplayFast.packedGroup 6 0x2bda4d5caeb135311ac3ef49a788021e924d2c5b9134b2eac23b49a395fa268e40387b693432b944d0c18b0e25267e1f08af4933b16ac4cec56f133b2bdc4cec4c5133b13244cec917133b2d7457940d180c203460f0820e80572b94015c0d100572c0c015c0610057083c015c02b133b266c0a6414985a2052214cc28305310bf617e8af293370f6c4cdc3df0d750a7e14f814693332bdc4ccc91f1333100c4cccaf3133314a4224c44b0891265e13c81cc932b1134264404b86da012a0a0c3e10281264e57b89938e4e1ff24c8ca4b105d25663a187808b8b2c042e2caeb0b8b1f6c2e2c4d30b8b11ac2e2ca030b8922de57b88b7916e25664ac881c931f174c4c7c6c906f5263612684f093172b8c4c5c6151317167c4c5c06f101526260f1820e8883099c220caab08832ac4220498595ee261640f89859752206a4c1c59f13070624342498195c626062e989818aca26062cf898184da24823ebcae50faf01c43eb497f95c625fe2e9897f8c2a167a11ac84d1019076e57581db846a076a4bec36f098125ee766897b883e3b2a445c88b06d125de0f182b492eb153c48649739cd225ce5ad8e6692df39544b7c30d1cad195e65686578cae32aa47cc75711f3356c47cc8f90e6d259e6d58dbc91f323e46de49659e22259678983f387e625961f7831481af31e406bc0d718f520ee41d853e92c73a5c4b1cb611d29163e21c881e883b10742c7c58f072d2586555881c92bf2bd44afc5d91231213e72a884f908e395a422c84510190c4657a831195c20c464278310857f0afc2f748a5914a2baa15fc2bf08d9257621c85ee92b70b24574412b8c5204aa2c8c41d0b2316441cb413d827a255e0b0831a92ab157c4aacb49029925460a58951965e051a47ec06111fb04640a540d385822c0204fc0e30629006606980198032027e18a809f813e0cd2025c04b11f90d0674b834186823a52493c7f9124f29143d248c798f2231e3148c7a8cb31aec463444395d2110e35d84438516110e27f8314824319640904437809a10de0e58437888610de21b840892332bd448cc8bb124d024e04983568c2f2bdc30bc9210c2f185c48c494b8d922b82090c121129719444a0c347062d24b60cb892d832624b6496837a8b5b16b4582493b937224ee52585b8927316bc49ccb9d105514862258520926f064c3354069809a01a61dc810080c7018c034c069160524d6788893592ba3c4a499c3b9035524c606c83148e031c04342492f95c624be05b892f817224be2cf892d8ba62b82380c7010fb124ae482892b88d624ae4488af2920310e4236480394d6240236ac46b0fb505260a48b0088031b6436a411f8316047e4e2811f8802047a1cac85b15e50c66401831986320e52490c6031243185c18b458d8b1a165a3e3cb010f8f193c3e3c92107590cfe4908316864f39d4193ce89064f3a94193c789064f3b4c193c7c7064f13e4193cf23064f1e54193ced1064f1df4193ce9f064f3a84193ce97064f3a54193ce85064f0cfc193ce6f064f0c54193ce69064f0c9c733443f84da10fa494c04d1253226c0e546d58daa0c7a493c83d0a7d249641e8718924310e4490ca4308d9247e57b891f9176247e48b87fc9237241c48dc9110759246648388e2894b3d5c252c4a51ea91af635e89158c2a2b8211fcb01047f2bf411fca43047f08fc23b491395c6244e18b8913875a244e30185bc921f041c487c905121f16c4579490d85822baa2adc06f0ab5126e57b849b922e0d6a249c49b0927124c18d4905820e2416593810a92072bdc481cafd1207241c481c82f1207093440d49019556206a47fc65911ff194418b48fd80822c0a47dcae111f7011447dc2fb11f701c423a41db83b60ad247cc6911b5507263cf81c983921e9247bce5511ef0bf472b41e59aa607960f28d5091eb0bec47ac071004923c60d288f091e709b418b48f182fa198a477cae911df2934477c2530f3d0e36574838d95d60e36439838d8e720e3621585da851b0e34146c28d15d523b626b88ed86d215fa475c18f11d705fc475c5d711d7226c0e648e98dde23a6376831e91cf0dcc2a34299853216ba472c59311cb247457b433986722bca425ca371097250c425c84b0d61230e57b88c3887222fa442c3e5110b0f84442caf7110b2bd4442c91d110b106c442c593110b1ff4442caf3110b230c44248e395ee238e21c881a91c32c04470c2d10af5237e12983908b5316d42d4c5a911bb0b4458046e19aa61b863708d5091b72bdc46dc7270ed9236657988d986de0cc2332cb170ccb0664332466f83aa19be33781ca91af112c57948d595c623561d6854a91a72bdc469c8c10ed9118e30584638c1e118e2318ae291a32fe4468c04f17f5233e6d088cf8472368a466cf57119b0da47aa48bf917e2bda465c44d11972714465c1cb1197013457948c99a5223260db8d268873254c21c488b868615121b3c71b06cf0d9c445411d995a047608e8caa918f0a2c463c155051d22fe40d88bf975a10322b8c57115e922f63558af6887f06ec21f48b98bae0a1a459cae111670b2c459cb7d0b3522c652286628cb7173c32d48af80fe1162388c06f0e2122b641e87f0915726f4455c9c3063d22a651a88a9938622a641d880c9123224457e48a793c60c7a450c06f114301d4450c06b1141229618f88a58e82)) (q (ReplayFast.packedGroup 6 0x222c2ff46ff803a1bfe02e808a8c6f00ac31bcaff0c6f0f9431bc1b90c6f18dc37fcafd0dad18de1fc85ae8457074c115cb2b03a9047e115811f95ca047e015811f900e047e57f811f87ca047e25c811f95fa047e08f86378f6e0a5e57e8297852e1bfa318c7eb106d129e52284a684572b94115c02b04570bd4115caff04570f94115c4b9045716ac115c4dd0457102c115cafd045708ac318c44d0c630a0c318c4c90c63055c318c56f0c632c04318c88b0c6318dc318c63115d108ae015822b816608ae57f822b87ca08ae25c822b95fa08ae11589b78dfe1b5a4dac40315ed26ce57f89b388161c724d8c9f3135915c61b78570935f279c4d6c9a115e915c62b88af4935339544d4c3051cad05660ac831a85670acc57549a382720c6a2b8c06d0ae10dde1bb87fc803b157c00ec01d028d268657f89a187c212e24ccc149133315bc30c49618fca20da4abc10112af042c4abc0c5111f015c18a46818d022c021e3cae1078b0bec0124127878a049e18a8127878e049e29e8127824e090a444c3df06291256447849591120e6a0d1c39b0347068c2ca402b8056125657e8495892a255e4ab896192c2266640389999326266637f89999432265657b89958d561ff24c9caff132712e44c9c8bd0b25258657e8961923a2bda4abc02b12af2bf44abc49512af0ec44abc80712af22144abc6ff12af11344aa488595fe221625c8885917a22124aacaf712ab1aac2a4492b8c4e24ae4ab84c491db0044581489d898a22765ae84c88e4f10fc26945499326130224ac7bb100d0e36236838d854a0e3621c838d88d60e363ed838d83ae1f7a0e7c1cf071b079c26941979602065e0e48900805700ac0cbc2f5032f05240cbcaff032f268c0cbc807032f02cc0cbcafd032f065c1c6c733071b27bc1c6c9e5071b20dc1c6caf5071b0f841c6c4b9071b16ac1c6c575071b137c1c6c40b071b0a5c1c6c563071b1bfc1c6c495071b2bcc1c6ca07071b06ac1c6c3b3071b187c1c6caf7071b2bac1c6c365071b1b741c6c0af0fb50a5e57e829781660a5e2018af6832f2bf40cbc02b032f0bd40cbcaff032f268c0cbc807032f02cc0cbc3f9032f0a640cbc549032f12e40cbc71d032f0f840cbc3db032f0f7c0cbcaf5032f279c0cbcb83032f065c14bc47d052f15bc14bc531052f2ba414bc4c9052f113414bc43d052f10c414bc82f052f0c6c14bca4b052f0d0c18f419795ee065e205819795fa065e17a81978292065e58081979332065e4128197832e0a5e134829796a20a5e14b838d8fbe0e36452838d8e4e0e36520838d871a17fa0cbcafd032f062c0cbc197113b060444ec195113b1a2444ec727113b2ba444ec8ed113b26541c2472785761c9e35d872792562baa2a4c9a30a932bfc2a4c3f90a930a642a4cafd0a9315d42a4c4dd0a931bfc2a4c4770a930ae42a4c44d0a9313042a4c4c90a931524393c2e50e4f0c7c393c3430e4f2bdc393c4d70e4f1c9c44ec961160115264d1854995fe1526015854987f215262ba85498572152623b854995fa152637f854989ba152614c854985ea15260a485498a922276434889d9602227623e889d85822276574889d95d6227639c89a890d31134434c4c910d30524434ca4510d3222c434cae910d3187c434c8a510d30024434c5d703a5152657f8549934615260598549805615261fc854995fa152637f8549889a15262648549898215262ba85498572152626e85498532152617a8549829215264038549831615260cb85498302152626b854986d2152658085498c3e152657585498b8a15262a4886995ea21a61f0886992aa21a64c9886980de21a641282f68a932e0c2a4c2f70a9320944cc43f995fa0fe605983f988062bda015caff0057268c015c9a100572bd4015c02b07f32ebc1fcc9eb07f302cc1fccafd07f30fe42a4c40315ed0fe657283f995fa0fe608f83f983160fe610983f985ea0fe60a483f981660fe62d783f98dfe0fe641783f9946e0fe63b283f984d20fe638e83f985260fe620583f9903a0fe657583f98fbe0fe626983f98a920fe621f83f991d20fe623e83f985aa21a2015caff0057268c015c80700570bd4015c0b300572bf4015c02b07f32ba41fcc22b07f30a641fcc3f9113b102c44ec2e5113b1c7444ec575113b137444ec6ff113b11dc44ec2b9113b113444eca45113b0c7c44ec4c9113b2c0444ec34309ad0fe657483f995ca0fe60c583f984260fe60a483f9913a0fe616083f995d60fe639c83f98fbe0fe61fc89ad89ba26b621e89ad8e3a26b62b784c8913b2ba444ecafd113b062c44ecb01113b15fc44eca45113b11dc44ec575113b09a444ec71d113b0a4c1c6422b88062bda015cafd00572b94015c18b0057084c015c0b3005711f4015c9ad00572c04015c299005700ac115c40b04571c74115c4dd0457178c115c44710e100ae17a802b857600ae575802b88fa00ae580802b816600ae572802b831600ae109802b810a00ae57e802b935a00ae163802b829200ae015822b913a08ae5a8822b84d608ae3ef822b83a608ae21e83f880572bac015cafd00572b94015c18b0057202c015c0670057084c015c0b3005715d4015c4dd0057178c015c47700570fe4015c4c100571324015c447005716dc015ca4500571f7c015c0910057175c015c22b005700ac14449ad8806) (q (ReplayFast.packedGroup 6 0x1e7400bc0170f21275663c89d5819a31ea1dfc3bf13a928160b18a0582d21a12186c30d15c106fe0df831a93ef354c4fbc6e71aa113b676984ed89da27de3ca89f690bf217c734460d8c1a0c5a42fc85f1ccd280e3a0838093fb241c4fec911062d27ee48b8af692df0eb457543f992de0fe61fc8ae093f313b44fcc35113ef3c8c27c49f59a5227d62008d2693e31b344f8c6c913e31bf40e546e980861ba2335c5150cd527764ee831e93d310e458049e585920bca4f1c6a50ff9233e6d088cf9b46233e46789e38e8a2baa4f0c73b0f05277e6a989df9aa2277e37389df83e62baa4eec41113bb1d043c1437395d60dce526837394960dce1d6837388d60dca49cc93915f9276e57489db8f4e276e5cf87a093b33d7c4ecc4a30f1d275e57489d78e721e9a4e8c2bb05e908ce11983149397167c4e5c9d10b79260e238868491bf05f446fc8df0819116603e845892271404489cae312272484489c913130725142cf48d195ee234634288d19306272a368c6d110391f1622685ae8b8b01142a144fd85a213f6164883088ff2bfc23fc5310a190ef67a683bd8b8a1f12193c5c5064f3d3419343518b8a11fa0cdc19b06a323441a8416f833605be46883bc8037006c0b743b780360eda03bc8d100ed0ea646883a88957234427e43c391a212aa1b8c19b06e10496468812480e701cc1e1473591a21cd23c6c5c50f1902f60cd80bd91a202f2276c5c509d90eee0cd83ba89f33d3427c44ef9e9a13ba3cac5c50f290f462e283d0869b23441a6c19b069927560cd8d1e93a7066c6904027804e34e24e8c1bb13a3098c18b49cf95fe273e43c871c939b064c42d49cb8ffa272e2e189cb903e272e48888f2884b0b44212cb01084b1fbc212c7eb084b2ba4212c42515d527262358aea938f15d44e0c40b090d267e21c899f862e267e54b846c885310a457448f7901623de10988f7804223de0428b0291072b8c441c3ad0d15216602388588dc72b94371c0710b451b6e37186db8db62c12393c06d0e4f0f842af470380de1c0e2ec8703933e157a336c44d0cdb28a42a444f38b6e13ce52283fa89e31aec08244e39602138e522883e88b3058422c438986de2bd21b9caeb06e71f6c1b9cb970fb1094e129837389c62baa129c88304a72b8c129cadd04a72bb4129c2f304a70d94129c72704a713cc129cae904a7220c129cae304a72b74129caed04a72b3c129cb0104a72ecc129c25306e71eb41b9c73906e70e241b9c78306e714641b9c61506e71c441b9cae106e714041b9c04306e713441b9ca4d06e7072c1b9c44d1011094e56782539602094e56e825395da094e16082538292094e56c825395fe094e393825389e6094e57482539106094e57182539766094e129837389960dce4a283738b560dce20583738ade0dce2648373889a0dce39c837389a60dce1d68373949a0dce40487ac84a7062c129cadd04a72bb4129cacf04a72c04129c2c104a70524129c72704a713cc129cae904a7220c129cae304a72ecc129cad904a71eb4129c73904a7094c1b9caf506e714841b9caf306e719b41b9c59f06e714041b9c4f106e713441b9ca4d06e71c0c1b9c37310411c0e2e688088cdb01bc336c7110cdb202c336c7870cdb1c0c336c66d0fc113c63d684f195c613c62cf84f18a0213c634284f18c3613c626884f1887e23da129c4f304a72ba4129c7ad04a7062c129cadd04a72bb4129c88304a72b8c129cacf04a72c04129cbb304a726ec129c59f04a71404129c4d104a72934129c4f104a7094c4e0c329104126ee03789bb8bba202a194c8bb0653235c19449b792be2b824b1c49912c710c4264472789e61c9e574872791061c9e571872795ba1c9e5768727959e1c9e580872797661c9e56c87278aea1c9e52e872794e21c9e25c87278e3a1c9e4d987278e421c9e265872785e61c9e1b287278ade1c9e44e8727898a1c9e5798727883e1c9e410872782921c9e57587278e721c9e51b87278e4e13c2441cadd1107220c403495b8bee256e18b88f7949a13c2441cadd1107058c57648699d2e21a64418e94909f1c743a6c53106351b4613288148d1b05fc346c18f063519d6571867595fe19d63c086758ef619d639c86758e2219d657586758b3e19d629a8675899616aa20cc77508330f4c1d5c6370d190df61f0837d88322bda118c23106fb1d34575401b804e006e69e801a80e72344039c07306fb331c1beccc506fb0df41d546379d5618de4b18eac8b8b3bcc2e2cef50b8b1ca457b4027804e066e2e2819b95c2066e68b819b833634522e2c5c50c6f2b9431bcd170c6f1b4468a45c59a2a17160c88d1687571cd41d543f991ee0fe64278af2852f2bf414bc11f052f093c14bc9ef052f2bd414bca1d052f268414bc2970dad0e360a4838d95fa0e36526838d92b608fa141caeb05072c04141c38d0bfd093e31b824f8506093e226824f823e093e015824f8166093e57f824f87ca093e0dc824f8972093e2d5824f89ba093e26f824f8816093e57e824f936e093e17a824f87f2093e264824f8292093e23b824f8572093e0ab824f8ade093e2db824f9602093e522824f90d2093e445824f95d2093e12785c58c3e17162eb85c58b8a19d614486758cea26ee06a80ae936f102c4dbc44d136f299c4dbc2f5136f13244dbc149136f15bc4dbcb01136f) (ReplayFast.packedGroup 6 0x255e2ee859e8d7326dc579441f883e1ae22bec04d0209036e26b80db8d02036e06d857c916f14ac57244cb89ae13221f2c4cb07cb0f9457148a1801210021adc35b15ed21d625c813f80de04fa3bbc6af0e391c3e4d38ae8827f132c09fc13f0b3d1bde74086f792e639fa35ac62f13b5026e0a482f080af03d402bc04300af015c04dc09b020117e62ec8176805700ac57e4057808628ea015c575005700ac02bcaed00af2bdc02bc6a500af17e402bcaf500af015c38e45f995c626820bbc04d02ef17e4579405795ee015e2ba80578056015e576805794a6015e352805795c6015e059805782ca015e201805795fe015e35680578d3e015e5c78057946e015e3bc80578eee015e3b280578ee2015e25c8057916e015e1f2805787be015e02b8177871e05de357817790ea05de57481778d7605de0858177920a05de0278177808605de5798177916605de570817786fa05de2fc8177907a05de40e817782ee1ad63fd86b590ae1ad61038b0480af2bdc02bc6a500af2b8c02bc3df00af1a7c02bcb8f00af059402bc80f00af015c35acae50d6b1ccc35ac6f70d6b2bcc35ac04d0d6b112c35ac89d0d6b055c35a46f787be1bde02b86f795ca1bde39986f788161bde05986f795ee1bde45086f796021bde29886f78a6a1bde4b186f78fbe1bde1b586f78dee1c3e134870f8bf2255a02bc0b300af062c02bc26900af015c387caf30e1f255c387c5f90e1f01bc387c70f101529ce29a861894db2c04536cae914db161c536ca4514db10fc23648778a6621de29e887694d709a4535c1d514d7072c535c14f14d701fc18d45f9809e17e602185f98bf21652529c6ab15ed274e17c846c924b0c54492c6bb124b03642c348b795c622de57f88b787b622de0a388b781f21212450c3e111430f94450c3df11430df4450caf511432074450c4391143000c450c31511430314450c04f1143010c450c8b311432b84450c3e511430df4450c81d114322dc450c52508711c0e021870280af02cc02bc90500af015c49947038bf21c620b4c5d30e0500ae015816982d2201a382c9170e0b143c382caf30e0b0134081467b83aa19ee115867b83a619ee579867b889a19ee48b8924824f19ec2af40f38a6a26aa015c02b01e702cc079cae301e71a9457b402b81e600ae4c5802b905200ae0b4802b93a600ae2ba802b95c600ae57f802b828200ae01581278202049e2878127818a049e08581278316049e134812783aa049e02b81278e0a049e03f81278976049e42d81278e3a049e1ef812680572bdc015c7770057010c015cae100571de4015c04f005712ec015c3e5005700ac450c04d11432bcc450c95f11432284529c18b1015274e3528af692df29344b740f395fe03ce4c580f3904a03ce0b480f38eee03ce3b280f38ee203ce4e980f386f603ce03780f394da03ce52980f394d603ce57080f3808603ce08580f3818a03ce0798a738d4a2bda538c0cd0b0d03ce57180f38abe03ce0a580f381e629c61ef8a1694d729ac5724a6d816629b62938a6d95c629b64258ae094d7212c3814a538aea1c7251dc10b1477031450b49d39052274e0b489d38976274e4e98a3b95c628ee1f2802a93a71a9457b40a981520ee24c5c6ab15ed1d36571874d8996220a27dc57b09f715f427dc4fb0e991a9e4bf898a8cdb19b43fe4027804e3532039c07313a504ae63c812b98f604ae06b812b82562ba21f2c3e515fd05960b286a795c61a9e3538a3b82d22bb230bc6030c2d267e4cf8b008033032400c47038e062b8a496c18b1259200e551880290af215c570436786ce2b921a4c34915c5263e5298ae28fe302cc51d46a98d521fc2393c72715c50f8e1f181b8925f02cc4974927924e2ba2425c98f15c92016488884a8ab7174c2ad41ff83fe201219ec49906791f162ba87c493cb27945764a1394262bf24a8c95115c51c460c8871088ab1b4c22a45918b222b82534ca370d61299e0b5871c94c708e415a4a6195d629861608a618a6a0ad252dc53b0e39296612985ae914f27ac4534a578d52295e0b18a5294373a1450dce871437286c7404a559efa29567c68796848b09142dc497b9ce625ee737897b9d1225ee742897b9d4a25ea239c94f08e5294e30a8a538baa167a528c18d15c119de1fc86778cee2bd2527c6a5149f251c3fe4a4983161142031c0630421291e5768a478fca20c251fc44d147f27142604a3d960228f616883f6894f129c57e40c582020316062810a917322e4574444584ae111622287a6947702dc51dc0b11477252c3bd4a398b6e11da516c6eb144b11342d74a1f8922131250dce7f143725cc31c497b9d4225ee1eb897b916225ea19dc33b14372e9c3fb4415887a10524bdc9d912f725ec50dced109d91a760c4869c822f113441740df822e037a50cc3d7143313b450cced111631df4458c3d5116318dc74d479f86f61e7e5a7871e8b1317dc3cf458791622ba2292c5890a4b161c29243f58d920fd250bc05306291c56572871593e21c52150c2a1142f07b418f42578f4a095e12b87a6942b244457e47f18996170a0b8c7f102e305c44084a139056284e5cc882e941f05a4507c16311a1282e0aa8a0b82a60fea504c6bb14130ee408144f795fe13de1ed84f6940f2b8c503c55f140f052c503c3df0bc113be79084ef89de3d6200bcae1002f))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc02fc7a700bf2bcc02fc0cd00bf291402fcb0100bf292c02fc42500bf096c02fc4dd00bf017c06cc92301b316bc06cc7c501b3270c06cc0d901eb29fc07ac6ab15ed03660e580d983a6036613e80d99142036657b80d98d56036641880d98a92036616080d98ffe036657580d98e7203660ab80d99356036630980d984c21112066c9a515f9017e12e805f884a017e080805f820e017e44d805f8f4e017e579805f81f2017e57e805f8f6e017e12a805f84b6017e26f805f89ba017e2ba805f8b6e017e522805f949a017e580805f95ee017e48b805f8b5e017e3e2805f9386017e207805f8092017e570805f835a017e02f80cd850203360e980cd9142033622980cd8b06033624880cd893e033622c80cd834e033606680d980a603662d580d987ca036607a80d98a92036618a80d98d4a036606c857795c615de4eb857782322baa066c2af019b275c066c629019b03342bbc0d90aef0c542bbc0050aef0c5c2bbc8430aef18742bbc6b10aef0f942bbc945028d114e2bb84c8835b041c0d6c7b7035b29fc0d6c3f7035b1a040d6c6a5035b1b040d6c453035b2b8c0d6c5a5035b051c0d6c951035b032c0d6c0cd035b0df40d6caf5035b275c0d6c1ad0cf5228e13a87e091371e9c44dcaf311372bf444dc7b7113715d444dc5631137245c57b40af960202be3f280af85a202be51e80af8d82169204cc00501330264057c3db015f046c057c317015f02bc44dc73d0fc1047e4f7811e8f4f10943d3cafd0f4f1edc3d3c25b0f4f09743d3c4af0f4f100c57b442584b6109621287a795e61e9e22587a7809a072a257c7c5095d1b0607b86c181ba285a212cafd084b1edc212c25b084b1094360c1d30d831f14360c91715ed109657e84258f6e10962ba8425884a1b062b186c1922e2bda212cafd084b1094360c91715ed109657e84258f6e109616c842582ca109607c842584aa109612d842589ba10962ba84258b5e10963e2842588ee109653c8425938610960e584258b6e10962798425949a109645084258d02109622c84258352109615a84258e7210963f284258f4e10963ff842582ae10960be842595ee10961c8852c82af1e1c0abc043129503e657e80f98f6e03e612a80f984b603e626e80f98aea03e620580f981f2055e0b28157884a055e579815782ae1b0635786c190621b064fd86c18b5e1b063e286c185721b062b186c194f21b064e186c189921b060e986c196021b0622c86c18ffe1b0629a86c194c21b0639c89aa82af10940abcaf302af2bf40abc7b702af03e40abc2d902af09540abc25b02af13740abc57502af2ba40abc6c102af055c44dc5d71135055e0ab88a38992228e4fd87c491370e2c44dc1d3113716dc44dc44d0b711b0657e86c193f6158a212c25b10b50b663db82d9936e0b6616c88dc81f303e4212caf3084b096c42d43b18bae08aa07cc3b101f32bf407cc7b701f303e4212c25b084b1374212c575084b1b04212c923084b1bcc21246c18f8a1b0626486c183a61b062b786c182ae1b0658086c18bae29c2212c3b1084b2bf4212c7b7084b03e4212c553084b096c212c25d084b15d4212c107084b1094360cae90d8309e4360caf70d83245c360c7c503a5109621286c18f8a1b0653c86c189921b062b78b00884b2bf4212cbab084b267436043b18aea0ec61d8842591462bca1d8cafd07631edc1d8c0f90763096c1d8c25d07630ec4212c9b5084b22f4212c04d084b226c212c425106d226e399889b88f2226e109889b83aa226e0e5889b80fa226a1d8cafd07631edc1d8c25b076112be02681ca87632bf41d8c50f07632c9c1d8c7c5039503e62a980f995fa03e63db80f989be03e612e80f98aea03e61d880f9895e03e607c890f921e29f635d8a7d95d229f63578a7d94fe29f64518a7d95e629f64da8a7d81d229f651d8a7d95ee29f63528146936b013408048a395fa228e3db88a38ac6228e48b8af681f321dc07cc0f9114729fc451c14711471a9457b44af876212be57e84af8f6e12be12a84af89be12be12e84af89ba12be2ba84af895e228e57488a394fa228e4da88a38d76228e23b88a38a72228e2db88a2895f15d4257c25d095f096c257c553095f2bf4257c7b7095f1374257c6af095f29fc257c4af150316bc540c7c515030ae4540ca7915031324540c85b15032c04540c49115032bcc540c535150321c4540c9c315032bac32fc46b10e512be35784af881612be57e84af950212be29a84af95d612be32284af95ee12be35284af922212be48384af828e12be32f84ae95032bf4540cb0115032914540c46d150325b457b4a7d820e29f61458a7d8a1e28e21d8cafd07631edc1d8c2550763137c1d8c575076322f41d8ca7f07631abc1d8c87707630ec453e4a7f85ea20c253ec47714fb16dc53b46598cb22ba2538ca7915d1249635d892594e22492106c12f041929ee56e8af694f32bf453cca4514f32b4423b4a7795d229de35d828a8fff18ac3ffc45909910cbe4608af68657058c1f842e9865e0ba6195802485b30ba416cc16505b31edc16ccad105b3051416cc9b705b32bac16cc7ff05b30b645744a75926e29d64a58176914322843174a538c2a294e0218ae093b711342d749b782ca26de17488308383051457541bf838206fa19dc33b15e5269e3528af68d73010c35cc04d0d71) (ReplayFast.packedGroup 6 0x27e2db809f8a62027e2c1809f883e027e239882080ab059402ac26100ab2bd402ac05f00ab2bb402acafd00ab096c02ac4df00ab097402ac09f00ab015419bcae5066f202c19bc6e30d79027e2ba809f84b6027e249809f95fa027e57b809f95b2027e257889680ab059402ac16300ab27ec02ac97f00ab2bcc02acae100ab011c02ac2fb00ab0f1c02ac02900ab01bc02ac59f00ab182c02ac50f00ab2bdc02ac57d00ab2b6402ac90700ab015404fc8d1013f134404fc337013f001404f445395ee114e249845382ca114e130845395ea114e02f845395da114e57e845384b6114e26f845384ba114e2ba845388a613ce4f284f38a4213ce58084f395e613ce56784f393f613ce33685ae88a72bf4229cad908a7114c279c8cb0b5d114e0b2845382c6114e4fd8453920e114e48e845395e6114e39484538afa114e22984f38d7613ce00284d089270594249c05f09272bb4249cafd0927096c249c57509271d6c249c76f09271eb4249cae90927058c249caf709272794249c85b09270bcc249c32309272c04249caf309270524249caeb09272b3c249c9fb09271084249c4890927206c249c59f092719b4249c953092701bc249c82b092714bc249c84909272904249c80309271ac4249c841135512264f2848996021226567848987ca12264a2848995da12264f28489897a122617984898646122620584898292122657584898f8e134a229caf708a72b64229c59f08a7126c229c06f08a72bcc229c04d08a70f1c353426180be0986403826180be0986576826182c609821f5caf707d705941f5c3eb08a723043fe44258a7616aa189c31706271944189caeb06270b04189c5350b490b6657b82d9959e230a157c91715e5098613082af80be0abe57682af855e0b6616c83138ede0c4e57b8313928e0c4e52b83138b3e0c4e570831380de0c4e2ee85a285b30abc16cc26105b3017c16cc25b05b315d416cc2d906270c4c212c42508a7167c229c94715ed109612d82f8881f0aec207c2c1081f1afc574431385f20c4e576831395ee0c4e4a383138d0a0c4e179831395ee0c4e30d831395fa0c4e17f8313941e0c4e2d7831392060c4e4b5831392360c4e268831395d60c4e13a82c285ff2bf417fcacf05ff2ecc17fcb0105ff202417fc2c905ff0b0417fc96f15d10b6613082d984b60b6622682d985f20b6616c82ff94a6072a16cc2d90b3d0be603782f98bba212216cc94715ed0abe02f88068503100c57b426180be09860b2880683f30bfc0fcc2f90fbd017e57e805f80be07e656e8af6835b2bac0d6c121055d069e52683ac82fb223457e41578a6216aa07ccb0101f304a407cc5310d0103d657580f58fca03d639c80f58c8a03d618987e0815f25241d6409993e622a202fcafd00bf1edc02fc09900bf096c02fc05f015f12bc579405f80be02be57480af89ba02be57e80af8f6e02be04c80af8f8a02be12d80af83a602be2eb80af801202be0da80af839602be00880af815e03d62ba80f588ee03d615c80f58b5e03d607c80f584aa03d626f80f584ba03d64e280f5915603d60ab80f5926e03d602480f595c203d637d80f582fa03d652980f58c0e03d630e80f58bae03d60d480f58d6603d626080f5899203d607a81a782d2069e20f81a78922069e24981a795ea069e58081a7834e06b641e81ad948606b61f281ad8da20c5a0d3c01d034f051c0d3c05d035d055e574815783a6055e2eb81578012055e0da81578396055e2db81578f6e055e14581578d76055e49b815795c2055e37d815782fa055e30e815682fb2b840bec78702fb15440bec1f902fb2bac0bec59702fb05a42044157800a055e2db815794a6055e303815795c6055e18b815787b6055e5218157828e055e36083f6815f15d4057cafd015f1edc057c099015f11dc057c5b7015f1f14057c05f015f0954057c25b015f0b64057c28b015f03940e540a586da2c0a04cc25b01332bf404ccaf70133245c04cc85b15e5017e07c805f95fa017e3db805f84aa017e12d805f89be017e12e805f89ba017e2ba805f884a017e3d3805f95e6017e066805f8b6e017e522805f9602017e02f80998fca02661688099815e026615a809989e6026622c80998132029649180a58de6041a04ccafd01331edc04cc7c503a5017e44d805f95fa017e2ba805f8f6e017e3d3805f95e6017e066805f948a017e526805f9496017e2db805f884a017e07c805f84aa017e12d805f89be017e12e805f89ba017e02f80998de602662d780998f8a02664e1809982ae026627980998d0202662448099868602664558099839602660e98099926e026606c809981d2026645080998352026622c80998102026657080998d92026615a80998e7202664eb809988d602663c3809982fa026652980998c3a02665718099862e026604c80a59536029618a80a5935602962f080a482af1bcc0abc7b702af072c0abc1d302af24dc0abc01102af013c0abc04902af2b840abc0d902af1b240abcaf702af05a40abc157034f16540d3ca75034f166c0d3c787034f210c0d3c863034f2bd40d3c1e7034f0c5c0d3c0f5034f24fc4f141578de6055e52981578c0e055e30e8157862e055e07a815795ea055e41e81579176055e11486d081eb2b8c07ac95101eb0f8437f40d98d6621c202fc89b00bf2bf402fc57500bf)) (q (ReplayFast.packedGroup 6 0x1e241dec001077b13b41dec3bd07833b441e0c6f707811d6e572875b8316102225ac4b515fd16fe4f685be8e2b245c41546ff922e158a379cc9300ed0fe62bb83f88dc31a94370cadf106d106634784188db7079436dc6e115c919de03986778d9a19de4678677864a19de2bb86779a6a19de6a486779abe19de34986779b5a19de6e086778e7e19de1d486778a0e19de1df86779a6219de6a286779ab619de34886779b5619de6de86778e6e19de1e5867786ba19de730867795d619de6fb8677823a19de3ab867780ee19de1ac8677865a19de72f8677877619de73a86778c1219de7448677873a19de7528677874e19de0008677875e19de1cf86779d0a0fe67508a18822b2bac08ac1150b490ede23583b790ba1b6a00dc02700370edc00dc3f900372bac00dc01b0cef27dc6b543f9804e0fe61db83f980360fe60f28d68804f01cc013cd3d004d0c9633b832595e60c961fc8325864a2bd21dbcd63076d0e4657b839192a60e4236ac80b0dab083c36ac079125501ce03986cd99e21b360b28cee8d7f15dc35fc8cf0d7f36cc35fcd5b0d7f0e8c35fcdad0d7f370435fc73f0d7f1d6435fc35d0d7f398435fc3bd0d7f397c35fc3590d7f1d5c35fc6090d7f1cdc35fc3a112cd0c9619286bf93522b8235ec8f515c11ace2bb86b39cf21ace74686b38f161ace46786b39b661ace1de86b39d461ace72f86b38f121ace1ac86b389da1ace3ab86b39da21ace39b86b38efa1ace6de86b39d3e1ace6d586b39d121ace34886b39ce61ace6ad86b39cd21ace6a986b39aa21ace16988e88d4f2bf4353c91714b119ee2ba871c8ca327643cb4649849a0c5a177c14905df1f9417746299e2218a62398f128bc31984575459b9cf2166e746859b9d1e166e73f859b92e639ca277cdc10e7d0f463ca83d187a213be79184ee861b211c186458988f21c722c1c1290b0703f42c1c7a30b071e5c2c1c8cd0f1d15de7668577883e3b2a0f9c87903e707cc15a455184d2015215fcaeb057f0afc2a8c7c70da914be574852f949a14be10d852f841214be3d985888a1f23bc287c1c9062d13ce57e84f38f6229e2257cae9095f1aec45c4191832212be3668ae48677013419dc04f067502be57180af8b3e02be057854a89272bb4249c8310927291c249c7ed0715122657284898e0e122637a84898e121c52234c02b106d114e4e28453809a2bca1e3c733100d0f0673783c18efa0f067458e9e873314d438e438d8de60f021c3c2c912e90cde399883686272b5c58042638f5211a2130c8870b5509760748996813f2bac04fcdf5013f27dc47c405f95c6017e4a3895680ab015402fcae300bf017c04fcaed013f058c04f4221859208864ad8ae884172bac105c46b0417228c4d541a78a7a16aa04fc05f100d015602a809f80be201a02ac49300ab059402ac26100ab2bd402ac05f00ab2bb402acafd00ab095402ac25b00ab137c02ac25d00ab137402ac57500ab015404fc09f034f058c0d3c9fb034f08840d3caf3034f0c8c0d3c337034f069c105c263041716f4105c06f04170bfc105c20b15c9098e574826384c60c4e1d68313862e0c4e575831380060c4e328831385760c4e2d283138a760c4e29e83138bae0c4e18a8313913e0e1a0d3caed034f2bf40d3c323034f0cdc0d3c9fb034f2bcc0d3c163034f05940d3c38d034f1f5c0d3cae1034f202c0d3c06f034f08840d3c313034f16f40d3c9cb034f1e1c0d3c3ad034f069c1ccc6d3073308ac1cccaeb07332c041ccc8a1073310241ccca45073306d43d0438d95da0e3657e838d86460e3619b838d93f60e36579838d84420e360b1838d82ca0e3617f838d86260e363c3838d8b7a0e36364838d834e0e36570838d96020e36023838d85f60e3657e838d948a0e364fd838d8a1e0e3657b838d959e0e362dc838d889a236219bc4d1066f24fc57b4323920e2bda189c76306910bfe03782ff8ba60bfe43583c6834f098c0d3c3ad062503ce20580f2813f017c04fc575013f2bb404fc493013f0bcc04fc055013f0f9404fcafd013f2bdc04fc945013f16ac04fc09f034f102c0d3c44d034f178c0d3c7c5034f2c040d3c2ff034f0b24324409f80aa027e02f809f95da027e57b809f928a027e49f809f87ca027e249809f95fa027e2ba809f85e6027e2d5809f8816027e04f81a79602069e56781a788ee069e1c681a7948a069e18b81a795d2069e19181a795d6069e3a18488813f102c04fc05f013f2bb404fcafd013f15d404fc2c9013f0b0404fc56f013f2ba404fcaeb013f132404fc51d013f069c1f44055892601560b2805584c2015657a805580be0156576805595fa015612d80558aea0156229805595d2015602a809f85e6027e290809f95e6027e4fd809f82fa027e04f8337866e0e662ad839982c6167a19bc05f066f2bb419bcafd066f096c19bc25d066f137419bc575066f2b8419bc7d7066f010c19bc1cb066f075419bc029066f178c19bc14f066f020419bcb01066f0c6c19bc2c1066f002419bcaeb066f10441cc409f95fa027e130809f95ea027e290809f95e6027e4fd809f8926027e0b2809f84b6027e12e809f89ba027e2ba809f94a6027e30d809f8c0a027e30a809f8396027e0ea809f8052027e226809f8bc6027e0a7809f8102027e404809f9602027e57b809f8636027e26b809f89d6) (q (ReplayFast.packedGroup 6 0x1b6305806d817e01b657a806d8c1e01b6570806d80da15c62b8860195fe18061f0860182c6157a2b8caed0ae32bf42b8c60f0ae32b842b8c0bf0ae32bd42b8cb870ae318042b8c86b0ae319942b8c3ed0ae32bfc2b8c3e10ae315c4309c4bb0c272bcc309c9230c270334309c5af0c271134309c6131103236c375486b95da21ae57e886b95ba2bda1c1c04707051f5e0b287d78d56201a06fc66101bf250406f466f94c62baa332c6ab15ed15c62b88af48c272b94309c18d0e2504a6756812995ea04a609486138682184e252888686170c2c012422995d608a644b82b284431824110c35904430e74110c85d04430e9c110ce7504430ebc43540bf95ee02fe05f822182ca08863558806817f1f5c05fc601017f184c05fcafd017f226c05fcb01017f199405fcaf7017f2e1c05fc221017f24f405fc91d017f02fc114c60f04532b84114c2290cdf107c337c8bb0cdf220457946658fae19960b182f4838b11bc0e2c66f038b144c0e2c1c50cc9220642c888188962202318cad70c61226e57b889b923a0b6244bc237062922161588885810616923ebcb870faf2bb43ebc7d7110b225c442caf7110b2bf4442c91d110b1f14442489795ee225e56e8afc8f7b1ef438d47d795da1f5e57b87d78d561f5e05f87d78c1e1f5e57087d78c261f5e30087d7912e1f5e02187d789821f5e26487d7883e1f5e3eb889b9602226e28a81ca8faf2bdc3ebc4390faf230c3ebc7d7103d225e57b889795da225e56e8afc911b218c446c691111b0e84446cd69111b07943044887877a1e3a2cecae50b3b01ac2ce48818a2a130a435ce8f07f102663658098801f2b84007c791001f1e74007c00f10d7004c58143f9873e0fe674583f98aee0fe675283f980020fe23decb830d111ece003831a8f1b112c579407d80fa1e3603f82b48b3b1674572477d8eea210a16ac66305ab0b544eb46518ca2192a3b7c35d0bb51b366a986cd91d2354235fc69110c51ace57586b38fca220231ec077065918ee1ac885c8c6b101c107410f821e052a192cdb3064b0ea4192c507064b0efc192c073064b3524192c7cf064b34c4192cd45064b3584192c3a5064b1794192cdc5064b006c192c74f064b0f3c192c697064b2bac192cdf7064b0474192c1e5064b1d74192c077064b1da4192c32d064b147c192c3bb064b1f0c19245e18bc232aa2fbc6090739170e035880a8a3b1c6c28ec7bd0f050b86359878e817f2bdc05fc0bf05c32b6457e422984520b8641082e185920b8657482e184da1472114caf704530c5c114c22905c324244104229859208a65748229862e08a62fb898c817f2bdc05fc0bf04530b84114c77d0453170c114c2290c6b059431ac6ab100d189657b8625927a189640e862584ca17c22e1c6130b8718042e1cb010b8718f43d942e195ee0b8646082e1817e0b865c382e18c160b8630982e18c020b8605b82e18ede0b8658082e185a20b8617085c38582170e16485c395d6170e57485c38e72170e11485c382ca170e31d85c38c6a170e2af85c38296170e33185c387ca170e40e85c3849a170e18b85c38cc21476133851c84530b04114caeb04530b24114cae904531ce4114c2d104532bdc114c8c104532e1c114c61304531804114c5c3045308a4312c9090c4b189435f45c38592170e57485c38f2a170e40f85c38b861b36479851c85c32bb4170c2e110611afe4698662864b0c9435f46b3864a1aca04fc8cf013d15de1928a1a877f1b341df43278aee0c9a0cdc8cf03371b340cdc325033505be366816e824b1b34092432d8d9a0cb2005c325001518e619286388eab15dc3c640bd919e02f636680bc873f0c941cf434d919e0d36366834c8d2f0c943aa439d919e0e7200dc01b0d2f233c34b4509919e142600d850890c7233c6d5485d864a397a421c5771d9d009e0138d6280e701cc69b47cf804e359231fc8cf1b5917964678dae8bb70c94730451f864a398a240c5771da1118e2bb8ed287d301cc69a40bf8c7e02fe57b80bf817e0fa603783e988c60fa63be83e990ba0fa657283e993de0fa657b83e995fa0fa656c83e995fe0fa648e83e9970e0fa630983e98c020fa642183e991a60fa658083e98bca0fa63e783e994260fa629a83e989020fa64dc89c8817f18fc05fcaf7017f2bf405fcad9017f2bfc05fc601017f184c05fc60b017f1dbc05fcb01017f14d405fcaeb017f14c405fc91d017f183c05fcae1017f2e1c05fc0b7017f217405fc8d3017f0fa405fca13017f1d8405fc9c5017f2bcc05fc047017f02fc28fc2f30a3f147c2edc62f0bb7175c2ed476f95ee1dbe460876f816e1dbe3b788638f66218e1f2886382ca157a42ec16510bb22f4178477d8efa2bb2421caf710872b4c3d948038306200e0cc831a8fff14d432245e1995a178608e85e08fdb1dcc1bd464984ce19223d9caf70f6723043d9c7b309d91f5e48482288f6708a43d9c909118518fe57b863f8c7e1ece1f285aa8f4f06340e54795903e1e562e1879584ce0c5a31fc2f30c7f2b7c31fc8c10c7f18fc4ca477d8d561df65c3877d88c622da3b7c4390edf13b43b7c63b10391d8e02a845e89db13b457b458f80f2163e03d82b489db2b4c2c740bf95c202fe18180bf83320092055c0ab017d0f0657483c18f6229b21dec577077b39e41dece75077b3a3c1decea3077b) (ReplayFast.packedGroup 6 0x18641dac7490a8903de07b8af481b7036c18a437198f20dc663d837193aa24c21b1c0dd06c7039c51e40bd9ebe02f61b880bd88c602f66e280bd8e9e02f66fb80bd8eba02f625580bd9abe02f61df80bd9b8202f639f80bd8eb202f63b780bd9cf202f674680bd875202f657580bd823a02f603b80bd876a02f669880bd9a8a02f66ad80bd8d7e02f66de80bd8e6e02f63ab80bd8c7602f673a80bd9d1202f675280bd8e1a02f605e83638c020d8e3048363873a0d8e1d38363875e0d8e4ec83638eea0d8e1b186838d061caa3e9c3e50fa70f842f847cf87da1f3e41b87cf82920eaa3becae50efb0dec3bec32b02d11d562eb85128d2b114c0e541a78d76069e4cd81a68d270f9431fc41b0c7d13961ed84e48ca3010c456463f95e618fe22585488aef107c294447b88f211ee23d83fa873f0e7c2bb44818d5612063dd8830876f0edc240c85508d50f563288b0087a721ec2f943ab82c60bd21a8c3d506a312041a8cf2306a30d441d5c77d07570eac1e945e5883e1ff21f9c3f30bcb000c239451f92da138a07bc0f715c102b6056810689f32bf427cc7b10dfd12063aa84f887a70f4c42143a58f9e0e92013c0270c7d118e3e7863e80e701cc6a543e980e635221b8c3e91a9104960928370865b0cb41b843d787ae118a1eac3d509010d7e1af851e874b0e942f2463f8d2a17921d1c3a30c7d0efe349863e876b0ed41df476986b6152215ac2b515d518d631a8ae48e0b1ccc40544fb89f62c022b8c57115ed1a4646e8ae481b7036c5804019923a1c12006c00d003119de5278af688332b5c20c45258ba614922edc94115d9043e0878ae288d31dc42344425884a2bfa202c5750809046608c8aea8b87171c4db45078aea26ca0a0c14115c50e4e30e8804867b06d419e41b987ca06e21aec57507250d666a9835983d2354205ecdf7017b009c05ec695017b179405ecdc5017b2bac05ec11d017b1cd405ec507017b0efc05ec073017b34c405ecd4b017b357c05ec693017b18fc05ecdc1017b1d4405ec75d017b1da405ec51f017b351405ecd5b017b1a4405ec863017b36f405ec74b017b1d6405ec35d017b176c05ece79017b3a3405ec737017b1d5c05ec359017b217405ece75017b3a2405ecea5017b170c05ec01b017b1d9c05ec697017b1f0c05ec001017b19dc05ec0bd0fa7107431447af83ce22ca2cdce8d0b37166c74043a18742218a0d8c43903611e2e0b2878b82c620b23c4cb010f1329143c4c9d309c508c611887898bce161a386c78908c512ae3b4851e883b1074570434186820ef220cc6ab08331ebc1e143d191620f4620c83d0856f356c15bc2b704410f0e3f78836803f12ac00fc01f0785199e5808667952a186658086198ff2186231bc7ad0ccd025604a8637809a18de4518637814e2822000c78b0003000431bc6371d45149603785258bb214963e98af4812f1c3404bc709012f2b8404bc5250b2d025604a8097812e23d605a80688b1b16345704633918e18ce18b863398f218ce3198c7a919f27f423b4775873e1dd62bb87759d161dd675087759d361dd645887758eea0f4624083d190860f42245caed09171ea424542e385c6233e172857e90d724f4435c943062d20063618a0284432bac110cdf504431b34110c75704410ade47a87368233046415bc1e1056d17d6532899e8a832bf42a0c3170a8327f42fa43bb93fa233a193c32d064f0d64193c3bb064f2174193c609064f39d419342b5880e0ad615a831a821f057408742b58a820ad2078ceab01e303c44354613865a184a18cc3191001170e3c485c387ae170e31b8e9e878b2b941e2c1930b8502f623180bd833602f605e83c59d0e0f1675083c591620f1620c83c589020f1642189f881ef01141e240ed81da03de07b814692a30f943fe49499a5225264508d26894b292457241299d5a04a63c58129894a04a63c7812995ea04a64b281289023141c1df434595fa0d164de899081d303a41a247f790221fde5bb87f6908b270c422417995fa05e63d8817890d73a541de432790d60fe20b9c37d02e504a60948327864e0c6a456c8ad15c125063d88a46915b0134456c04f115b114c456c8ad15e518f631e83ba921f1db423b490995be2bda47ccd5b11eb1afc6de45a18e66168657285a180d61682479caed11e71edc1f6486b90d60eba477caed11df1edc1c746258c4a2bd2447c88f056515c657e8571922e15c246ec06b1195234e29d8976919f0c5c466ca431425232e57288cb831a202a3d3c0430f4d230e0b288c382c620c233fc67f15c922de0e688b7839622de0c785d68dff1bfc57e48a3920a228e0658068913f2bb444fc7ef113f1ea4418489b81ca0a3a142c2850209225e01f88978366073224ac37d110d05e652280cc82e72b840b9c3e502e70f840b9c3db02e70f7c0b9c41b02e7221c0b9c95f02e72bd40b9c6bb02e71ab40b9c83d02e7042c0b9c81502e7013c0b9c49502e705e40b9c20302e71fec0b9c1731609221e1f2881c838b010c0e2470b88722612029c90500a7014c03444898e1612221c8c391081922064b28881800618a207cc0fd01f108a6575822985ae08a22fbc5f7075d21ae1ce83a68ccb175c0ea4613877617de2fb83a68c1f195c03b4601865a0eea2b8caf70ae32bf42b8cad90ae327142b8c8c5017f1db4509406d816e)))) (q (q (ReplayFast.packedGroup 6 0x1e9657f87a580aa12e219fc33f1601161e3d2858782ea161a366c06f0d9b174c405435993be0d661ac8ae486832bd41a0cead0681028e20180a38032028e05186ba856f37d415bcaeb056f1b3415bc027056f371415bc74f056f1d7415bc4ab056f006c15bc7c1056f1a5c15bce79056f1dac15bcd3d056f232415bcd45056f180415b412395fa048e5808123843a048e483812392a6048e09188ff948623fe2a388ff941a20fa47cc0551b651d6e656875b91fe32aa2d9c4310eb502ee18480bb817600922d6c5b30b59183e1d4860f9022183e698860f9a8a183e6ad860f8a9a183e0f2860f8c02183e3078aea87971d641e5c3cb11f337d447cc73711f3079447c41b3807e06ce0d981cc93db3a2c4f6ce8913db1bdc73749e387ca16aa4eccaf713b32b8c4ecc94713b322ec4ecc5dd0a09275e02189d7900619922e0c0cb0b81275657189d58d1627564a289a893a72a5c26940f187b203c24e5c97b160127263db8afc8bf72bac2fdc1cf0bf71a6c2fd496f881a25be57b896f92a625be575896f8a8e25be268896e8bf70eb42fd49bb938226ea4b7c1cf12df1a6c4b7c64f0bf509c6026827195e609c6021827195c209c641e827185ce09c640a8271915609c6138896e938317744e0c5d51383294457249b78d920e024bdc97b15f926d629989b187b214324bdcae912f725ec4d8caed13630b2417949a995c626a618b89a9927e220a4bdcadd15ed1d2e579874b9cfe1d2e42f897a8c7b1cd431ec8110c7b0fa431ecd5f0c7b0efc31ecd310c7b351431ecd5b0c7b1afc31ecdc30c7b1cfc31ec74b0c7b373431ecdbf0c7b0e7431ec0d70c790c9e6fa83278e6a0c9e408832787d20c9e07683279abe0c9e1df83279b8e0c9e69883279a8a0c9e6ad83278d7e0c9e6e183278ea20c9e3ae832789560c9e28483278ece0c9e34b83279b7a0c9e3a583278eb20c9e3b783279cf20c9e3b583278b360c9e57483279b9e0c9e06b8327813e0c9e03b8326934b258c1b5490b95fa242e526890b9216202233bc4c10cef10ec33bc42f081117de57585f79bee17de0f285f68c1b2bdc306c8c10ced17f62fe860c87872b441e1499f892213224c1c98315c5234e4698aea93070eb44c1435595fe0d56357871c82b305641aa499d82da0d524cbc5d7132f11644cbc16b07f5264640589918042084a4c6c9f5131b2324574406380c62b922cdce790b350566313815982b21312428caf310a323143fb48138322204e3e281ca8f6b2bf43dac7b71061097e18b825f84be220a3d4c7a910251b763da86dd8d5620c2358c8510d6117ee3a185fa876f04e42eb40b58dba02d657980b5876e02d2422ca35108b0a6442240b591561fda053c0a7016b02d42214989883e262646284c08e33245c38cc9c50e33231438c4853967e15f241ac853106b1f9441acb8f1069135656b84d4930f2ba44c3c46b130f292c31049778f6e25de364897795c225de0bc8977819a25de5748977948225de0e28977801210420a1c14312ef0aac107497595fe25d6298850c92e703e44b9c43d0cc9190602786418c82040232fcaeb0cbf0d1432f496f88ae1c0a093c06f024d25ae097820e92cf15d44b3c0550f011a4e57f86938d2616aa3ffc40b0fff10e43ffc43f0fff1ffc580495b8872256e435881e92af2b944abc68d0811250e43d89438e7225060158786927705a457049318aea24c602a877a924f3aac38648f5881629ca409c5751027015440947bd80aa1e0231ec63d0c1108be1cf822e86eb1ef4572430b95c20c2e0cc830a814b0dd405248d993122362478c0b711e302cc3bd48ed91561c0a470c73d11c3181c3c244018c5e1006003840091b32b9446cc68d1015111e57284479016111e1078447888e1a3244cc99b15fd09562da825584aa0a2a434c12f0b4d0bee57982fb808e0bee17d88d88c27010c309c0550c2724dc309c43d14d50ef629a8872875f066444c400b804e002e6e2800b8e9e002e3ae800b87d2002e6af800b877e002e6e0800b8e7e002e3ac800b86be002e00d800b8f82002e00583af8ede0ebe73c83af8ed60ebe19683af9a8a0ebe6ad83af8d7e0ebe6de83af8e6e0ebe3ab83af8c760ebe73a83af877a0ebe74783af87f20ebe43483af875e184e4fa861291bb0e9426444f591e213d2467c30d0e31023e04788e09167061c459c1a10635092e12587f691630644458c18b0f0906c658081b18e8206c63a181b0915b0ae423542b192762bf2100c12f04030804158425584aa1e0a43dc7a90b31081610281d28c431884574442d885a2ba2431c1910395217635289868fef1fdc579485584722baa1b1c363111d201657e88058e7a201640288ce9087013408048138e721e02402ca4d100b1cf418b47b38b9e204a0bccad102f11e8e4d08af48eeb271c236474989ae1312367c9c108d908d636782348d832b6c2b143e78b6e20ba1eac3d507cd160e2c183e68c97192c1f342cb8f460f9a0f3c1e705951a3e52588e880af015c0a546818b6e1a065568680874b074c1d2c1cb074b022447643518f6623a2117cea106a103b66af83a4815b03b4056c6c1015b02b418a422d87b608b6299848681b714d406dc22d01b708bc06d43518d1e0d422f2c7290bc91cae4d0872b93de2bd2341c3e5097118664d88619935e0c7a1dacae9076b2c041dac927076b) (ReplayFast.packedGroup 6 0x27627a809d813a068e0c881a38e0e068e38481a392ee068e3af81a383a2068e2c381a384de068e38781a38b9e068e4b48622813b206404ec80f013b110404ec6a5013b2bf404ec819013b208c04ec80f013b2b8c04ecaff013b245c04ecb01013b033404eca37013b10e404ec4950ee9022e2ba80cc80bb2bdc02ec6a500bb2b8c02ecaff00bb04b402ecafd00bb245c02ecb0100bb206402ec82300bb203c02ecae100bb1b2402ec1a300bb15d402ec05500bb24c402ec6df00bb187402ec43900bb125402ec90100bb206402ecaf700bb1a9402ecae300bb068c02ec57500bb1fc402ec16500bb208c02ecaff00bb04b402ecafd00bb245c02ecae100bb1b2402ec93100bb187402ecb0100bb015402ec6df00bb10e402ec49500bb007402ec14700bb17c402ec73300bb14b402ec16900bb1a7c02ec6ab00bb16dc02eca4300bb291402ec31700bb2ba402ec00500bb225c02ec09500bb163402ec09d00bb28ec02ec6bb00bb013c02ec04900bb095402ec39b00bb0174045458d95ee1636352858d95c6163657e858d96021636522858d95d21636355858d82ca1636570858d9032163657f858d8d9216360d1858d9262163630e858d80aa16362ba858d8dbe1636521858d862e1636002858d812a16362f8858d912e16362db858d8fe21636411858d825a163648b858d8872163624a858d803a1636399858d84c21636296858d82d216363c1858d8d3e1636080858d820e1636320858d80921636067858d8d76163626d858d8bae1636146858d81160e6e570839b95ea0e6e41e839b90d60e6e1cd858d8ff616360ff881483472b840d1caf703471a940d1cae3034704b40d1cafd0347245c0d1cb01034720640d1c823034716340d1c1a3112116362ec87a283472bdc0d1c6a503472b8c0d1c5f103472bfc0d1c6ab034705940d1c733034716340d1c04d0347068c2cac1a90395068e2c681a395ee068e35281a395c6068e57081a38d92068e57f81a3825a068e57e81a3922e068e58081a39046068e40781a395d2068e30881a390ce068e43281a38b2a068e0d1865b8c3a196e21c865b892a27e2308caf70c232bf4308cb010c232ba4308c12d0c23245c308c81907091656433859590ca16522c6caf70b1b1a942c6cae30b1b17c42c6c12d0b1b2bf42c6c69f0b1b20642c6c8230b1b203c2c6c72d0b1b1cc42c6c58d0c232c04308cae90c232914308cae10c232bfc308c9170c232684308c52d0c232bd4308c0990c230e4c308c6110cb7181c32dc4390cb71254367461195c2184657a8611907a1846364861182ee184642b86118c22196e21a81cc8c232bd4308c31f0c23186432d458d95ee1636352858d95c61636570858d8d9216362f8858d95fe1636096858d95fa163648b858d8d3e1636355858d96021636411858d82ca1636396858d93421636296858d95ea163604c858d8726163641e858d8c2216364ef858d89721636173858d892a163618f858d8b1a10e2308cae10c231b24308caff0c23245c308c0b70c2305cc25c45f195ee17c635285f195c617c657f85f1825a17c657e85f1922e17c634f85f18d5617c658085f1903217c641185f1901e17c60b285f18e5a17c639885f1889a17c621885f1887a17c622585f1944a17c63e285f1870a17c644885f1946a17c657485f189ea17c657085f18be2184618d86118686184618f8171934205c630c817195ea05c641e8171917605c62ec817182e21eca2f8ca350be300242f8c9b30be319ec2f8c53b114913d657184f595fe13d602184f5816213d608584f5933612e2096c12d15ed0a9651b82a5922218da137c6cb04df2c04137cae904df2914137c4e304df1e24137c41104df1c3c137c2a504df1d7c2dc412d95e604b6225812d809a04b60e5812d901e04b640c812d8e6604b6579812d889604b6096826f95c209be49b826f82ca09be352826f95c609be57f826f904609be058826f8e4e09be57a826f833209ba220cae909e909be352826f95c609be57e826f960209be0b2826f95fe09be355826f835209be574826f948a09be0c8826f889609be026826f839a09be201826f898209be23b826f883e09be51b826f946a09be504826f914209be40e826f8882065a096c733025b2bcc096c04d025b2c04096c823025b0594096c9f5025b04b4137caf704df1a94137c6ab04df2b8c137cafd04df1844137c02b04df2bfc137c38d04df06a4137c63715d104b657e812d93ea04b60c8812d903204b60b2812d95fe04b657b812d8d4a04b6571812d84de04b60b4812d8a4a04b6478812d825a12ea137c9f504df0594137c81904df2bfc137caf704df1a94137cae304df1aac137c19104df1ccc137caf304df112c137cb0104df208c137c80f04df280c137c41f04df0dbc137caf504df0e4c137ca0904df06a4137cae904df2914137c8e104df10e4137c81d04df138c137c46d04df27f4137c26f0be317c4507c9f3141f26cc507c4c9141f04e444549019602240625d89018b56240636f8901881624020d4c44b035301340d4c095035307340d4c3db035306a4507c261141f1d54507c139097128265808a09927a28260dc8a098dbe15024fccb0113f329144fc4a038e66280e5798a03889613024fcc7750c6d27d642d8af293bf0f9425c48ff95da23fe57e88ff95ba2bda3dbc7b715f9)) (q (ReplayFast.packedGroup 6 0x276014809d81020752045c7330117022c3a4409780a62bda045c43d0dd5017657a805d85ce23b2029c81900a7208c029c16500a71a94029cae300a72bf4029c05300bb0174045c0b3011700ac045c40308ed017602e808b8d4a022e571808b95fe022e57e808b8d56022e40c808b82ca022e04e808b87b6022e0458097816e025e3f880978162025e2ba809795c2025e36480978f0a025e04b812d922e04b6579812d812a04b6574812d8e7204b65758720812f1a9404bcae3012f2bfc04bc09d012f0f8404bc08b012f02c404bc819012f1fc404bc3db012f155404bc347012f2bf404bca37012f0f9404bc053012f1a7c04bc6ab012f208c04bc165012f045c04bc12d012f025404bcaf3012f14b404bc097092904b6352812d95c604b602e812d904604b640c812d80a604b6045812d816e04b6058812d95c204b6364812d8f0a04b6574812d8e7204b657581688117014c045c05d01172064045c8230117022c096caeb025b04b40b4caff02d314d40b4c4770cf504b657e812d82ca100a045c09d011704b4045c6a501172b8c045caff01170f6c045cafd01171a7c045c6ab0117208c045c16501171cb4045c08b02d302540b4c40302d32b840b4caf302d31b240b4c16902e504b657e812d82ca04b6201812d8d4a04b6571812d95d204b639c812d80a604b6310812d95fe04b604e812d87c204b657a812d80ba04b657e812d903204b6411812d822e04b605e812d891204b63c1812d834619ea05ec6d9017b0b7c05ec2bd017b0cec0e6409d89720276029809d8d4a0276571809d903202762ba809d8fe202762ba809d95fa027640c809d904602760b2809d880611da029c05d00a71ccc029c6a500a72b8c029c6ab00a72064029c16500a70274029cae100a71b24029c0bd00a704b4029c44b00a7014c0b8c171040715d4101c7f104071e0c101c55f040700740ff417182ca05c602e81718d4a05c6355817195c605c657f8171817a05c6096817180a605c604e817195c205c6364817195fa05c640c8171845a05c62438171812a05c657481719496068a029caff00a72b8c029c0b300a70154029c14700a708b4029412d825a05c6352817195c605c657f81718e6605c602e8171817a05c60ab8171813a05c657081718d9205c640c817182ca05c60b882038972080e2ba820380aa080e3f882038f06080e2af8203803a07fe26081ff899207fe25a81ff8b5607fe01c81ff893e07fe25081ff95d607fe22f81ff8e8a07fe57481ff8cd222520b8c6a502e32b8c0b8cafd02e32bcc0b8c91702e31b240b8c69f02e320640b8c82302e31cb40b8c73102e311340b8c43102e310f40b8c7c502e31fdc0b8c84502e30c6c0b8c2d302e30d0c0b8c171063d04b605e812d903204b6411812d92f204b609681ff95e607fe29681ff8f8a12e2096c41f025b112c37540bd8d4a02f657180bd813a02f657e80bd8d3e02f641180bd83fe02f605e812d883e1baa05ecafd017b208c05ec0bd025b241c096c24d110d02f602e80bd8d4a02f657180bd95fe02f61ef80bd904a02f657e80bd813a02f657080bd87c202f657a80bd872602f644080bd87b602f61b880bd9d5602f678f80bd8d9202f67c680bd8d5602f664980bd998e02f639980bd894602f671680bd903202f60b280bd9a7a02f609680bd871a02f648b80bd94ca02f652f80bd95e602f674080bd9efa02f604a80bd835602f657480bd9b9a02f66d980bd8e4a02f63c180bd84c602f652280bd949602f643e80bd8f3202f657580bd8c9602f61ea80bd9a5202f619280bd9ad202f605e82039aa6080e36d82038df208d2096c09d025b2b84096c6a5025b2b8c096caff025b0f84096caf5025b1764096cafd025b0e4c096c3db025b0f94096c6c9025b1a7c096c6ab025b0174096c819025b208c096c165025b221c096c097025b2bcc096c095025b2ba4096ca4b025b080c096c317025b1894096c9e7025b27cc096c12d04ab0c7c12ac57504ab01544f042038006080e49988e0812f2b8404bcaf5012f176404bc83d012f257c04bc815012f1b4404bc203012f0c5c04bc607012d07fe57081ff95fe07fe1f081ff95ea07fe2ec81ff872607fe1f281ff8d9207fe22681ff889607fe57981ff922e07fe45d81ff907a07fe24a81ff8fee07fe40a81ff8da207fe12681ff83fe095618b82558c0e165a04ec05d013b2bfc04ecafd013b206404ec823013b022c04ecae9013b292c04ec09d04ab112c12acaf304ab245c12aca2504ab1f1412ac02b04ab0954137c1a30e3909564118255903209563e2825595fe095637a8255877a1c720d1c48f03470ef40d1caeb0347117c0d1ca3508d504b657f812d8df204b61de871c813b017404ec733013b19ac264408b8d4a022e571808b8162022e02e808b8e66022e57e808b8d56022e40c808b9046022e0b2808b89ea022e0e2808b8806022e3e2899e80bb059402ec73300bb2c0402ecaf700bb1a9402ec6ab00bb2b8c02ecafd00bb17c402ec05d0117010c045c0b10117022c04eca45013b2ba404ec1c5013b042c04ec89904c1022e57b808b8d4a022e571808b95fa022e096808b80ba022e57f808b82ca022e058808b8e4e022e57a808b8132022e2f8808b926e022e021808b8d3e022e355808b9602022e40c808b9046022e407808b8e5a022e398808b8116) (q (ReplayFast.packedGroup 6 0x2bf4045caf701172b74045c117011708c4045c7b701172bfc045c05f01172bd4045c2350117022c074c04301d32b84074c41712fd038645c80e1895e038607080e88117025c045c06501172bf4045caf701172b74045c117011708c4045c7b701172bfc045c05f01172bd4045c2350117105c045409d8cca2ba2045c09701172bdc045cafd01172b74045c117011708c4045c7b7011705c4045cb010117017c045caf501170194045c1cb01172894045ca3701171134045c7fd0117206c045c97f0117167c045c68b0117240c045c41f01172b84045c707011709b4045c08b013b0c5c04ec09d04b3075c2934235926208d63e289f0846305c4118cb0104632bdc118cafd04632b74118c0650463025c118c73304631edc118caff046308c411acae1046b010c11ac693046b258c11ac1c5046b14c411ac803046b1f140e542318e6608c657f82318f6e08c608b823195ee08c657e823195ba08c60328231812e08c636482319262071657b81c5897207164ef863e8353064c30941718f6e05c657e817195fe05c657b817195ba05c6032817182e206a604b81a98352071657981c5883607160e28231944a12ea0e2caff038b2bdc0e2cafd038b2b740e2c065038b05c40e2c097038b06a40e2caf3038b106c0e2c7b7038b045c0e2c9f1038b24c425c41a9812e06a63db81a9822e06a657e81a980ca06a639981a990b606a620281a9889606a657b81a995ba06a626081a986ee277a0b8c09702e3045c0b8c1710353167c0d4c3e503532bdc0d4c05f03532bfc0d4caf5035301940d4cafd03532b740d4c7b703532b8c0d4c5bd035306a40e2c4bb145906a647381a983ae06a64b3841682e3025c0b8c11702e32bfc0b8cae302e3174c0b8cae102e301940b8cafd02e31c1c0b8c7b702e305c40d4ca37035306e40d2c7b7034b24c40d2caf7034b2b740d2c81b034b1a2c0d2c953034b238c0d2c883034b10fc0d2c1d7034b2bac0d2c785034b149c0d2c193034b09a40d2c5d1046105c608b817195ee05c657e817195ba05c603281718ef605c65128936822f045c0b8c77902e3045c0b8caf702e32bf40b8cadd02e301940b8c09702e31ccc0b8c7b702e328940b8c93702e32b840b8c1ab02e3181c0b8c76d08ed045e57f81178e66045e08b8171835605c608b817195fa05c604b817195ee05c656e817180ca05c63fe817187ca05c625d81718f6e05c64f881718dbe243a08bc11702e31edc0b8caf702e32bf40b8cadd02e301940b8c09702e3112c0b8c7c502e32bcc0b8c41b0971045e3998117834a045e58081178f6e045e05b811795ee045e57e811795ba045e0328117812e045e571811794a6045e30a81178c0a045e57081178352045e2258117822e05c6512817195e605c63b6817182e2071620f81c595ea071626281c58116071628a809c83532b8c0d4c61503532b840d4c733035319ac26441a58e6606960d281a9835206ae20f84c083531edc0d4caf703532bf40d4cadd035301940d4c0970353112c0d4c11703531f140d4caf30353290c0d4c8bb03532bd40d4c1a90357268457141a9884213420d2c097034b2bdc0d2c7b7034b2bf40d2cadd034b01940d2c529034b10340d2c391034b237c0d2c3e5034b06940d4c607035318140d4cae103532b8c0d4c1a9035711340d5c117035728940d5c385035729040d5cab503572aac0d5ca3503572ba40d5c9ab035720c40d5c8c313a106a639981a984c206a602181a9839606a60e681a9838a06a60cc86b482e32b8c0b8c06502e3025c0b8c5dd02e3251c0b8c8bb02e31a140b8c85d02e309b40b8c24d09d105562ba850c80cb1edc032cafd00cb1ccc032c23500cb112c032c17100cb0e34032c1ab00cb2bd4032c06502ab2ba40aac4c102ab1ccc0aac09702ab107c0aacaf702ab2b740aac20302ab01340aac44b02ab07340aac85b02ab2bfc0aac1a902ab2cfc0aac57d02ab266c0aac4b902ab09841db40658e66019611a806588960196260806584b60196580806580ca05564138155846a0556225815582aa09664f8825990b609660d5825995ea096604b8259883e096657b8259840609664838259922209660b182598806096605b825984b209be1d5826f90f609be39e826f95d609be435826f887209be3ca82c284b7019412dc82704b71ccc12dc23504b7112c12dc15504b727c412dc1ab04b72bd412dc09704b7130412dc41f04b72bdc12dc20304b7058c12dc40304b702dc12dc3ab04b721ec486420395c6080e2ee825480cb2bdc032c09700cb080c032cb0100cb08d4032c04d00cb1ccc032c44b00cb0734032c85b00cb2b74032c83100cb291c032caeb00cb123c032c5c700cb2c04032c06504b7267c12dca0b04b7268c1aa41ab846a06ae39981ab86de06ae22584c082ab08d40aac17102ab0e340aacafd02ab1ccc0aac9cd02ab2b840aac85b02ab112c0aac04d02ab025c0aac4c102ab107c0aac36f02ab2bd40aacaf702ab17640aacadd02ab09540aac1ab02ab1a640aac5c302ab230c0aacaff02ab096c0aac19502ab07340aac9cf02ab175c0aac36b02ab116c0aacae902ab0554137c20304df1abc1fd425595ee09565718255928e234211acaf3046b2bdc11ac91715f908b656b889e84072b4444f41a38dd2252a0b8caf702e3247457e41698f762bf2096cad11395) (ReplayFast.packedGroup 6 0x1eb4079c19101e72bac079c73901e71f94079c85b01e72bcc079c13301e709ec079c27f01e70024079c1f901e7199c079c1ed01e71b24079c3f101e727c4079c0f304ef26ac13bcae104ef10f413bc43104ef0b9413bc30f04ef02c413bc04304ef0c6c13bc1d504ef0bec13bc08104ef204c13bc02f04ef121c13bc06f04ef0df43e941ed832207b657581ed8b2a07b631581ed8f5207b647481ed90e61c72099cae9026707b4099c2770267292c099c1330c4107b620881ed8df607b62b98ae082670644099c85b02672bcc099c7ad026707b4099c31f02670d14099c91715ed02f60c880bd95d202f657580bd8e7202f657680bd95ee02f63f280bd872202f657e80bd8b7602f647f80bd871e02f657f80bd80ca02f638980bd95ca02f657a80bd8b3a02f610980bd8e2202f657080bd8d8e02f636980bd96fe02f63d480bd8d0602f64d980bd8d6602f632280bd8fbe02f620a80bd826602f637780bd91d202f652580bd85aa02f631080bd817a173e38785cf8d36173e4bc827184e207422ddc8ff0b77176c57e459984ee166613f898c8b2f39d44f6409b8fca026a2cacb7f0b2b1a44570458d809a163615786508b17158c2c5c3450b1728d418f458787c2161e2c58af689eb181427a453791b22b92274c6d309d114ae1c888348a4f1edc4a1430b86162bf2152c2a515f912d625a8aec89031204576452591fa2b8a1f8c39107e10f1647f83c485bf085416f450d95da14360b4850d8d560fb20d1c163034507d657281f595d607d637381f48253166c09444f9884225ba0d4c0b9035109c61388af4816b1b9405a422780d6089a27ac2190bf513a64228afc89cb2e54402425984b22bf2185cad906150a9656782a4817702ec57044d595ba2bda25ac06509a912a63608afc8937247457e448195ba1202247c4e515fd122656f84f888a318dc57e43f180ca258219bc7b7066d037e32e80de878b1ed4576412782ca049a1d7c43d075d05e60bc8afc878715d44d943bd80ca0f120abc15715fd0e661cc8afe876f0af451c439b91fe0fc216fc21b05bd0e463d88afc859b230457b42a1859a0a821c6caed071b1edc254436b889a11421aacd3d07d10d46292865286972bb41a5c7b706971a9429542318322072a0f4c1e904610cee2268a48864b113434a430b938a1c5217dc16505f70af417dc64302010b7e2f082df8eb62b8a036c60b00db01b457142d38b5e0af63948af684df2884260425f80aa1dfa0d0cae5034306843ee425b95ee096e48b876884b3113412cc93904b3245c3c64239899208e61b4861e81df03bc0e5423595da08d616482f28463077c1a8422780de089e038822793062bd20e3c8751091069625084c882432b7457b41178b321852074c43d1141036e4b1884e812f019404bc09701b720dc06dcafd01b72b7457b409795fe025e2e3809781d2025e06d8097902e025e57e809780ca025e04b81178786045e3f5811795d2045e575811795ee045e02f811795ea045e08b8121882e04864bf81218242069657081a58326069649781a5844a09a208bc2f5022f259c08bc931022f045c0d2c239034b27c40d2c1c7113504862e3812181d2048606d8121812e04863f5812195d6048657b812180be048657a812195fa04860328121878604865748121902e04864bf812195c204860218121822e048609081a5946e069625d81a5939e069629b81a587ba069635d81a582e206962e881a5834a089e1478227871a089e4fd82278bae089e21e82fa82e3064433941218ef604860c88121939e19ca08bcafd022f101408bc931022f204c08bc85b022f27ec57940978b8e025e074809781b6025e5718097902e025e57e8097822e025e1f28097827e025e2cf80978d16025e4bf809795ee025e2ee809795c2025e57a80978086025e1ec809787ba025e0b8809795d2025e3f280978d5e025e57580978cf6025e04b8121846204863bd81218f02048640981218b4e04864888120812f2b8404bc043012f015404bc193012f24bc04bc269012f0c2c04b41718b8e05c6074817181b605c608b817187ca05c64bf817195c205c6021817195c605c62cf81718bba05c657a8171827e05c65808171902e05c657e817182e2089e11882278326089e497822784d2089e01282278616089e17f8227844e08d61a5823595e608d624d87488463171c118c0e90463036c118c11704630f94118cb010463205c118c231046b0e64575423195ee08c6345823195c608c657e82318f7e08c63278231923608c63c08231903608c63368231946e08c612f8231849a20ba08bc5c7022f03a408bc817022f2c0408bc11704632bac118c7e504632ba4118c4b902e315d40b8c40502e324c40b8c6c902e327c40b8cae102e311340b8c04302e316ec4b941178a6a12f2074cafd01d30194074c3ed01d32b7457b40db80ca036e1d580db91fe0fb204bcb01012f0b0406d408b809e022e22681ca80cb025c032caf700cb05c4032cb0100cb2bf4032cadd00cb0194045c73301171edc045caff0117022c074c99f01d3287c074c53101d32894074c41f01d325440aa408b811603a639980e9812e03a603280e995fa03a657b80e995ba03a608b80e9846203a63db80e995fe03a60b880e9960203a611a80e992c603a640180e995c203a64ef897e8117025c045c0650117)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15e02b80df84c6201a02bcae900af2bac02bc09b00af014c02bc05701bf2b6c403409b8fca026e04d8aec80af2bac02bcae900af1ce402bc0bd00af1eb402bc05701bf030406fca3701bf15d406fc9a101bf2bd406fc0df01eb293407aca4b01eb297c07ac38101eb014c07acaeb01eb02dc07ac2cd01eb201c07ac0f5023f062408fc671023f0c5c08fc661023f09b408fc887028d03d657f80f595d203d657580f58e7203d632280f581ea047e4e3811f863e047e443811f83de047e133844481bf2bac06fcae901bf1ce406fc0bd01bf014c06fc7ad01bf030406fc66301bf037c08fc807023f047c099c6450785047e05b811f8aea047e4d0811f95ea047e166811f946e047e21f811f823e04ce1408886823f15d425c40df90f6201a060c0c101bf014c06fc18b01bf0c9406fc05301bf201c06fc0b301bf2b6c06fcae901bf2bac06fc7ad01bf02f406fc0df023f2bdc08fc133023f100c08fc7790b5d037e57f80df81be047e02a811f80a6047e403811f8166047e56d811f904a047e25c811f95ee047e201859281bf201c06fc0c101bf014c06fc0df01e72714079c33b15e5037e02980df83be037e57a80df95d2037e57580df8fca037e56d80df8f5a037e1c780df823e037e07980df80ae037e06f817591d218b206fc05301bf2b6c06fc05701bf2ba406fcaeb01bf292c06fc0df0c4103ce02980f395b603ce02b80f395d603ce23580f3930e03ce4dc80df8856037e1978a3081832bfc060c0550183015c060cae901831eb4060c053018302f4060caeb01832b94060c72b018311ac060ca4b018326e4060c3c70183201c060cadb0183030406fc0b301bf1df457040c18182037e3d680df8fca037e56d80df8086037e23480df87e2037e17d8a9280af2ba402bc7ad00af014c02bcaff00af02f402bcaeb00af1ce402bca3500af201c02bcadb00af098c02bc17500af1e1c02bc0f300af02cc02bc3f100af015402bc72b00af019402bc67900af037c02bc77d00af0dec02bcae100af01bc02bc057024d077e57f81df87c21e920bacae502eb28d40bacae902eb1eb40bac0bd02eb2bac0bac73902eb1e1c0bac0df02eb18540bac69115c1037e51a80df95d2037e3d680df817a037e57580df91e2037e13180df80a6037e4df80df95fe037e0a080df95ea037e22a80df93d6037e57080df9152037e40680df8a2e037e57980df860a037e026847480a72bfc029c0bd00a72ba4029caeb00a71ce4029c1ed00a72bb4029caf700a704cc029c7e500a70e44029cafd00a716ec029c8ff00a70e3c029c05301bf2b9406fc0df02eb098c0bac05502eb0ef40bac9b302eb2b840bac7df02eb134c0bac61d02eb29b40bac62d02eb077c0bac17503d3001c06d417b8d4e2bca0bacaff02eb07b40bacaed02eb2bdc0bacaeb02eb23fc0bacae902eb0e440bac7e502eb0e3c0bac5bb02eb014c0bac0df02eb02f40bac26302eb01540bac9b302eb2bf40bac73902eb18b40bac7df02eb1a3c0bacae902eb2bac0bac1ed02eb2bb40bac7e502eb1ce40bacaff02eb23fc0bac39102eb0e3c0bacaf702eb16ec0bac05302eb2b940bac0bd02eb037c0bac26302eb01540bac9b302eb1f7c0bac4d302eb05ec0bac1fb02eb04cc0bac3bd02eb2b840bac61d02eb1a740bac71d02eb12e40bac7d102eb02dc0bac14102eb2bd40bac69f02eb1ab40bacafd02eb18840bac66302eb05d40f4c7ff03d32c140f4c8b503d3100c44340df95d2037e0f680df95da037e1c880df95d6037e47f80df95ee037e3f280df8fa2037e57f80df817a037e09980df816e037e1c780df8b76037e02980df95ca037e0a080df95fa037e39c80df847a037e51a80df8372037e1e180df8cf6037e25d80df8d3a037e3ef80df89a6037e1e080df87be037e06f81e98a6207a60a581e980de07a64b181e98d1a07a610981e990fe07a60f4824f8dde093e376824f887a093e525824f8982093e387824f883e09c20f6c1ed049f1edc40341ed849e07b62ba81ed897207b657f81ed900e07b60f6827780da09de1d5827795d209de5758277813609de12782778aea09de11e8277816e09de39c827787be09de1ed827795ee09de1e182778e3a09de3ef827789a609de13b827b95e609ee57e827b946a09ee56e827b880609ee1e0827b8cbe09ee1a2827b92c609ee298827b95ca09ee474827b8d1a18aa13bc27b15f9093e57e824f83da093e036824f816e093e57f824f817a093e574824f95d6093e39c824f85de093e1d5824f900e093e131824f8242093e02a824f849e09de4d0827795ee09de25c8277936609de38e827795ea09de201827787be09de1ed82778fbe09de13d827795e609de4ed8277915209de13b84c884f7227413dc90504f715bc13dc925160109de2b78277933209de21583b483db07b440341f992821e120f6caff03db02f40f6cae903db2bac0f6c73903db27240f6c7a903db149c0f6c78703db07b40fcc4d515f907b657f81ed934207b657a81ed95d207b657581ed8fca07b64e481ed8e7207b653f81ed837207b64d981ed8e3a07b626981ed95fa07b648f81ed946e07b657981ed94da07b62b7889c82672bb4099c5270b7503ce3d580f380da1e1a05ecaff017b02f4079cafd01e703cc099c1210267058c40340f3817a03ce079813382c6201a079cae901e7) (ReplayFast.packedGroup 6 0xece2db83b38f6e0ece2aa83b387660ede57e83b795ba0ede2ef83b7819a0ede1db83f995e60fe61fc840195d2100602984018f521006447836c87f315541fccaff07f3266c2be43b395fe0ece24783b38aaa0ece2d583b389320ece38e83b395ee0ece2ba83b38b6e0ece3db83b380da0ece5bf83b395fa0ece56e83b3819a0ece1db83b395e60ece1d983f9933615f21d9c7b707672bfc1d9c71d076715d41d9c5b707672bdc1d9cafd07672b741d9c0cd07672bcc1d9c3b7076715541d9c5ab07670f7c1d9c05507672ba41d9c0530767098c1d9c88f06db01341b6c53706db04dc084433395fe0cce2478333911216aa156caff055b2bdc156c6ab055b0f94156cafd055b2474156c8e5055b112c4aa41f995fe07e620581f98e8607e60fc82ad8d3a0ab630382ad855a1bc2071c49f01c70db4266400d95e600361d9800d82120036292800d801a038e0718333814a0cca1f8caed07e32bfc1f8caf707e30f941f8c91d07e31aac1f8c8e512a90f4e0d086d487932bdc1e4c91d13290ee615e83b987720f2600182d8878f2b841e3caff078f181c1e3c7af01790f0615d82f4877b0af423043b182c6274219bc929066f03fc1d842cd82c60b3657e82cd959a0b362c982cd900e0b3613f82cd8dae0b360a482cd866e0b3638982cd95ea0b3616683bd8ca20ef60e583bd8f8a12e21a8cae506a301ac2d14107816e041e036810681370d4404d43b583c617a21d3c8b308110e764658ae0869302dc0bb433b96fe093a197c5b7105d0c164e4883685832bb4160c2c105e50bee1df82fb87460bee6b582fb93ee356a178c2530ff9053e0e5814f829e0752155c2ab12d50bbe57682ef8f6e1f5216acd3d1a890b2e0328418850314d4140c4990b0909fe0b182f484f7242430641178322045e0c681178316045e08b8ae084ef0a1c13bc8af0515091612285ae84eb107c13acaff04eb059413ac1b90ff909c621e85b284cf06e4133ca3704cf1a2c133c43f103505d62cf8175869205d60dc878080fb175c03ecae900fb171c03ec6af00fb1fbc03ec07d02e9097e576825f95ae0512127c5750f7908f60a183aa83f7013c33941ef8a1a2bda0f6c14305e105362ba814c83d31d1442a41df881621b20e8c0c5140d06ee036877a8313158457f41758bae05d618d817595d205d63578a0a829b0af42d741438592050e160805281672ba4059cb0101672914059c7ad01670334059c4a701671144059c5b901672bcc059c2bd01671134059c04d016702cc0a1c163028704040a1c433039502ce58080b395d202ce3d680b3823e02ce0598ae4823f2bb408fc065091902ce71680b39b9a02ce059811f9b66047e00d811f95d2047e029811f823a047e39a811f8f5a047e3ea811f998e047e408811f86aa047e0f2811f81da047e6e2811f8e9e047e3a9811f8d2e047e6af811f9602047e522811f819a047e579811f809a047e2dc811f889a047e228811f920e047e253811f9926047e740811f854a047e7be811f9ad6047e03a811f877e047e57a811f9b82047e39f811f879a047e255811f8f86047e0a1811f9ebe047e260811f913a047e20f811f824a047e271811f92da047e08f882c82872c040a1cae9028729140a1c7ad028716e40a1c451028728ac0a1ca110287147c4164133889a04ce5748133948a04ce3d68133824a04ce24e8133892e04ce5008133809a04ce346813395e604ce0e98133886a22aa03acae500eb2bfc03ac3e100eb01d4099c1430b5502ce57480b3960202ce0598133948a04ce3d68133819a04ce22881338b7204ce5798133880604ce226813382c604ce3c5813395da04ce03284a4824b1274092c497024b255c092c68d024b001c092c1d1024b10d42a2411f95da047e032811f80a6047e2ce811f9ad6047e574811f9602047e3f7811f95ee047e49a811f9e3e047e7c6811f9c5a047e08e811f8b76047e4ad811f9b9a047e0f2811f95d2047e39a811f9022047e1aa811f81da047e6af811f877e047e6e3811f8e9e047e6e0811f8e7e047e1e6811f8956047e6fb811f8eb2047e3b7811f8b36047e69e811f8596047e3cb811f9602047e463811f8392047e20e811f824a047e0b7811f9a8a047e2a6811f8c12047e446811f8bee047e1ce811f9b7a047e1d3811f8e6e047e1e4811f8c76047e73a811f87f2047e3c7811f8b06047e7ab811f9eaa047e24e811f9402047e346811f8802074207acaf501eb230407ac73b01eb139407ac8a701eb0c7c07ac93d07a5037e22980df809a037e57980df8dfe037e48b80df918a037e38180df95ea037e1f0848481832e0c4d640bd8aea097a029c053017b059405ecae9017b2bac05ec1630b75026e037809b829a026e0a5809b87c2104a029c05315f9015e05b805781661e12029cae900a72bac029c09b00a72ba4029c05300af015c05ec0bd01832bac060c73901831f7c060caff01831eb4060caeb01831ce4060c783018301544d9405380ae014e57480538f5a014e02980c195fe030605e80c195d6030639c80c18aea030651b80c19342030657a80c1900e03063f280c195b6030643980c18fbe03063f080c1859a030624380c184ea030606080df8cc6037e52680df94be037e18b80df8b26037e0c4852681832bdc060c43f018306ec060c9fd110d015e060805795d2015e05e805795d6)) (q (ReplayFast.packedGroup 6 0x38b407fc3b301ff3aac07fcaf501ff258c07fc53701ff04dc07fc13b01ff2bf407fc39301ff220407fc0e701ff001c07fc43d01ff002c07fc3f10de5039e4b180e792ae039e4cf80e788061f1206ec04b01bb050c47f406b816201ae035814a81872bb4061c065071d012e02580c395da030e0b180c38096030e0f68aec80970eac025c0c30097012c06ec59d15c1030e06e80c38096030e57080c38162030e02180c281bb23fc06ecafd01bb2bdc06ec0dd01cf2bac073c04b01cf2b84073c0b101cf1edc073caff01cf039c07fc06501ff12cc07fc39b01ff0e3c07fc11b01ff16ac07fc7b701ff2bfc07fc3df01ff266c07fc36301ff047c57440e78096039e2ce8ae081bb012c06ecae101bb0374073c59d01cf0eac073caf701cf2bfc073c06501cf14ac073cae901cf266c2d540dd8756037602580dd95c2031e05880c78086031e2ce80c391fe030e3db80c380ca030e0f780c38736042a025c7b700972bfc025c71d009716ac025c0c30097012c063c0ad018f1ce4063cae9018f266c3e540ad95fe02b602a80ad8aea02b619d87828097039c025c04b015b2bfc056c5ab015b2bdc056c71d015b15d4056c0ad018f2ba4063c0c701bb107c06ec58701bb2bf406eca7b01bb043c06ec0dd01ff03fc275410f84b2130a06ecaeb01bb16ac06ec49901bb135c06ec40701bb163c06ec20d1109031e06380dd815a037657480dd95d6037602580dd95fe03761d980dd95ea03762d580dd95ee037606180dd87be03761f280dd8e3a03762ba80dd8f6e037657e80dd94f603761c980dd8792037606e810f8fde043e228810f948a043e15e810f821e04564a68115887204561f9811589ca0456214811585020db2087caff021f0ecc087c71d021f15d4087cae9021f2bf4087ca7b021f16ac087caf7021f0964087c451021f0af4087c7ef021f0f94087c3c9021f012c087c3df021f123c087c7b7021f207c087c165021f0134087c10f022b258c08ac447022b0db408ac12f022b169c492410f8f6e043e57e810f948a043e2dc810f88a2043e15e810f8fde043e57a810f8726043e158810f88aa043e50e810f9422043e07a810f8be6043e565810f924a043e187810f8212043e37d83fe81bb2bac06ecaff01bb16ac06ecaf701bb0f7c06ec48f01bb0fdc06ec3fb01bb0fcc06ec49901bb221c06ec2bd01bb0db406ec0dd111d031e05680c795d2031e57f80c78766031e57a80c78b56031e57b80c78186031e1ef80c787ca031e38e80c78aea031e57980c786fa031e57e80c782f2031e53d80c78726031e48b80c787ee031e1f9881c815b039c056caff015b076c056c5ab015b0f7c056c48f015b08a4056c04b015b030c056c71d015b0154056c575015b1edc056c0ad018f1e0c063c1e9018f1694063c12f018f202c063c139018f135c063c2b5018f1614063c0c7067902b657f80ad832202b65bf80ad901602b612780ad825e02b60f485a48097039c025caff00970ecc025caf5009716ac025caf700971c74025c055009715d4025c7b700971b24025c06500971764025c7f100971dec025c6df009706ec025c78300971854025c61d009707a4025c26300970cac025c0ad009710e4025c11500972bac025c201009719bc025c24100970464025c10f00970764025c79f009727bc025c4eb0097107c025c88700970af4025cafd0097245c025caf30097012c08041158f6e04561d584b4815b2bfc056c6c9015b1c74056c055015b15d4056c7b7015b1e0c056c5ab015b1dec056c615015b030c056c3f7015b02b408acae9022b266c2da40ad8f6e02b603280ad95fe02b62d580ad84c602b619580ad8e3a02b602a80ad8aea02b63c180ad83d202b60dd80ad8fe202b61ef80ad88be02b62d380ad822a02b2073c0e704c70eac47f40e795ca039e03280e78d92039e57f80e78766039e57a80e78bb2039e38e80e780aa039e2ba80e78f6e039e3c180e786ea039e0f880e7895a039e3f880e795ee039e19580e795fa039e20182b881872bdc061c0e701871c74061c5750187030c131c5b704c71edc131cafd04c729ec131c5df04c716e4131c0cd04c72bcc131c2b304c70cac131c263076f2bfc1dbc3db076f06441dbcb7f076f093c1dbc095076f202c1dbc86915d1098e3db82638e3a098e57e826394f6098e06182638aea098e2db82638b72098e066826395e6098e13182b394562272131caff04c71c74131c05504c715d4131c7b704c71e0c131c1e904c723c4131cafd04c729ec131c5b704c711dc131caf704c7177c131c3df04c70f6c131c32b04c71c8c131c2b304c7098c1dbc0a315d1039e57f80e78d92039e3db80e78e3a039e2ba80e780aa039e0dd80e687672bfc1d9c3e10ab9030e3db80c395fe030e38e80c38aea030e02a80c381860ece36483b387ea039e57f80e78e3a039e02a80e78aea039e3db80e78f06039e0f480e78fe2039e03280e78b56039e1ef80e795ee039e24780e78b6e039e57e80e795ba039e23b80e78656039e39180e78566039e22f80e781462ba2061c5ab01871264061c71d01872bdc061c575018716dc061c7b701870ecc061c0c301cf13fc073c0e7076f014c1dbcafd076f2b741dbc5df076f03341dbcaf306db14dc1b6c13b06d90ece57f83b38b560ece1ef83b38e3a0ece2ba83b395ee0ece24783b38932) (ReplayFast.packedGroup 6 0x14c013c531004f2b94013caf7004f2bf4013c02700c3245c030caf300c30134030c44b116d009e57f80278016009e29a802795d6009e029802793ca009e01380618fca01862e3806195ca018611e806191fe018657e806195ee01863db80618a660186298806180c202961f380a58b5e029603380a5897602961ef80a5895e029615680a5831e029604a80a5826e202a030caff00c3002c030c53500c3014c030cae500c314c4030c44d00c30184052caf3014b013445b4061889a018657f80618016018629a806195d60186029806193ca018601380618fca01862e3806195ca018611e806191fe018657e80618b3a018657080618f6e01862988061881601862748061938a01864de8061916e01864b18061899201860d28061809201863468061888e018624f80618ada01862b380618426018603080a5874a029633480a58b52029647480a582ba02960ad80a582261f62013caff004f002c013c535004f014c013c9e5004f2bac013cae5004f08f4013c8ff004f2bf4013caf7004f1674013cae1004f1edc013c533004f14c4013c40b004f23bc013c481004f230c013c095004f2bcc013c917004f13a4013c067004f1134013ca2b004f26f4013c1a5004f22dc013c963004f1324013c027014b0124052c68d014b111c052c49f014b159c052c213014b0184052c669014b23a4052c7cb0fbd019e5798067922e019e57f80678d4e019e2ba80678976019e4d0806786fa019e57a80678e06019e45b80678ce6019e218868c80972bcc025c917009728ac025c8510097288c025caff009715d4025c1b9009712ec025c9a100972464025c49500972bd4025cb7d00971724025c207009716b443740278016009e2b480278ade009e57f80278a6a009e029802793ca009e5728027847a009e57b802795fa009e48b802791fe009e2ce802795c2009e3db80278a62009e205802792c6009e26480278d1a009e21e80278f8a009e109802789d2009e2eb80278636009e25c80278106009e359802793360a22005c04b00170b44005c14300170034005cae500171674005400d95da00363db800d91fe030a005caff001716ac005c3e500171c74005c5750017123c005c04b0017050c005caed00171edc005caf700170b44005c3b300172bd4005cae10017002c006c3c5001b2bf4006c8ff001b1b74006c0ad001b0594006c8ef001b030c006c1e9001b1ce4006c741001b2ba4006cb55001b266c006c0a3001b0254006c289001b1f14006c5af001b2bcc006c1b5001b28ac006c37d001b20f4006c8ab001b111c006c06f05cd002e57f800b8766002e755800b8096002e0a1800b9c5a002e6fb800b95d6002e16b800b9b9a002e38e800b91f2002e0f2800b85a2002e576800b8f6e002e06e800b8186002e6b5800b804e002e6e2800b8e9e002e3ae800b8956002e574800b823a002e39a800b95ee002e3e8800b998e002e408800b86aa002e6af800b877e002e6e0800b8e7e002e3ac800b8ede002e2cd800b891e002e2d5800b87be002e1b8800b95c2002e073800b822a002e649800b80ee002e196800b85aa002e6ad800b8d7e002e6de800b8e6e002e3ab800b8c76002e2cb800b9d4a002e386800b9a7a002e087800b8bee002e1cf800b9d42002e2c3800b85ba002e16d800b87ca002e02a800b8aea002e57a800b95fa002e244800b8562002e06f800b8726002e22a800b80160036579800d81ea0036440800d8896003600680678a6e019e4058067841e019e07d80678932019e0c880678536019e0f0806786ba019e266806787fe019e052806789ce019e0a580678642019e123806782ca019e18880678bca0cd2006caf3001b112c006c0e3001b3a04006cf7d001b012c006c2d7001b2ba4006c2dd001b0b6c006c71d001b15d4006cf1f001b16ac006c48f001b050c006caed001b128c006cf8d001b019c006c061001b04dc006c13b001b2c0c006c31d001b0034064c63901930ccc064c3d10193032407fc36101ff042407fc79701ff0af407fc4f30c95039e69e80e78096039e16880e78286039e57680e78f6e039e06e80e78186039e6b580e795d6039e2d580e78e3a039e57b80e79f1a039e4b180e781fe039e29b80e795fa039e7be80e7826e039e09d80e787aa039e073812f8af204be21e84c8821f012c087c143021f2bdc087caed021f1edc087c2d1021f0374087c7d1021f331c087c0c3021f2bac087c2d7021f2ba4087c2dd021f0474087caff021f123c087c5ab021f0f7c087c371021f0f94087c71d021f15d4087c3b3021f161c087c115021f324c087c077021f05bc087c10f025f1804097c397025f03ec097c18f025f10f4097cd27025f0054097c537025f1224097c067025f2bcc097c0e311ed045657f81158b0e04561f2811595da04561e48afc821f2b84087caf5021f01dc087c16f021f1804087c591021f34a4087cd27021f1664087c949021f229c087c1bd021f18d4087c84d10c1002e39a800b9022002e78f800b8726002e22a800b8792002e440800b8de6002a07fcaeb01ff047407fc73501ff012c07fc14301ff2bdc07fcaed01ff1edc07fc2d101ff037407fc7d101ff331c07fc81101ff030c07fc2d701ff373407fcae901ff079407fcdf701ff2bfc07fc48f01ff16ac07fc3df01ff0dc407fc71d01ff23e407fcf1f01ff))) (q (q (ReplayFast.packedGroup 6 0x1aac04b405795fa015e57f805782c6015e40380578072015e57b80578016015e580805795ae015e1d580578292015e225805793e2015e052805780ae029e20f80a78b0e1302052c163014b201c052c065014b0eac052c149014b112c052c9f1014b2bdc052c04d014b00e4052c1cd014b0294053c279014f2414053c4bb0fe1029657f80a5900e029600580a59602029656b80a595d2029605980a5948a02964fc80a5946e029623480a480af013402bc16300af002c02bcb0100af2bfc02bc3db00af221c02bc09500af2ba402bc0b300af291402bca3700af029c0524039939200e60b18806804f2bf4013c027007300e402bcaed00af2bdc02bc7b700af2b7402bc065065500e60b1802795fe009e00580279602009e013803995d200e63d68039823e00e6403803985c600e63f78039948a00e602b803980a600e601c80c1852e030606e80c1946e030633d80c18786030657b80c191ea030623680c185420296220843880af002c02bcb0100af2b3c57b4027804e015e1e0805795da015e57b805795ba015e01380578072015e0db80578016015e580805795fe015e576805795ee015e00680578f6e015e03280578966015e2e380578fde015e286805781a2015e2ba80578cf6015e25d8057935e015e29e805787be015e4cd8057812a015e00c8057851e015e143805795e6015e0f48057846e015e4488057862a015e208805780ae1c8a013c00b004f2c04013caeb004f009c052caed014b2bdc052c7b70969009e40380278dae009a01cc00b00732c0401ccaff00732bf401cc0a500732bb401ccaf70073003401cc7b700732b7401cc065007312cc01cc7ef00731fcc01cc7f50073143401cc32b00732ba401cc0d1007315d401cca37007319ec01cc4bb007326bc01cc0c1007321dc01cc99b0073025401cc01900732bcc01cc8910073125401cc6190073104401cc43900731d1c01cc057007300e408540d18016034658080d18fd6034657580d18fde034657480d18f6e034656e80d180ca034619580d18b8e034657f80d18fe2034608d80d18806034645180d188ee034657980d18b6e034655a80d1892a034625c80d18b5603460a380d190f2034615480d18716034614580d18bae034626d81a6814b0294068c9c901a3058c40340a595fa029606880a595d202960b180a5900e009e090802780ca009e0b1802784fe009e1e080278f9e009e14b80278292009e06f80278fe2009e01380a595d6029657f80a581c602964ee80a588d6029600480a593ce02964d780a585ca02963ed80a5814a039e57a80e79262039e33880e787c2039e0a080e7824e1a22071c29901c7100c57b40278016009e58080278572009e5208027857a009e3218027819a009a06fc00b01bf2c0406fcaff01bf15d406fca3501bf28dc06fc3c301bf12ec06fcaf701bf26bc06fc8a501bf266c06fca4101bf006406fc283105d034600580d19602034657e80d1948a034657f80d181a2037e0b180df84fe037e0a480df81ba037e51a80df946e037e33d80df8786037e25d80df95ee037e1ed80df959e037e0cb80df88da037e40380df8192037e1d880df812a037e4b680df8cbe2bca06ec16301bb002c06ecb0101bb201c06ec4f301bb1fc406ec40315ed034600580d19602034657e80d1948a034606880dd88ba2bda068c00b01a32c04068caff01a306e4068caf701a3126c068cacf01a30b2c068c38501a3201c068c1650cd900e60218172803b007401cc55f007300e458140c98016032658080c982c6032640380c995ae032603287ce818f034457240c395da030e00580c39602030e3f588ee816b2ba405ac2bb016b089453b40a795fe029e1f080a795ea029e1ed80a78016029e58080a78d32029e01583b88133254c04cc94d0859019e0c7880a80c323ac19b402790862bca005caff0017002c013c535004f014c013c533004f2794013c7b7004f009c030c06500c3019c030caf700c32bf4030c8ff00c30e6c030c1ef00c3018404cc095055d019e0a183aa80c32bfc030c00b00c314d4030caeb00c3014c030c9e500c31edc030c02700c30194030c12100c30cac030c06100cf14cc033c53100cf1f3c033c47d00cf22f4033caf700cf0254033c6ad00cf1a7c033caf300cf0294033c06701330f8404cc99b01330df404ccaf50133031c04cc099014f0dd4053c0b515c1029636480a58dfa05c2033caff00cf002c033c53500cf014c033c9e500cf009c033caeb00cf1edc033c06500cf0484033c32b00cf11f4033c00d00cf171c033c38d00cf1f3c033c06100cf14cc033c067014b029c052c1e900ad019e03280678f6e019e093806786f6019e34480678976019e14c88ac80c32bfc030c00b00c314d4030c05300c32794030c02700c30194030caeb00c31edc030c53300c314c4030c23d00c32bdc030cafd00c323fc030c39b00c312cc030c1ef00c30254030caf300c3245c030c06100cf12e4033c4bb00cf0154033c7c500cf12a4033c7f100cf1194033c9f100cf0074033c1ff0abd018657b806195fa01865798061922e0186032806191fe01860f78061801a01863f380618fd201863db80618736018657f806187c201864cd806195ea0186063806195c201862ec80618d920186033806182e601862268061869222da013caff004f002c013c535004f) (ReplayFast.packedGroup 6 0x214c57940038016000e580800395fe000e57b8003959e000e1f0800395ea000e2a9800387ca000e03580038006029e35580a793260712035c00b00d72c04035caf700d72b3c035caff00d70594035c3eb0389000e57f8003801a000e15580038a76000e4cd80038016000e580800395ee000e567800387c2000e57a800387be000e1ed800395ca000e0358003812a000e570800395e6000e1c98003892a000e21c80038006029e18a80a7814a029e10780a79016029e03380a7853a029e15380a78d1a029e2eb80a78a060a42052caff014b0f84052caf5014b2bdc052c393014b002c052cb01014b2b3c052c495014b10e4052c607014b20f4052c8bb014b0f94052c06f014b04ec052c10b014b05dc052c6c700b9028e01380a395fe028e4cd80a38016028e58080a395ee028e56780a387c2028e57a80a38aa6028e1ed80a387ca028e20580a3801a028e57280a386a2028e19480a38756028e0b180a38762028e57080a38292028e36b80a3900e028e00c80a395d6028e1c980a38792028e31880a3903a028e04a80a38872028e57980a383f2028e34e80a3839e028e41e80a38322028e38880a38846028e2c481fa804f009c051caed0147058c403409b8016026e580809b95fe026e2f1809b846224c202bc8b700af018402bc44d02f500e60068039818e00e657f80398a7600e657b8039801600e6580803995a200e63db803995ca00e61098039866e00e60ec8039853a00e6153803995e600e648b80398d4e00e637f803982f200e606680398bc600e62e68039899200e62db8039812200e6334828a804f2bdc013c00b004f2c04013cad1004f1edc013c02700731aac3e740278f6e009e00580279602009e56880278656009e25d80278972009e0138039875600e63e78039858a00e616380398d4a00e600e8039801a00e63db80398072015e47880578866015e431805788f2015e0ea80578262175a01cc7b70073002c01ccb010073100c01cc10b0073040401cc5e304b9007625d801d897200763db801d801a0076572801d80160076580801d809a007601f801d80920076579801d922e0076353801d895200762f1801d8b9a0076264801d8122007600e8039886623da013c7b7004f002c013cb01004f2b44013c32b004f2bfc013c4b9004f0154013c4bb004f0034013cae5004f23bc013c0c3004f122c013c4b3004f171c013c879004f21dc013c465004f0254013c0a3004f07a4013caf3004f178c013c563004f11dc013c119004f1304013c5b7004f0e2c013c5a9004f22dc013c4c9004f070c013c0cf004f0124013c09111b90036005800d9602003601c800d95da003657b800d801a009e57e80278f6e009e03280278966009e56b80278a1a009e01380578aea0342013c00b004f2c04013c039004f2bb4013c00d004f1fbc013cae9004f0194013caf7004f009c02bc9cf00af268402bcaf500af015c04dcae101371b2404dc5d901370dec04dc9df01371ae404dc95f0137018457940578072015e006805795da015e00580579602015e3f7805795d2015e57b805795ae015e03280578a1a015e3db80578736015e0588057818212e201cc057007301b401cc0390137058c04dc8070137262c04b405780ae026e579809b95fe026e01c809b804e026e005809b9602026e0b1809b8756026e403809b8136029605b80a5814e02964d080a5814a031657a80c595ee031656b80c58192031635280c59176031606e80c580a6031627b80c581be03161f280c587be031644380c58d72031606280e383a2038e18a80e380de038e00180e38a7e038e11d843881bf0a7c24340dd814e037604d80dd816e03760b180dd818212e2053c0a715f9030601380c195fe03061f280c187c203064cd80c18d72042a053caff014f058c053c807014f0484053c0a7018315d4060c09b018302dc060c0650183015c060caf3018300e4060c0270183002c060cb01018305e4060c0cd01832ba4060ca4101830ec4060caeb0183030406ec0dd01bf0ef406fc9c301bf11ac06fc36701bf1c7c06fc7a71275037604d80dd95fe03760b180dd900e03761d580dd8292037603280dd860a037633c80dd816e037601c80dd804e037637480dd820e037657080dd9336037613c80dd8efa0376102855e8183058c060c09b018302dc060c80701830484060c575018300e4060c9db0183100c57b40a78aea029e01c80a78016029e58080a78346029e4f880a7889a0ef204dcaff0137058c04dc807013700e404dc097013720a404dc09b014f24c4053c1a3014f27c4053c44d0299026e4d0809b95ea026e04d80a78086029e57080a78d9217e204dcafd0137015c04dcaf301372bfc04dc9a10137058c04dc807013700e404dc097013720a404dc06501370eac04dc1490137009c04dc00b01372c0404dcaf701371a9404dc4b901371a0c04dc3db01370f7c04dc95f01372b8404dc0b10137042c04dca3b0137266c04dc9250137026c053c06b014f02cc053c75f06f5029657e80a5922e2bda02bc03900af002c02bcb0100af015c052c2bd014b0294053c163014f0eac053c04d014f201c053caf7014f0524053c101014f2b5c053c0c9014f1fc4053c96d014f2bf4053ca5f014f11b41e1409980160266580809880af015c052c06d014b00e4052c163014b201c052caf7014b)) (q (ReplayFast.packedGroup 6 0x7625d801d809a007657980cc8033006400ec04d15e50066005801996020066567801995fe006648b80198032007620d801d803a009e576802782c6201a00ec00b003b2c0400ecacf003b000c00ecae9003b1fbc00ec0b3003b15d425c401982ca0066001801995d2006648b8019801600665808019959e006640380198fde00662c680198e0600660598019889a0066001801980a600665748019801a0066572801980160066580801995fe006633d80198992006609988f480070034001cae50007002c001cb0100072bfc001c06b00071edc001cad100070074001c3e500070f84001c99b00072bdc001caf500070064001c003004f0134013c043004f013c013caf3004f2b84013c37d004f106c013c495004f20f4013c393004f0f24013c165004f10e4013c0a5004f181c013c80b004f0644013c1e71161000e57f8003803a000e1f0800395ea000e57b80038006009e0138039883e00e645d803991ae1302013caff004f0074013c3e1004f2bd4013caf7004f0034013c59d004f2b84013c393004f01ac013c99b004f0064013c3e5004f002c013cb01004f2b44013c7b7004f2b94013c887004f0f24013c529004f10e4013c165004f181c013c10b004f04ec013c067004f083c013c80b004f01e4013c405004f299c3aa40038006009e0358027803a009e57f80279336009e57b80278032009e1f0802795ea009e1ed802787ca009e00580279602009e56880278f6e009e00680278b0e009e39780278b42009e2c9802787d6009e1e4802795c2009e34f8027812a009e08580278276009e4058027809610ca00ecaff003b000c00ec00d003b1a4400ecae1003b009c00ec04d003b2bcc00ec057003b2bd400ec83d003b013c00ec00b003b2c0400ec06b003b2b4400ec7b7003b12e400ec5ab003b102c00ec01d0073203c01ccaf70073245c01cc39300731c6401cc4e90073178c01cc4c9007300e402ec19100bb04e402ec3c700bb222c4ae4039801600e657f8039897600e65808039800600e6035803995a200e600e8039901e00e62d58039881600e63db8039847e00e602b803995ea00e60138039809a00e6579803995ee00e645d8039922e00e600680398d2200e65708039897200e60568039907a00e60248039901600e601c805d80de0176575805d8e8601763a0805d90d6017200ec4b9003b009c00ec04d003b2bcc00ec049003b00fc00ec00b003b2c0400ec06b003b2b4400ec7b7003b003400ec069003b2bac00ec145003b0eac00ec2c7003b007403ac8f700eb01d404dc91715ed01d603580758f6e01d60058075960201d657f80758bc601d61668075898201d604884c8803b002c00ecb01003b01ac00ec7b7003b2b4400ec069003b2bac00ec145003b003400ecae5003b0eac00ec2c7003b0b1400ec163003b12ec00ec027003b146400ecaf7003901a603580698f6e01a600680698d2201a65708069897201a6056806983d201a625d80698b5601a60138069809a01a65798069809201a60058069960201a6568806995ee01a61d88069922e01a61168069878a01a623b8069807201a62e380698b6e01a60e1838a80af002c02bcb0100af01ac02bcad100af029c02bc4bb00af003402bcaff00af1c4c02bc06b00af1edc02bcae500af002c02bcb0100af10cc02bc51900af050402bc07500af058c0e0402795fe009e01380578976015e2d580578016015e580805780d6015e56880578f6e015e006805795ca015e57b8057923a015e48b80578032015e02b806995e601a606a8069819601a629c806990f201a62aa8069918601a2013c00d004f002c013cb01004f01ac013cad1004f1edc013cae5004f009c04dc0a30137029c04dcaf50137026c058caeb01631094058c8b701631f1425c40a78006029e03580a7904a029e57b80a7901e029e17780a782ca029e3db80a7801a029e57280a795fe029e38980a78282029e25d8432814701ac051c7b701472bdc051c00d01472b94051c00b01472c04051c4b9014715d4051c5e30147098402b409b8006026e035809b95ee026e006809b8d22026e570809b8726026e407809b8016026e580809b95a2026e3db809b88aa026e005809b95fe026e25c809b8b56026e056809b881606c2035caed00d7058c4034027801a009e348802795c2009e57280278016009e58080278972009e2f18027916e009e2d5802782d6009e04d80278cfe009e30e80278c0e009e16c8af48007000c013c5ab004f000c013c00d004f2b94013c00b004f2c04013caff004f0f84013c3db004f266c013caf7004f2bd4013c019004f2b3c013c02700d71674035cae100d71c74035c69300d70e4c035c16500d71f5c035c80700d70254035c7b700d72bcc035c5e300d71254035c0a500d71324035c43900d7019c035c44700d7083c035c80b00d71164035c10d00d70444035c19100d7144c035c04f078d009e00580279602009e57f802795ee009e56780279336009e00c802787c2009e57a802787b6009e1f280278006009e2c3802787d6009e2c980278b1a009e40380278d56009e08180278f6e009e04a802795e6009e33d85b08007002c001cb0100072bfc001c02700072bdc001cacf0007266c001c0a300072bb4001c0c300071edc001caeb000712cc001c00300330af400cc9170033247400cc01900d7) (q (ReplayFast.packedGroup 6 0x2a071c67d0015037e30d800a81bb1a8c00540d58d4a002a068c6a10015032e5c2800a8193181400540c78c06002a062c6150015030e32a800a8183000c2de40b380061a12058c0030b3d02b600580ad831a02b630a8ae0814f0f9425c40a5800625fa051c0030b3d01ee03f807b80f6075204ec04905e5026e02181d48133000c04cc6b700150256005809580de02562ee80f6811718a457b40898d7e02261d080899ad602264fb8608809f013c57f407983e62baa035c3e508fd013e03c804f809e01ae0358afc80f3002c03cc16900f301b403cc6a100f3025c03ccae500f3146403cc85b00f32bcc03cc00b00f32b9403cc16900f3146403cc6a100f3012403cc83100f301b403ccafd00f3033403cc92300f316dc03cc5af00f3113403cc08b00f3072c03cc64700f303ac03cc79b00f316a403cc24f00f321d4405404f8006013e005804f8d42013e0b4804f80da013e04b804f95ca013e024804f9062013e57e804f8aea013e2ac804f84ce013e33d804f939e013e09f804f8c8e013e357804f9016013e107804f809e01e6574807980f202260c7875480d7247457b4069809a01a6357806990f201a60308ae88093002c024c00300932724024c04900d30224034c09500d30264034c71100d324c4034cafd00d301ac034caf500d326cc034c71d00d31484034c04d00d32bdc034c6a500d32854034c90700d3105c034c88300d32bac034c52300d314ec034cb0100d30184034cae900d31abc034c57f00d301a41bf409980160266001809995fa026602480998112026604a80999392026657b80998d4a026648380998b3e02660ba809987ca1e9204ac00b012b185404acae1012b063442c408995e6022657e80898092022648b8af680d726ec0054069801601a6001806995b601a60c58069939201a657b80698d4a01a648b8069920e01a637080698b0201a657980698e0a01a60378069803a01a657a8069886e01a647d806992262baa00ec003003b007457b404980d201260dc804993920126024806b889a01d2024c9c9009301a4024c1b9009301d4024c069009301ac024cafd0093002c024c1b900932724024c5190093216c024caf300930254024c1cb00930124044c1d301130044044c5cd01132714044c4c901130244044c08901332c0c04cc09901371dec04dc9f1132102660058099939202660dc80998a3202661f2809989720266130809989ba02664388099812e02663528af6812b057c04ac2f5012b0b1c04ac2cf012b2ba404acb0102f101ae005806b8f4e01ae570861480d3002c034c9a700d301ac034c44d00d31e9c034cae100d301a404ac09515e501ae4e4806b80d602662ba807595fa01d609085ae80d7000c035c00b00d701d4035c06b01332bcc04cc095013310c404cc43d01332bf404cc4b901331c7404cc1210133026404dc18d01371a3404dcae1013705ac04dc615013725fc04dc13f041d026600580998e3a02664e480998132026e30a809b94a6026e570809b83aa026e04d809d80ca027641b809d939e0276357809c813717a404dc5890ad5026600580999392026604b81c6812b000c04ac00b012b1e9c04acae1012b185404ac59f012b1b3404ac17f012b063c04acaf7012b17ac04ac769012b132c1894075801601d63528af680d7002c035c06b00eb1a9457b406b809a01ae225806b80d201ae570806b831a072a034c04d00d3112c034c1cb00d3002c034c00300d30134034c44b00d3063c034c61500d325fc034c98f00d3167c034caf500d301bc034c36f00d3083c034c4cd00d3058422d406787ca019e20585aa80bb000c02ec00b00bb2bac02ec88300bb0eb402ec76109a5015e00180578016015e09a80578812015e0378057963e015e48a859e80a716dc029c44d00a70af4417404b8006012e2cf804b8e221dea01ccae900731aec13b402786f22bca00ec8c104a9006600580198aea00660dc801995ee00663528019887200662708984801b000c662400b95c6000e57e800395ee000e01c80038006002e035800b803a002e51b800b946a002e005800d96020036574800d8fde0036013800d922e003600c800d959e0036522800d8f5a003657f800d8096003624a800d883600364a6800d88720036287800d8e7a0036214800d82ca0036005800d96020036522800d8f5a0036006805395ca014e08580538276014e417805380ce014e450851a8097000c025c06b00970074025c575097100e6001803980d600e600e8039946e00e60058039960200e657480398fde00e60138039922e00e65678039948a00e63d6803995fe00e63558039813200e620d8774804f01ac013caf3004f009c01cc0030073007401cca350073002c01ccb0100732ba401cc7ef0073006401ccacf0073291401cc7ad0073014c01ccaff007319ec01cc53b0073077c01cc343007310d428940278032009e00580279602009e001802795d2009e52280278f5a009e0298027801a009e57280278896009e44e8027804e00e61e1803980d600e63f78039824a15fa013c003004f0074013caed004f058c403401d80160076580801d959e0076574801d8fde02ca00cc01d00332bd400cc019004f107c013c8bb004f2304013caf3004f2cac260401d80160076580801d959e0076001801d95d20076522801d8f5a007657f801d87c2) (ReplayFast.packedGroup 6 0x2b7457e403995fa00e65728039939200e6023803995ee00e606a803980fa00e60378039846200e62e38039809e00e6032803980f200e657a80398aea00e60ae803995c200e651b8039808600e657f8039845200e6111803995d200e604a8039816e00e6064803981c600e60b48039903600e647180398cda00e62398039960200e61d78039865e00e62bd803981f200e628a8039817600e20b4c2bd02d304140b4c6bb02d30f7425c409595ca025657b809581aa02564e4809680fb2bdc03ec0d500fb011c03ec9c900fb2b9403ec06500fb0dec03ec773012d01e65728079820e01e63f6805e808f2b94023cafd008f011c03cc9c900f32bdc03cc0d500f32b7403cc91700f31bfc03cc09700f3033403cc5af00f3032403cc44d00f306ac3b6404795ee011e57280479392011e06a8047808e01e605b8096808f2b94023c065008f2bf4023cadd008f08c4023c5c7008f2724023caff008f0574023cae1008f2bcc023c04700f305a403cc44b00f327c403cc37b00f31c6c03cc51d00f31e0c03cc09500f307a403cc07900fb066403ec07d039905a6572816980ca05a60ae816995c205a64e48169805605a60b4823f95ee08fe11e823f90b62bca11ecafd047b245c11ec20700e908ee0908afc846f19b449c423180ca08c606a8304845b2bf4116ca4d045b241c41741e38316216a0d6caeb035b078c0d6c53b035908a60328229860a08a6357871c844721dc4d841f9873207e60dc81f8837f12840df408f9602023e24f808f811e13120dfc1bf04450896086822595d608964698225881208960f48225815a22c2109c8b310150836418820d8f7e043a098caf70263035409841f995ee07e64f4898483df01bc0f7c2030739071e2058afe80bb01740e3cad915ed017657f805d9732017651b805d946a01760e3805d80ba07be10e81ef83de07e60dc81f9841a07e63fe81f9859207e651381f9860a0bca0f7c9c503df2bcc0f7c9b903df2bac0f7cae903df1ce40f7c9ab03df2b940f7c00b06d5017657f805d946e017602e81b8838f2e640e3ca37038f15d40e3caf7038f04fc0e3c903014d04fe02e813f83de04fe07b8316816b2bac05ac12f016b07bc0fc402b827e00ae01580b58ef202d60e380b581ce02d657080b5816a081e2268936816b2bf405ac771016b04fc05ac779016b00ac05acaff016b081c05ac185016b2bdc05ac1c7016b039c05acae1016b010c05ac06f016b017c05acaf5016b15d405ac189016b084c05aca37016b20bc05ac5b7016b089405acaeb016b148c05ac53d016b2c0405ac385016b02d4114c193017508960dc8225920605d2109c13f042700ac109c77904272bdc109c05f04272bd4109cafd0427245c109caf3042707040e3420d9602083607f820d95ee083657e820d862e083608f820d88720836521820d907e0836506882e838f15d40e3c0b1014d070607381c195c2070605c81c1832607020cfcaeb033f030c4e9418595da061603283ec827f2b9409fc02b027f1de409fc765027f15d409fc185027f2bb409fc1c7027f0f0c09fc4b9027f1c7409fc19f027f04fc106c2f3041b083c106c149041b0a74106c87f041b28d457e4185805606163bc818595fa06160c2820d827e12ea0c2c771030b081c0c2c02b030b2bfc0c2cae5030b01240c2c831030b171c0c2c575030b202c0c2c19d030b09440c2c19f030b0614106cae1041b084c106caf5041b12e4106c9cf041b0834112c3d9044b0f74112c6590635084e01582138372069a103c20715f908363bb8afe840f0834103c20704272b6457b420d95da083656e8af6840f081c106cae5041b094c57b4207840e0836580820d959e2bda103c575040f1de4103c02b040f1dc4103c097040f26cc103c523040f081c106c14905e5081e52e820795fe081e3bc82078056081e3b2820794de081e51b820789a6081e3b882078aea081e11a82078cc6081e21f820785e6081e57b820780be081e57a82078312081e1f182078ade081e4108207883e131208bcafd022f2b6408bc141105d002e08b800a840b0bbc00542038d9a002a091c123001508061a5800a801b003415b41c7838e002a001c003040507fe2fe800a83f7270400541f9800627520f9c4f9001507be27a800a83db000c4c141e7801a18f20f2c00b03cb003430741e1800626a20efc00d064d076e00189d883b309ec00541d18966002a0e7c00d0c010716006832c8387003440841c185fe002a0dec2f90015017e001805e83770afc00541b794a6002a057c003015d06b60d6800a827f04fc00541b580061d320d3c003131d069600188d083471aa4005419b86e6002a0bdc003122505e61b2800a82ef185400541758006220a0b9c0030b3d05c6001867482df185c005416b8cae002a0b4c92d0015058e001870082c3000c4c0415d9096002a0adc8e7001505363e3800a8297156c00541479242002a0a1c00311a9050648d800a827700340cd4139801a0d3209bc7d5001504d63e8800a82671464005413180061412097c3ad0015049e1b2800a824b000c2b2411f8a8e002a08ec0030a95046e0018500823312cc005411589a2002a089c4d900150446258800a821f000c345410b88e2002a084c0030d0d041e2ee800a81ff108400540fb928a002a07bc93f001503d64a3800a81d7175400540e78ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x134c0b1c2a302c72bfc0b1c18902c715d43b1415d838e057657f815d8a0e05763b1818881a70524069c7e301a71f84069ca9501a5048657f812182ba048617981218f6e048603281218072048604e812187da04860908afc82bb0bcc0aec0d515ed04ee10a813b841204ee08a87808093012401c4119837204660bb817281b728d406dc02b01b7046406dcaf701b72b3c06dcb0101b725ec06dca5d01b71ce406dc13901b72bb406dcae101b715d406dcb0101b725ec06dc2f301b70e1c06dc0e901b7066406dc18301b503a602180e9813603a607481ca827303144db413584fa1c3a08ec25315ed046601c811980ca0466024811982322bda02cc02b1b650146036811c80530164014c0510051031e3b580c78f86031e37b8e7680a7037c029c0c90a8101060f380418eb201063b780418b2e0106063804192ca01060958041802e010609c8041827608ba01fc633007f035c5744037861a0bf201ac10703d900ce0a48033858606ea018caed006303541f6402d960200b62ff802d976e20e200cc4dd09710046008801995ee006656e8afc802b2b7457e40118062004601a8011805a004601b8011809e0046008801595d200563348015807200563db8015802a00660d98019807e00660ea8019815a0066458801983d2014a00ac011002b2ba400ac031002b00b400ac037002b00cc0d74011807200461c8801195fa004600880158fde005657f80158092005609b8af680232c04008cafd00230104008caf300232bfc008c011002b245c57b40118082004657980118022005600c801582c6005657e801587220056020801595e600562d78015807e133a008c1630023004400ac015026b00e409ac097026b2bf409ac391026b010409acaf3026b033409ac133026b044409acaf5026b057409a4169875205a60e181699a6205a60f281699a8a05a66b08169879605a61d184ee82232bdc088c917022104d601c813595fe04d60248135872204d65228135960204d60b181358f0204d63c98135826a2bda00ccafd00330e4400cc039003304cc00cc00b003302b400cc8b1003315d400cca3700332bac00cc73d00332bfc00cc72100330064580416395fe058e01c81638092058e1c881638aea058e390816395d6058e3f28163826a2bda0aec0b702bb031401441478f6e051e01c8224808301040a3caf5028f00e40a3caf7028f03540a3c0f5028f069c0a3cae1027b112c3d341318aea1c82063cf13018f3c44063c3ef018f2bdc063c9351601010629080418082031e56f8af6808300e4020c041018f012457f40578072015a020caff00832bf4020c041018f00e4063c097018f1edc063c0bf018f038c063c831018f031c098c89f02631abc098cb01026319ec098c13302e1031e57480c7818e06ca081c9e30095038e06a8af6818f013c063c041018f00e4063c037018f00cc063c031018f00b4063c035018f2ba4063c669018f06bc063c22b018f0644063c18b018f02b4063c381018f07a4063c7b700a70a3c029c28900a7170c029c053020502fe05b80bf818a02fe05686bc812f015404bc097017f062c05fc0bf018f2b84063c177018f080c063c0a3018f0f9425c40bf831602fe04b80bf809202fe05f80c7817209a205fcafd017f048405fc7b7017f00ac05fc859017f2bcc05fc0cd017f20c405fc185017f06a405fc5b7017f171c05fc5e708f502ee01c80bb906602ee0248afe812f035457b4095810604f203ac74303c1011e03b81ce8073011c01cc02b0073272401ccae50073011c01cc23b00732bf401cc03900eb01d404acaf3012b112c04acaf7012b035404ac097012b01f404aca1d012b288404ac9ef012b091404acaf5012b025405dc1c101772b8405dc1a5017703dc0a3407d8a4201f6260807d95ea01f620f800280eb2bdc03acae500eb011c03ac23b00eb033403acafd00eb035403ac23d00eb245c03ac09700eb2b8403ac07500fb031c03ec44d00fb236c51f4079814a2b82023caf7008f2b94023cafd008f0484023c7b7008f01e4023c039008f011c03ecae100fb01f405dcaf50177025405dc0cd0177035405dc0970177032405dc917017701d405dc44d0177236c51f409595e6025622580958a4202560138095943a0b4a03ecae500fb2bf403ec12100fb1edc03ec07900fb00e403ec06500fb041c03ec9ef00fb27cc03ec9e700fb01f404ac31f012b0ae404acaf7012b03d404ac917012b04c404ac44915e501f6572807d8d8601f63c1807d83e20dd203ccafd00f3048403cc07900fb035457b407995fa01e65728079807201e603c807d95ea01f6001807d83b601f620f807d91ae09ba03cc57500f32bfc03ccae500f300e403cc06500f31edc03cc22900f32ba403cc09700f306dc03cc0c900f302dc03cc30500f3013c03cc22300f305a403cc07900fb287403eca21017d01e63db807995ca01e604b8079836e01e657b8079809e01e6032807995fe01e657e80798aea01e601c8079845201e65748079816e01e61828079844601e60b48079818a01e65708079875e01e63b08079819201e651b80798a4201e6579807983f201e657580798c6201e6580807992c601e603c807d87ca01f64ba89d680f32bac03cc81b00f319b403cc90300f3284c03cc12f00f319240b140478d92011e062877a80732bdc01cc039008f) (ReplayFast.packedGroup 6 0x1cc04ccaeb0133009404cc7fd01332c0404cc41f013304c404cc5cd0b5d01ce00a8073800a01ce5728073808a01ce576807381aa01ce57e80738f6e01ce09b80739c5a01ce57f8073812e01ce6d980739ad601ce16f80738e6a01ce0e18073806601ce027807381ae01ce649807380ee01ce0e2807380e6026623180999b8a026600d809982ba02666b08099877e02666e080998ea202661e780998d2e02667568099828a02663f280999602026632580999b9e026639f8099879602661e6809986be02663b78099818e0266579809995fa026648b809981aa026607b80999cfe026604b80998f6e026610f8099842a026604580999e3e02662f58099930a02663fe80999ebe02661328099883e026625180999d2e02662e680998d4e02665098099946a0266098809994aa02666fa82e0808b2bdc022c005008b2bfc022c015008b2bd4022c6e3008b2b84022c0c5008b03dc022c175008b049c0b84033800a00ce572803395ee00ce1298afc800b0014019c10515f900160028afc804b0854012c21f004b2bdc012c0f70e150016090800595fe0016164800596020016022800595ee0016080800581860016002802581ee009606e8025804a00ce5708033815200ce579803395fa00ce082803395fe00ce024803380660266580809985920bb2019c10900672bb4019c00500670404019c0c3006703dc019c0dd00670094019cae10067010c019c54300670af4019c2150067087c019ca97006710e4019c81d00670264019c41f00670bb4019c4c500670b24019c149006700cc075c5ef01d7001c075c46f06d100960628024808b2bdc022c0f7008b0414022c101008b030c022c015008b2bd4022c165008b2814022c0eb008b0494022c04501ff01bc07fcae101ff0f7407fc30901fd042608281098092042657b8109959e04264f28b00820b2bb4082c7b7020b0194082c1d115ed0406080810595da0416032810595fa04163db810583a22bda080caeb02030aec080caff0203012417940ff95ea03fe57980ff86de0d4a06ec06d01bb037408740eb82ca03ae4fd805081a30f9401a409995ee026648b8099918a2072022caf7008b2b3c022c215008b087c022c439008b03dc022c0c3008b0014022c21b008b03fc022c1e1008b0494022c985008b0af4022c91d008b02dc022cae1008b2bcc022c04509e1014657b8051959e03fa01acaf7006b2b641ad402581ce042200acaf7002b00d400acae5002b0054012c25315f9005600a802595fe009602480258436009610f802582160096403802582ca0096012805181660146061805195d6014615d82f2804b2bfc012c015004b0094028c03500a32b94028c04900a3201c028c16500a32bdc028c21b00a3087c028c10b00a301bc028c0eb00a306f4028cae100a3061c028c1a100a30f4c028c41f00a3172c028c81f00a32534028cb0100a30b24028c64d09f5009657f8025802a0096012805181a2014658080518592014602482f2804b0054012caff004b0124012c165100d005657f801595ee0056576801581aa005601a801595ca005610d8015843e00560858015800a005610a80158f6e00560d3801595c2005600a8025818600960b1802584be0096113802580a2009605b80259602009604c802595be0096460802583b20096523802589fa009615e802595fa00962b88025831a00962c68025880600962e0802595e60096082802584e6009601281018602110a04ccb0101332bdc04cc0d50133086c04cc21f0133042c04cc1a701332b8404cc03501332bf404cc11101332b7404ccaf30133011404cc0990201005657b801595da005606a80158436005610f8015821600560d3801595c2005601a801595d6005600a815182860546059815180de232a0a1caf7028703540a1c21b0287087c0a1c10b0287069c0a1cae102872bf40a1c11102872bcc0a1c04502872b940a1c14302a309b40a8c81f02a322fc0a8c41f02a323040a8c2bd02a3060c0a8c4c702a30ce40a8c33102a305440c4c303074d060e21781838876015a01acaf7006b00d40c1caed030703540c1c01503071edc0c2403595fe00d657b8035842a00d610d8035843e00d60ba8035824e00d20bac04902eb0aec1794035806a2baa084c0c30211050e57283b481530114054c0a90b8904060a181008197030c065417182c62baa0a1c16502872c040a1c1710287013c0a1c7b702872c040a1c4fd02872b940a1c2150287086c0a1c21f028706340a1c061028708ac0a1c0fd028708940a1c2270287050c0bac21102eb02dc0bac285132d05c610d8171843e05c6085817182ca05c60d38171813205c615e81d881332b9404cc89d0133126404cc4910133193404ccae501330af404cc21b01332bdc04cc253013305c404cc5490133206c04cc0b701330ba404cc06f013105c657281718a16084a0b1c21502c7086c0ba40d18436034610f80d18216034610a80d195ee034646084ec80a30344028415d9a8e057646481ce8197041c065c21b0197087c065c10b01970854065c0350197032c0844135824204d639c8135826a034e37280d2826b04d40aec7ad15f904d639c8135824204d60ae81358d9204d65708135882204d63658135832204d60a48135808604d60ea8135826a058e5258afc82bb1ce40aec12102bb05240aec15d02c7)) (q (ReplayFast.packedGroup 6 0x12e716804b809238ba01ec0e7007b0bdc01ec6c5007900ee574803b808a00ee01d804b946e012e00d804b8072012e364804b95c2012e365804b8d86012e0c8804b8582012e42c804b95e6012e4e2804b93e2012e074804b896e012e025805393f6014e57b805395b2014e00a80538b16014e2db805387fa066a022c01b008b00e4022caed008b00ec022c6c9008b2b84022c6cb008b0644022c04500a70bb4029c2c900a72ba4029c0e900972ba4025c01b009700e4025caed00970524025c75f009728dc025c54f0097095c025ca4b009704bc025c0d3082101160c880458036011601c804595da0116364804595c2011642c804595e601161608045807601163b98045946e0116365804582ca0116021804583960116226804581b60116022804b802a012e574804b949a012e0cd804b836a012e0e381548077006c01dc03900772bb401dc03b009700cc574403b8076012e364804b95c2012e021804b8322012e57b804b8096014e5798053922e014e44981ca8097064442d403d88d600f62df87168077064401dc03b007b216c579403b8d9200ee570803b808600ee00d803b807200ee365803b832200ee160803b839600ee226803b8e7200ee09d803b8f0200ee485803b822a00ee57b803b976600ee404803b82fa00ee0cd803b9536277200dc01b15ed008e22682448037094c00dc023003700c400dc05d00372bfc00dcdb30037006c01dcf5f007705ac01dc7350077070c01dc9f7007702bc01dc09d0077049c01dce2f0077052401dc03b007b1eb401ec427007b1ee401ecd3d007b2ba401ecdcf007b37d401ecc93007b279401ec8c9007b0fa401ec0d7007b1f0401ecf7d007b2c0401ecd5f007b03b401ec077007b079401ec697007b24d401ecdc5007b073c01ec3a3007b1d3c01ec089007b370401ec75d007b36f401ec73f007b12ac01ec737007b1d6401ec0c7007b1d5c01ec76f007b18ec01ecf8d007b00f4025cae10097039c025c1390097029c025c0c500970304025c20900971f340a6403d9e3e00f60c6803d808600f609e803d8ce600f6579803d8b0600f60ed83408077094c01dc023007700c401dcaff0077017401dc09d0077052401dc0af0077201c01dc127007700ec01ecae9007b001401ec9e5007b0aec01ecb01007b012c01eca37007b0f0c01ec0c3027d00ee129803b804600ee018803b826a00ee39c803b801600ee42d803b827200ee579803b95c200ee3d3803b889a00ee353803b845a00ee51b812e80632bb4018c06500631edc0184023804600ee576803b812e2bfa011c0530047094c011c1790047029c011cae100470674011c05d00472164011caf30047245c011caff00470484011c0af0047201c011c05b00470524011c07300471524011c43d004702fc011caf5004701c4011c21700470214011c0cb0047107c011c4c5004724ac011c09500471164011c1dd00471544011c1d5004700ec011c03d0047008c049c0931605032e12987fc817f0ca41784073833a01ce090807387ca01ce07a807381f601ce03380738b5601ce57a8073825e01ce151807380e201ce3ed80738dce085a029c05300e72bb4039c09715fd014e02e805384a6014e0bc80538242014e0578053900e014e0298073889a01ce1298073824201ce0a4807380e602fe48380bf80ba02fe06180be80e7241c039c21b00e70824039c21d00e72c04039c33f00e7290c039c0731365030e48380c38436030e10480c3843a030e2ba80c384ea030e1e180c38e3a030e26280c38ade0cfa05fc2c9017f2ba449c405384a6014e483805380a602fe57a80bf81ea1522029c21d00a725f4029c4c900a72bcc029c4c100a72624029c15b00a7068c029cb0100a715bc2d5401d820e0072025c0530097012c05fc959017f03ec2a040bb819202ee08a80bb93fa233202ec0bb00bb2bb402ecaf700bb094c02ecaff00bb049c02ec12100bb052402ec05d017f2ba405fc005017f0b2405fc175017f02fc061c1230187029c061c11501872b84061c05f018704f4061c18d01871e9c061c09b01872bd4061caf3018710f4061c4bf0187175c061c0710187245c061c0d10187267410b40bf946a02fe51b80bf878602fe0a680bf8362134a02ec0bb00bb2bb402ecaf700bb094c02ec12700bb048402ec14900bb1eb402ec00b00bb04d402ec32500bb050402ec11700bb16bc02ec40f00bb0f0c02e40bb95ee02ee57f80bb80920802057c065015f2724057c121015f171c05d40a98bfe02a6508882a80c3032c030c1ff00c1029e073817a81332b9404cc04901330b0404ccaeb0133049c04cc25301331eb404cc00b01330264053c0c9014f0314053c0df014f06dc053cae1014f072c053c80b014f1134053c245044d0266572809980920266160809995d602663d680998016026639c8099824e02661278099814e02660f780a280e715d44154061820e02ba022c049046900ce164803380920bca00acafd002b27ec5094005808a0016576800581c6001600a8005800a00ce57f803380660186022806195da018603980618f6e0186572806195ea018610a80618436018610f8061906201862e38061809a018605f806180c2026607e8099828e02660f08af680e72bdc039caf300e70114039caed00e71edc039cafd00e700cc039c0f700e70354039c91700e7) (q (ReplayFast.packedGroup 6 0x12e206804b92a6029a024cafd00932c04024caff00930144024cacf0093062c024cae50093029c024c21d00930824024c12300931524024c067067d011e01f80479602011e57e804780a2011e5678047808e01260c5804995ca01260538049843a01261048049867e01264718049838e01261f28482808f00fc023c14b008f05dc023c173008f0f9425c404195fa01065678041948a010649b8041939a0106226804195e60052000cafd00032b84000c19300032164000caf300030004020cb0100832914020cacf0083081c00a4001801a0006576800195d60006570800195fe000611a80019b9a00061798001829200067c6800195fa00060c9800190b200065798001922e000673f80019a7a00060b580018e6a00060e1800187d200066fa8001807e00067be80019c5e00061038001926e000605c80018086000607480018862000621e80018e7200062a880019a52000678f800180f600066988001863600066a2800186b20006298800182ae00066b0800185f6000607680018e3a00061f28001814200066e380018a1200062ba800191f2000601a80018ece00063a78001927200066e080019ebe00063a480018d2e00063ae800184a6000656780018e7e000620f80018956000657280019ad20006325800187aa00063ac8001904200060638001813e00063cb80018ede000631d80018002010664980418a5e0106030802995ea00a6014812880032bac000c16b00031cd4000c1c3000334c4000cd450003356c000c6bf000336f4000c737000337d4000c3e9000303b4000cd6100030bec000cdc700031d3c000c75d000312ac000cdc100031cfc000c75900031dbc000ce790003027c000c63b00031424000c76700031a5c000c0c7000339fc000c0490003082c000c001008303c4020c221008304ac02340019bea0006575800182d6000639a8001838600061f4800181da000669880019a8a00066b0800185f600066e380018e9e00063ae8001895600066e080018e7e00063ac80018ede00062cd80018b2e000675280018a1200063b380018d2e00060638001800201064b280418082012e0148926809337d4024caeb009305ac024c7350093070c024c3e9009303b4024cd3100933514024cd6100930bec024cdc700931d3c024c75d009312ac024cdc100931cfc024c75900931dbc024c59b0093165c024cea500931424024c76700931a5c024c0c700930004024ce7f00932bcc024c85f00931d2c024ce6f00933c44024ce850093253c024cea100930f5c020403f82ca00fe006803f85d62bb201ccafd00730e0401cc19f017500c657e80318e8600c639c80318e8200c65748031863e00c60028031948200c64fe8a1280472bf4011c38100472004011c74300471ce4011c8ab00470c7c011cae900472904011c0050047115c509401194b62bfa006c7b7001b2bf4006c023001b00e4006c00d00232bac008c01100632c04018cad100632bfc018c049006319ec018c1b9006300c401fc831007f061401fc069007f2bcc01fc25b007f10c401fc43d00ad00c606a8af68023008c008c5750e41003657e800d95fe0036024800d801a004609b8af6801b00e4006caff001b008c006c00d00232bcc008c0690cf5003657b800d95fa0036006801182222bd2006c0d5001b2bf4006c023001b00e4006c575001b1fac006cb01001b1c84006c7e5001b04b4006c5c7001b3e34006caff001b0124006ca37001b28d4006cf7d001b00c4006c3d5001b258c006c00d002302b4008c8b100231a34008c06b0419003648b800d8096003669e800d82d6003639a800d838600361f4800d8046003602c800d8fca0036574800d9192003601c800d803600366b5800d8aea0036096800d809e0036649800d9b9e0036002800d807e00360b4800d8ede003603b800d9a6200363f5800d96020036008800d889a00364de800d83a600364cf800d8bae003678f800d882a0036006805b860e2202008c7eb00232c04008c96300230354008c7e500232ba4008c5c700230124008c023002315d4008c32f002303e4008c08f002319cc008c01100b710f402dc41500b706ac467401195d20046008805b8bae016e18d805b9172016e249805b8106016e067805b837e018a018c023006315d4018caff006326d4018c91700630354018cae9006304b4018c9c500630344018c32f006325d4018c03100b719cc02dc04300b71c6402dcae100b7211c02dc41501c100c65748031807200c60c78031815a00c645880318bae0a32011c03900472bfc011c7b7004704cc011cafd00472bdc011c04900470814011cadd004700c4011c0d50047016c011c0c500470324011cae10047008c02ecae900bb176c02ec6af00bb2bac02ec80b00bb278c02ec06f00bb01c402ec1a500bb02cc02ecaf500bb107c02ec8c100bb050c02ec11300bb19dc5794023836e008e00280238396008e011811480b72bdc02dcafd00b72b7402dcaff00b7012402dc0d500b700e402dc09700b723cc02dc20500b707f402dc5c700b71edc02dc13300b71e0402dc05b00bb216c02ecaf300bb033402ec91700bb1a9c02ec2b900bb113402ec66d00bb14b402ec0fb00bb103402ec24d00bb07ac02ecab500bb01d418c405b8072016e04b805b8f6e016e06a805b8d5e040a029c91100a703ec029ca330d61) (ReplayFast.packedGroup 6 0x2124010c02f0043082c010c19b00430204010c1490043071c340401f815a007e401801f95ca007e07c801f8292082a00cc00f0033031400ccae10033032400cc1b7003300fc00cc1cb003319ac00cc1fb0033133400cc4c900332bd400cc5e5003315c401340178026005e0078017818a005e57080178192005e0db8017807e005e57e8017822a005e4fe8017802e00665748019949a0066116801988ee00662268019852a00660258019889e00660e5801983320066450801991be1e8200bc00d002f2bb400bc03315fd004e00780138192004e00680138582004e5758013807e004e57e80138ec2004e39c801395d2004e0028013822a004e4fe8013848a004e23b8013889a004e025876c801f0004007c00d001f0b04007caeb001f2bf4007c00f00270e04009c73900272794574400f801a003e576800f95fe003e007801395ca004e0198013801a004e57f80138582004e57580138002004e57e801395d2004e3d6803a801f0034007caed001f2bfc007c2c1001f2bac007c03f001f2bf4007c711001f006c007c9e5001f2bdc007c173001f2ba4007c04f013100060008af6800f10f4260400195fe0006000800781ea001e57a8007882e0152000cafd00030004003cae9000f0034003c03f000f2794003cb01000f2b3c003c005000f001c007cae5001f062c007c849001f01bc007c0a3001f003c009c16f15c1001e006800795fa001e01f80078002001e5748007800a001e57f800793ca001e5808007959e001e003801395c2004e0c9801385e6004e49780138136004e1358550801f064c007c001001f2ba4007c00d001f2bfc007c2f3001f02dc007c551001f09ac04d400781ce001e0b780b080032bfc000c00d00032bb4000c001000f00fc003cafd000f0b04003c2f3000f2c04003c149000f103c003cacf000f001c007c00f00270604009c1950027004c00bcaf3002f112c00bc0170033013c00cc067003302a411c401795fa005e567801795da005e11b801786ee005e2a480178786005e266801793fe187a009cafd00272bb4009c2c100272c04009cacf00270bcc009c013002f15dc00bc237002f00d400bc5ed002f15d438e401395fa004e2078013809e004e033801384b2004e1858238801f001c007cafd001f0034007caed001f0004007c2c1001f2c04007cacf001f0bcc007c40f001f00fc007c85b001f2bcc007c00f00270f94009c04f0027019c009c019002724e4009c25900270c2c009c61f00271324009c9c31115003e160800f9602003e57e800f959e003e11b802a800f0034003caed000f0004003c2c1000f2bf4003c03f000f001c007c2f3001f0524007c40f001f241c007c917001f2bcc007c9cd001f2b84007c44b001f2c04007cacf001f01f4007c01d001f2bd4007c36f001f1334007c9ff001f00b4007c83f001f019c0b0400795fe001e57280078316001e00680078002001e40380078c56001e17980078526001e138800781de1542000cafd00030004003c007001f2b94007c253001f078c007caf3001f270c007c917001f24e451a40078002001e003800f9a7a003e575800f82d6003e39a800f8386003e1f4800f9bea003e01f800f9efa003e57e800f801a003e576800f9c5e003e00d800f93ee003e6b4800f81da003e6af800f8a12003e1df800f9b8e003e3b3800f8d2e003e57f800f900e003e179800f82be003e0b3800f8042003e78f800f8326003e49b800f939a003e05c800f8086003e04d800f8082003e0a7800f8aa2003e7c6800f889a003e579800f9cfe003e4fd800f810e003e13e800f80fe003e580800f8c96003e18d800f9b9a003e26b800f8f2e003e298800f82ae003e3a7800f8e3a003e1f2800f8142003e3ae800f91f2003e01a800f8956003e6e0800f9ebe003e3a4800f818e003e39f800f883e003e3ac800f9042003e3b7800f807a003e0078013803e004e0e2801385aa004e04f80138c76004e0148013883e004e1f28013820e004e1a7801393e620ea007c791001f1e74007c017001f003c009c013008f090c023c08d008f0924023c467008f07dc0fa403d8496029a010cae100430314010c03f00432b84010c0e7004302c4010c05f00432bd4010caff0043105c02a400195d6000601f8001800200860248021808e0086010803d814e00f61a3803d95fa00f657f803d807a015e56c805780ae01661f2805981ea01660ab80598032016657a80598a22016625c8059934a01664b180598156016626f80598aa20166119831a80af00fc052403d804200f6024803d807a00aa027c0f5009f0f8c57a403d801a00f6179803d900e00f657e803d807e00f6053803d803600f649c803d84b200f6025803d834600f625e803d8ade00f6264803d937200f6515803c809728a40d540218092008657e802195ca0086129802195fe0086006802195da0086572802183c600865798021831600860a58021900e00860b3802182be008601f802195fa008642480218c560086010804b8232012e49c804b889a012e2e6804b81e6012e264804b81220e92024c03f00932bf4024c9170093241c024caf30093029c024c1e315c9011e57580478002011e57e80479602011e56780478ff2011e5228047807e011e02380498aea012657f80499056012612c804989ba0126024804b864a012e0d5804b81b2)))) (q (q (ReplayFast.packedGroup 5 0x754003c1cd000f0644003c18d000f063c003c17f000f112c003c017000f00e4003cae1000f1d54003caf3000f0024003c015000f00c4003ca43000f014c0f040038002000e00780039602000e006800395da000e57f8003807e000e57e800395ee000e56780038006001e00e800795ea001e0098007800e006e579801b8896006e4f8801b802e006e00c801b8096006e137801b945e006e00f801b80a2006e509801b8176006e522801b9486006e1c0801b95d2006e18b801b82ea006e07d801b95d6006e087801b803600863e4871a803f0af400fc971003f0e0c03c401995ee00665678019823e00664fe80199222006607b84ec802f032400bc381002f1cf400bc743002f2ba400bc17515d5001e57e800795ee001e5678007922e001e4e28007918a001a009cafd00272bdc009cacf0027107c009c36f00272bcc009c91700272714003c0171425000e57e8003801e000e580800395ee000e5678003807e000e003800395e6000e22580038356000e260800380060e22003cafd000f003c003cb01000f2bdc003cacf000f0004003c00d000f2bb4003caff000f00fc003c917000f076c003c025000f004c003c0070033130400cc6270033113400cc0bb0033284c00cca450033290c00cca4100332ba400cc17500332bac00cc0a700332b8400cc043003311bc00cc9d70033056400cc00900330f9400cc1b50033104400cc0230033210453440138002004e57e8013801e004e580801395ee004e5678013807e004e0ed801395ea004e48b8013801a004e576801395fe004e20f801382b6004e2bb80138192004e1f28013802e004e5098013889a004e4f88013802600661c0801995c200660eb801981ce030200bcaf7002f2b3c00bc40d002f291400bcaab002f2ad400bcae9002f05d40f940138086004e0e680138396004e264801382a6004e1308802801f0034007cafd001f2bdc007c00f00271eb4009c9e515d1003e000800f801e004e064801381be004e045801380da004e6498013801a004e57f80138582004e575801382d6004e6d980139efa004e57e80139c5e004e69e80138026005e08e801795b2005e567801795ca005e6b48017808a005e7c6801793ee005e1ea801781b6005e22f801795d2005e46480179e3e077a009c00f00270314009cae10027037c009c1b7002702dc009c00d00272bb4009caff00270b04009caeb002700fc009cafd0027004c00bc0170033001400cc11b003303dc00ccae9003301bc00cc019003f113400fc44b003f10c400fc43d003f2bcc00fc917003f0d1400fc385003f16bc00fc82f003f28d400fc5b7003f007c010c1d50043) (ReplayFast.packedGroup 4 0x1657e8005823a0016007800596020016002800795d6001e0ba8007881e001e213800795d2001e00a80078b72001e152800795e6001e2ba80078786001e225800790b6001e02680078022001e0cb8007839a001e0c7862e800b000c002cae5000b2bf4002c11d000b003c002cb01000b0014003c7ad000f2914003c00b000f00541ca400580020016006800595da001657f800580060016572800585e600160a4800595ee001657e8005823a001600780059602001601f800595d20016002800782ea001e05d8007800e002600480138432004e07d80139222004e08f801382e6004e53480139426004e20f80138652004e03780138e22004e0f780138b6e004e57a8013841e004e01c8013831e004e01b801383d2004e1ab80138512004e0b685d680130034004caed00132bfc004c17500130014004c0010013000c004cae500130bcc004c14900132bdc004cafd00130474004c00f00132c04004c03f00130024009caf30027216c009c1910027005c1dd400995ee002657e80098176002600a80099486002605a8009836a00260e384bc800f0034003caed000f2bfc003c003000f2b94003caf7000f003c003cb01000f2bf4003c11d000f0004003c005000f02ec003c175000f0bcc003c149000f201c003c03f000f0394003c279000f)) (q (ReplayFast.packedGroup 3 0x1e00780079602001e01f800795d6001e0ba8007881e001e213800795d2001e15280078016001e579800790b6001e0c88007831e001e004800680172bf4005c91700171734005c27501990026575800995ca00260868009884a002600880098c6a00261f28009817a0026050800980de00260f48009835a02ca003c00d000f2bb4003c005000f0134003c44f000f2bf4003caff000f000c003cae5000f0bcc003c427000f103c003c175000f1134003c04b000f0524003c00f000f2c04003c03f000f155c003c62f000f2274003c1c900310016006800595da001657f800580060016572800585e600160a4800595ee) (q (ReplayFast.packedGroup 2 0x160a48005800a001e22680078096001e3d3800795c2001e00380098012002e10e800b802e002e388817a80132bdc004cb010013047c004c323001324442fa40078006001e5728007801a001e5768007800a001e22680078f4e001e5708007818a001e57f800795ee001e403800785e6001e57e8007823a) (ReplayFast.packedGroup 1 0x6800195da000657e8001807e0006000800395fe000e0078003800600165728005823a0016179800595ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000102001000000000101021001000000001101020002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000102001000000000101021001000000001101020002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000102001000000000101021001000000001101020002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 48, 56, 60, 96, 108, 113, 120, 128, 168, 181, 188, 252] 0x1000000000000000102001000000000101021001000000001101020002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 60 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j2.mp hpred)
