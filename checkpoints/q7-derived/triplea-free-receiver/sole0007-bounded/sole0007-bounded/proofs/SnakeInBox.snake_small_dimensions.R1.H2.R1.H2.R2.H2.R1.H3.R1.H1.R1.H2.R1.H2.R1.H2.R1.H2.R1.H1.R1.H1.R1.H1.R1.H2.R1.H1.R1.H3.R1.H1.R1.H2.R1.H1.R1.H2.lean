import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12c828))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x60040)) (.fork (leaf 0x1161a7) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x15a2744888d) (leaf 0x11d633270))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc3d802fe)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3c841) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1e23b4588ad)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f19b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xdc5b1360)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1c237c6785f)) (.fork (leaf 0x1021f43a85d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762ac5188b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2644b887) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd1d9c336)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63b4758e3)) (.fork (leaf 0x19222443885) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb8d6a2d2)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15a29451885) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xe75c7250)) (leaf 0x1e2384688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(filled h 31 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 12 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 2 4 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ba3546689d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1a22c44888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23c4748e5)) (.fork (leaf 0x18a29444885) (leaf 0x1338b6))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11a804)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10ea1b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0xe0dba372)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1b634c2d853)) (.fork (leaf 0x1622b45282d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x124818)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x113189) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11d80a)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x15229c51887) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0xeddd4254)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7c078)) (.fork (leaf 0x1d22a452829) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1e23bc768e9)) (.fork (leaf 0x11218d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xc7d8830e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x12621441803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb212423809) (leaf 0x119882)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xdedb636a)) (leaf 0x19e32463847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1181df)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x18220420831) (leaf 0xa213424845)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x114197) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda19431825) (leaf 0xd45a1246)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15226448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbb56f2dc)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0xeadce252)) (leaf 0x1e238468891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 13 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1fa2043e87b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x6a0940a805)) (.fork (leaf 0x15a2ac5188b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xced96242)) (leaf 0x1822fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23a4648a9)) (.fork (leaf 0x12e23c44887) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb65652c8)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1c629c51883) (leaf 0x142854))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xe45c124e)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x104e02262))) (.fork (.fork (leaf 0xca13422805) (leaf 0x19231444885)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1161f7)) (.fork (leaf 0x1b62744d81b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12581a)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15626c4788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc157b2f4)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x15229c43827) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0xf0dda256)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 1 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 18 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fa3846e8db)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x6604c)) (.fork (leaf 0x15229c44829) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1e23bc5786f)) (.fork (leaf 0x15a2344280d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xc5d84306)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x10e21441803) (leaf 0x108609264))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1e23a4688c9)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1ba2744681d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12681c)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x15229c14827)) (.fork (leaf 0x1121ab) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x16e2644b817) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xd2d9e33a)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19224444885) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11c808)) (leaf 0x1111b3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x15a2a452885) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0xe8dca252)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 6 2 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 3 0 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 2 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fa3744e85d)) (.fork (leaf 0x10817b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x9211404805)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a62cc4b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xccd92242)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d2394648a9)) (.fork (leaf 0x3105209411821441004) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb45612c0)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d639c71863)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xf21d434865)) (.fork (leaf 0x15a2944682d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13a26c4981b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd85a9248)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15623c4688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xbf57723a)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x15e2a453827) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x12b8a6)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 1 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23bc688b1)) (.fork (leaf 0x12223c46889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc958b240)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14a22442883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd216428849) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e27c4d88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xdfdb836e)) (leaf 0x3a06c0d019231044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1fe2043f87b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x19a32c2684b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xd55a3344)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19226444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbc5712e0)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x15a29442825) (leaf 0x1468dc))) (.fork (.fork (leaf 0x105177) (leaf 0xec5d1254)) (leaf 0x1131d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 7 2 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 10 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 17 2 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfa1ec3685d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13225c49817) (leaf 0x127e48276))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xd0599244)) (leaf 0x1822fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x14e23c43883) (leaf 0x134838))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xb7567236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xe5dc4250)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1da394718a5)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc74879)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0xdb5af35c)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x15a2744688b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc257d23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x4e01c)) (.fork (leaf 0x16e2bc53827) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0xf1ddc256)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 9 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 2 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 12 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 5 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 18 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f636c6989b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf35df258))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc3)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fe3c47786f)) (.fork (leaf 0x15a27446885) (leaf 0x11de34466))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0xc4581300)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x12621c42883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x13a26c4681d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdcdb2362)) (leaf 0x3883906a0cc19031461044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1fa2043e86d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13225c43817) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd259d338)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19226444887) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb9d6c2d6)) (leaf 0x3643c85d0b416628849032))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x16a29451885) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x129822)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 12 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 2 6 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1fa3746689d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10a20c02803)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1a626c4b893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x121812)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18a23442805) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xb3d60234)) (leaf 0x1e22c454891))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x110a1f)) (.fork (leaf 0x1c629c528a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x12789e)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d639471863)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1ce38c33863)) (.fork (leaf 0x1da2c45682d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xd7da8248)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x11e23445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xbe57523a)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0xeedd63aa)) (leaf 0x1b634c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 66 [70, 98, 2] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 1 1 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 11 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 4 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7f07e)) (.fork (leaf 0x1d22c454829) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1e23bc748d1)) (.fork (leaf 0x11718d) (leaf 0x139842))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x120810)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14624c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd214424845) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b736c)) (leaf 0x1d2324638c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x19231c24847)) (.fork (leaf 0x15a2ac5288d) (leaf 0x181efc5f6)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x12be5049e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd4da2246)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1922a44c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbbd702de)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x12a824)) (leaf 0x3a03c0688ce19832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1c237c6d85f)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd212414809)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13225c49887) (leaf 0x13b846))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x122814)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a454869)) (.fork (leaf 0x18e23c44887) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11b806)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1c62ac51883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1288a0)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x105603404))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x19a31446885)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x17626c4988b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd219424829) (leaf 0xdadae24a)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1e23bc758af)) (.fork (leaf 0x1962ac4788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x42004)) (.fork (leaf 0x15e29c51827) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0xf15db256)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 12 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 83 [81, 87, 19] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x73)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x114a27)) (.fork (leaf 0x15a2744680d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xc6d8630a)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de39c718c7)) (.fork (leaf 0x11621441803) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xb212423845) (leaf 0x1e23b4688cd)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xde5b524c)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1141df)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b4558a5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1141f5)) (.fork (leaf 0x16e25c49887) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xd219431825) (leaf 0x123896)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19226444885) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbad6e238)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x15a2a452825) (leaf 0x14585a))) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0xe9dcc252)) (leaf 0x1e234464891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 6 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 13 2 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 3 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1151dd)) (.fork (leaf 0x1021f43d86d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3a05406805)) (.fork (leaf 0x15e2b45582b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1a62cc4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xcdd94242)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23c4748a9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb55632c4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0xe35bf24e)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d638c51863)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x131832))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1da2b44682d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x10d1f7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd95ab248)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13623c45883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc057923a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xf21dc34859) (leaf 0xf05d9256)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 1 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 4 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 18 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fa3846e85d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1a22444788d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xca58d240)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18a23444885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19216424809) (leaf 0xb2d5e2ba)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xe05b9370)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1fe2043f83f) (leaf 0x130830))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3605009912c25044018) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xd65a5246)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10e189) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbd5732e4)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0x10c177) (leaf 0xecdd23a2)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 10 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 3 1 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(bitC h 58 0 5 (by decide)),(prev h 17 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a2ac4582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x128649490))) (.fork (.fork (leaf 0x10115f) (leaf 0xd159b244)) (leaf 0x1fe3045f89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1161e9)) (.fork (leaf 0x3185309611021c41006) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba13425845) (leaf 0xb8569236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0xe65c5250)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1ea394718a5)) (.fork (leaf 0x1021fc3e879) (leaf 0x106605408))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1622b4548a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x105169) (leaf 0xdbdb035e)) (leaf 0x1ca35462885)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1e23bc738af)) (.fork (leaf 0x13a24446885) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc357f2fc)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1f22043c869) (leaf 0xf25dd256)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 18 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1be36c6989b)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x43)) (.fork (leaf 0x15229c52889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3c4778af)) (.fork (leaf 0x19a2b44888d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc458123c)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1021f43c841) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xdcdb224a)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1fa2043e875) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1a624c29813)) (.fork (leaf 0x1762ac5182b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2644b887) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xd259d244)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15226444887) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb956b2d4)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x15a29451825) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xe7dc8250)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 5 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 12 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 9 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 2 5 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2a04c02803)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x340580a012223044010) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xcbd90240)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18a22442805) (leaf 0x10be10266))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11a884)) (leaf 0x1822c454831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10f1fb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x12781e)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3783f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1ca38c32863)) (.fork (leaf 0x1622b44682d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13e2744d893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xd75a7248)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x117189) (leaf 0x11662526c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x11d88a)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x15229c51827) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0xee5d5254)) (leaf 0x1ae34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 66 [68, 98, 2] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 11 2 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 3 1 5 (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e07c)) (.fork (leaf 0x1622a444829) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e23bc768d1)) (.fork (leaf 0x11518d) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc8589310)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14621441803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb214424845) (leaf 0xb0559232)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xdf5b724c)) (leaf 0x19231c43847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18220420821) (leaf 0xda19426845)) (.fork (leaf 0x1622b45582d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x115197) (leaf 0x12be50278))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd45a1340)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19226448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213424811) (leaf 0xbbd70238)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x16a2b452885) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xeb5cf252)) (leaf 0x1e238468851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(inc h 0 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 10 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11e21c07807)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x13e2644b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xcf597242)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e23a464869)) (.fork (leaf 0x14e23c44887) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb6d662ca)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x128820)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d2394718c5)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x15a29446885)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x158900)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1181f7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12589a)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19626c4788b) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11e80c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ce2a453827) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xf0dda3b2)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 1 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 18 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1c23746d89d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x78070)) (.fork (leaf 0x1622a452829) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xc6585308)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14622c42883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1c2374688cd)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12689c)) (leaf 0x1131c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1101df)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1161ab) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1ae2644b817) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x123816)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15226444885) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11c888)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xe95cb252)) (leaf 0x1e2384688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 6 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x1021f43d875) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11221404805)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1a626c49883) (leaf 0x124e42482))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xcd593242)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3105209411021441004) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb4d622c2)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c629451883) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0xe2dbe24e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1021f43c875)) (.fork (leaf 0x1da2b45282d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1762744d88b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xd8daa248)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23b45686d)) (.fork (leaf 0x19623c4688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xba15429815) (leaf 0xbfd7823a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16e2a453887) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1f22043c877) (leaf 0xefdd8256)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 1 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 4 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 18 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1f61f43d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1622444788d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc9d8c240)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18a23442883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb255d2b8)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231844048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1fe2043f85f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1da2b45588d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xd5da4346)) (leaf 0x1171bf)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3103205409011221842008) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xbcd722e2)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1ca2d452885) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x106a0b) (leaf 0xecdd2254)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 66 [65, 70, 98] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 63 [64, 47, 127] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x12223c0880f)) (.fork (leaf 0x1d62b45588b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x128649276))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xd0d9a244)) (leaf 0x1fe3045f8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1131e9)) (.fork (leaf 0x14e25c47887) (leaf 0x10f617268))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xb7d68236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x143856))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0xe5dc4386)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea394718c5)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23d474879)) (.fork (leaf 0x17626c4581b) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xdbdb024a)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x54028)) (.fork (leaf 0x16e29c43827) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0xf1ddc3b6)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 15 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(prev h 18 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x64048)) (.fork (leaf 0x1d22a453889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1e23bc6786f)) (.fork (leaf 0x19a2b446885) (leaf 0x11e635270))) (.fork (.fork (leaf 0x105159) (leaf 0xc4d82302)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d239c718c7)) (.fork (leaf 0x14621c42883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1fe3ec5f8bb)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ba2744d81d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xdd5b3364)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1c628c31823)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xd2d9e244)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13224444885) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba56d2d8)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1298a2)) (leaf 0x1e2384688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 9 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 2 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x102a03) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5209404805)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1a625c49883) (leaf 0x124641274))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121892)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3105209411822042804) (leaf 0x10c611420))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xb4561234)) (leaf 0x1e22c454831))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0x108a0f) (leaf 0xe1dbc24e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ca38c51863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c35863)) (.fork (leaf 0x1da2b45288d) (leaf 0x188f0a612)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1762744d893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xd7da834e)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13623c4688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xbed7623a)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x12b826)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 14 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 11 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 4 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1d22a444829) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23bc748b1)) (.fork (leaf 0x13e23c4580f) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x120890)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23c4748e7)) (.fork (leaf 0x11a22442883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb155b2b4)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdfdb824c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1021fc3d877) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf21a42c849)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x12c651278))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xd4da2342)) (leaf 0x37c3f8600bf1742b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbc571238)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1ca2b452885) (leaf 0x14685c))) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x12a8a4)) (leaf 0x1121d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 10 4 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1fa1f43d875) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fa3e47a875)) (.fork (leaf 0x16e2644b893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x122894)) (leaf 0x1fe3045f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23a4648a9)) (.fork (leaf 0x12e23c43883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11b886)) (leaf 0x16a2cc51893))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0xe55c3250)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x107145) (leaf 0x1d232454889)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23dc7a879)) (.fork (leaf 0x17626c4981b) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xdb5af24a)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23bc7586f)) (.fork (leaf 0x15a23445885) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc1d7c23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4c018)) (.fork (leaf 0x16e29c51827) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1f22043c875) (leaf 0xf15db3b4)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 15 2 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 5 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(prev h 18 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf3)) (.fork (leaf 0x15229444829) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1161ef)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc758730c)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1de39c718a7)) (.fork (leaf 0x14624c42883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb214424847) (leaf 0x119802)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xdedb624c)) (leaf 0x1181c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x116a2b)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1021fc2083f)) (.fork (leaf 0x1622b45588d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1161f5)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xd3da0246)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13222442809) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xbb56f238)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x16a2a452885) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xea5cd252)) (leaf 0x1e234464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 10 2 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 3 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021f43d85d) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x9a11406805)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1a62cc49883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xce595242)) (leaf 0x1fe3045f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23c474869)) (.fork (leaf 0x11e22443883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xb5d642c6)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xe3dc024e)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1318b2))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x15229444885)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x112a23)) (.fork (leaf 0x1762744d81b) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xd9dac248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15623c45883) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xc0d7a2f2)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16e2a453827) (leaf 0x148860))) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0xf05d93b0)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 1 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(prev h 18 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1a224447889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d239c648a9)) (.fork (leaf 0x11a22442805) (leaf 0x133836))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xb355f2bc)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x400708de1b836068060)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622b45288d) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23dc5b877)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xd65a5348)) (leaf 0x1822fc58841)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x110189) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xbdd742e6)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0xed5d3254)) (leaf 0x1aa34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 66 [68, 70, 2] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1021f43a86d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x15e23c1780f)) (.fork (leaf 0x1d62b45582b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1f23d45a875)) (.fork (leaf 0x13e2644b817) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xd1d9c244)) (leaf 0x1fe3045f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13222443885) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb85692d0)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xe6dc6250)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021fc3e841) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1de2c45788f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xdc5b124a)) (leaf 0x1aa31442845)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15a24446885) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xc3d8023c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x5d03a)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x14a864))) (.fork (.fork (leaf 0x1f22043c859) (leaf 0xf25dd3b8)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 2 3 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 5 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(prev h 18 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd245d24015802a0e2e1c1838b804a0e2e5cf838b97420e2e5c4838b97160e2e59b838b967e0e2e5ad838b870e0e2e5c1838996e20e265228b72870f2d845b64025870600960128b4487070e0c1c3c381165d0e0e1c1838786fa2c7a1c1c37f07070e0c587401586f600521bfc37b06ff0dfc57e437b86f60e1e1c28ae886f70dec1c3c367070f0d941c3cad3070f2b541c3cac9070f2b2c1c3cabb070f2a9c1c3caa1070f28ac5514015802a0e1e1bf838787060e1e012838787020e1e1be8387970e0e1e5b0838796da0e1e57e8387961e0e1e58f8387965e0e1e5a2838796b60e1e59b8b3e804b00941c3c38116610096012838786fa2c82012c383004b0094588438386fe0e0e1c18b0086ff0dfc1c3c38515d50dfe1bd837f86fe2b621bdc36706f70dec55e4367956a0d9e1a18ab6802b00541b3cb6116dd005600a836787060d9e012836787020d9e1be8367870a0d9e5ae836796be0d9e5a6836786ce0e1e575838796020e1e588838796420e1e5988387966e2d0a1b3c37f06cf0dec1b3cad706cf2b641b3cacb06cf2af41b3c16d156d00561b38015870200561be8015804a00561c18015870a00561bf801586f600561b28015968e00565a48015966a0056598801596420056588801595fe0056580801595e60056575801595ae005656c80159592005655f8015802a0e1e5508aa687070e141c1c38315d90e165708385868a2b8a1b3c38106cf0d9c5994381964a0e060018b2686cf0df41b3c36716450df658a837d868e2c5a1b3c02506cf0d9c5894025870e00961c1802596060096582802595e60096576802595c200960128ae286cf0d9c1bec387160d0d9e1be836786ce2bc21bec38106fb0df456f4381870a0e061c08ac6870b0e241c2c38515650e2674183899d022a7a1c3c367070f0e0c577436786fa0d9e1b38adc86fb0e041bec37d15890e061c2838187022ac21c2ce81070b39fc54e438386ce0e0e1bf8ada86cf0df41b3c36715850df61c0837d86fa2aba1c0ce7f070339f454d437f86ce0dfe1bd8ac086cf0df41b3c36715590df673e837d9cf62a621bdc36706f70d9455543679cf60d9e73c8a9686cb39e41b2ce7715290d861b08e3a86c738e41b0ca0d1c6d002e0058d2086bf002c68f435d801634721adc00b1a350d660058d1886af345c005ca031a290026004800b94ce002a1a9c00906a7299400540078012001e531800a800b0014003ca61000d0d46002835194be001a1a7c005069f2974003434d80120d36523800a80070014001ca43000d000600080039482000a1a5c001069728fc001434980020d2651e8002868f00041a3ca3b00050d160008345946e000a1a1c001068728cc0014341941e0d065028a20867f283419fca03143d0cf6502833d941e287219dca030677283450d4339919a002a19bc8c900150cbe462800a864f230c0054321911e002a18ec88900150c6e442800a8633220c005431790fa002a18ac87b00150c4e43b800a862321d4005430f90e2002a186c86f00150c2e005830b90da0022184c00b061321ac00442ff80160bfe434800885fb002c17ec86700110bee00582fb90ca002217cc00b05f3218c00442f7900a001a17ac803000d0bce400800685e31ffc00342ef8ffa001a175c7fb000d0ba63fc800685cf1fdc00342e58fe6001a171c7eb000d0b863f4800685bf1f9c00342dd800e0b763f2800485b7001c16dc7e300090b6600382d98fc2001216bc00705af1f7c00242d5800e0b563ee800485a7001c169c7db00090b3e3dc8002859b1ed400142bf8f66000a15dc7b100050ace345800285631a1400142ab8d06000a153c68100050a562db800a851b16d400542818b66002a13cc5b1001508d62d7800a846316b4005422f8b52002a110c5a7001508562d2800a84231684001420d8b3e000a105c59d000508162cd800283ff165c00141ef8a5e001a0f0c52d000d073e2958006839b14a400341998a4a001a0cbc51f0005065628c8002832313c4001418f89de000a0c4c4eb0005061627480028307139c00141818976000a0bfc4b9000505f625b800282f712cc001416d8962000a0b5c391001105a61c7800882cf0e340044159871600220a4c3890011051e1c28008827f0e0c004413d8702002209bc37f001104d61b3800882630d94004412f86c60022095c361001104461af8008821f0d64004410d86ae002207bc351001103b61a7800881d70024075c349001503a600480e9868e002a073c00901cf0d0c00540e58012039619f800a81c70c6c00240e1862e001206fc30d0009037617f800481b30bf400240d185f60012067c2f90009033617a800481970bcc00240c985e20012063c2ef000902ae175800481530ba400240a585ca0012051c2e300090256002809585c2001a049c00501270b7c003408b800a022e16e800680db0014036c2db000d01ae002806b85b2001a034c00500d30b5c0034067859a0002032c1850001018e076800880c303ac004405f81d2002202ec0e70011016e072800880b3038c004405581c20022025c0df0011012606e8008808f032c000404581920002021c06d000901060358004807f01a4002403b80ce0012018c065000900be0318004805b0184002402b80be0012014c05d0009009e0238000804b01040004023807e0002009c02b0001) (ReplayFast.packedGroup 6 0x1cdc091c9fd02470464091c1ab03f1008e50480238582008e01182ca823f047c091c123142d1896397876487970f2c312c96713f918864fc862180a202f20fbc9fd03ef06bc0fb461f9416187e2db861f924e187e44b861d91aa0d0230dc7c70c371f4c30cc2c1141118464fa8611803a1846152861180ba184609a833e8c172a2449345938b2627e22cec3a90b3b09ac28f44218b3a27f220dc41b0843108450a441b933a106e509841b883627fa161c2c31411180e301860b94520082030c9f500c30164030c0610c1707e4305c02900310f2e1e983cb87962842301c9f50c0700ac301c03f0031030e06189f88abf157c4fb460184c6281a2ffc9fd0bff07d42ffc6b50bff06bc4ff45f5916217d645685f5940e17ce1808a108be316dc2f8c5a108ed07d60fa89fc8807100c50845ed93fa17b601685ed805207d22f5c5c70cdd17a610b89fe8a1f143c50945e78662179e19585e790aa17963e38a088bc71a6c3b445e184c60b022efca111155177605d89f88ba317142e8c6b10da5173e4fe85cf8d52173e3a386fa8b97120c509429f853e281a2dec9f90b7b16442deca790b2516e624182548b6f23e42dbc8f1068116d642a85b590ae16d640a85b590720cf20f9c1f313f916ce2b285b38ad628622d8c4f90b63140450c444f9426113e1d6844e8b5f28042d6c69b0ec116ae34c8a0a8b53284c2d4c47f0b5310442d3c4510b4f296c22745a588fe168e11182568b4323fc2d0c8f70681167e456859f915e053a2cec6a913fd053e0a789fa8b3723a42cdc69b0cdd13b64fe84ed89da1bea2a9ca130aa70c7c2a941f183e227f2295c8ad0a5714ac4fd459993ea16665178599803627d213aca0904eb281c13ac76d04e916162c28dbe8b03160470545978b0a37022cac5851b85163e2c08e0c8b1b27e42c6c80b0b1b15b42c745859b7616161a88dbc8b03381c2c0c3531c1115fe4fe857f845607c22bcca130af3106422745118c6e14422bac22b0aeb27f42bac22b0aeb088c2bac2330aeb27fc2bac6a90df114862908dd08ae314846e945638a4237522a9c40f08990d5600383548aa31c844ff41f983f227f2196c827065b284c196c32d1411153e1a7854f87560bb2193c66f064f19e4193c3270a2115361d681ca82a305444fd409f8ade027e04f89fe8a7b1d845004533927e14be2248a12854b0a9450342a38546281a296c7290ecd14ae456852b915e0542294c48f0a530c6c294c8a1068111d650a8475818e11d606584748a4f113c5094525927e112e2258a12836327fc0d8c9fd03631af40d845219b9a14860028dce8a3f0dc41aa437986f2147e45a89fa8a3b260c508451b907a0cf228cc80d0a33208419e451793f6145e07a851782320552158ca15056327bc158c9ed05630ac428bc2cf1431145617385158a8e1456172851593fa1456115851393da2852288c62f0681143e1d5844885e72854179c9e905e70bcc4f7450d82560cfa284c8a1141513f647c8a0a89eb0b9419e44f390620cf2278c9fd09e31aac278c5f70df513be19e84ef8d5a13be29b86f889db12bc276c5ed068113ae10f84eb846e0fba274c63109d318ec1a044e79062139e405885a87a7257c1e9c95707a727f41e9c3d314291396208844e89c3282c45944c9865a1122260c50b141112f62ea84bd8b7e0d02209c413097b267450a44bb93ee12ee29b855a88ef11dc50a44b986a60cfa25bca0b112d12d631984b58b7e19da01ec9f7007b00f42aa44b393ee12ce4ab84b392aa12ce4fe84b383ea12ce043855a896311d450a44af93fa12be2ef84af8d561bea252c379080512763e5849d872212761808a06893727f424dc12503ed12563b08a00891f260c50842a98552281a242ce751d0900060008d9a88f700046cc44798002365a237c0011b290e1e1c38c5a88d70e1c62c445d870e315a22dc38718a911661c38c5288af0e1c6284015802a2f921c5c38b17a1114e1c58bce888f0e2c5e6444587162f2a221c38b17910d261a48bae887b0d245d6443b86922eaa21bc349175110c61a48ba6804b00945ce442f804a2e6a1c1c383170110b61c18b7e86ff0dfc5ab442986fe2d52213cb371675109659b8b3887030e04595442387022ca21bec37d1635107e1be8b1886f70dec585438d871a2be220ec38d15ed0e161c28ae6880b0e14572436786ce2aea1ffc36715710d961b28aa887fb0d9455343fb9cee2a4a1fcca0f12d50fde507894887eb28143c243f3940a1e021ebca0d07ad09d65018274836328340d843ef8ece2802010c02113e90fae1e089fc87d31aa41f4c6b507cf07dc4fe43e5843e07da0aac15513f50f8603b83e18aaa0f8626689f487bf095c50043b38bc60ece2f983408723281c1c8c7c707231f4c1c8ca090723098c14f438f800e0e3e1cc838f876e0d52000cd91000300046c94387989a0e1e1a58c4e804b0e0c012cb85004b00941c3438386fe0e0e1c1838e804b0e0c012c02516b50dfe59b837f86fe2cf21c1c37f07070e0c5a0438f96b20e3e5b08b6a86ff0dfc1c7c38116590dfe1bf838f86fa2c721bfc37b06ff0dfc586437b871a0dee1bd8afa871b2bcc1c6caf500a7014c1c6c50d13f1014e029838d8a1227d200ac38b002b00545e9438b978a0e2e1a68bc6802b00541c5cbb5178500561a48015802a2ec21a4cba30693)) (q (ReplayFast.packedGroup 6 0x282205ec0bd13f1148e2ad89f6803f007c4fa4017802e27d21a3c3470a450c8619b83208d7b068435ec6bd13f9200e4ff88038462200e11a87229003133c4fb47a79422228220dc7a71411104e20d8413882627fa3c1ca0b0f071e0c49347ed869e1fb23c4c9010f13240c50c46e9941622c2190c3210f110f0e1e186e886d30d4c1b441878696061a3ffc6370fff236c33d45ff8d5217fa00ac01517f90d261a48ace8e8f1d1c63047fd8e8e318a3fdc74718c91fe665c8cbc8fef32e465f47f5997232ea3f9cce119c91fc66708ce68fdf3384671473f8e7e33d23f5c73f19ed1fa639f8cf28e731ce46da47318e62376a390c7211c051c463888e128e1f1c3c70d46498c92390236cc6d91c911f9e3a38c668fcb1d1c63447e3997233023f0ccb919851f7e65c8cc48fbb338467447db99c233aa3eccce119d91f5e39f8cf88fab1cfc67d47cf8e7236da3e2c7391b711efe3988ddc8f7b1cc46ef47b98e4238123dbc7111c291ed63878e1c8f671d1c63547b18e7e33f2386c70d1cb900960128be28f5f192472147ad8db2392a31fc01517fd18ce31f86338c660d021e9c0f307a7040c19f43c387860f4e1e98a108f57260c50843a387461eae1d2833e8f53122c3d4c4871431085e32882168f4327e43d0c3230f43025c06045db80f60742203c407142117162ed85c58b8a0d021bcc37914151e1633787858ce61e1611087848ccb27e4332c0530ccb141c332479f820227d23cec4cb13e91e6e268879b898628623ccc95514291e5e029879780ae162a3cac0530f2b14143c9c76f13e90f961f289fc8f230f14205478d843e0962112c21f044b08943c6ca150f1b27f43c6c95513d91e2611883408f0b0cdc1a04783914a16da3c0ca150f0310444ff477f88be1dfe50a877f845a1a923bdc1990ef707342a846f993fa1be635d86f98a6e1be23bcc5c90ef3141433747778a9a1dde02a81d08ee71f1c3b9ca090ee701443b7477180e60cea1e5c45f079728541e5c3cb0ee308b44f6476f8f8e1dbe30d876d84c628223b5c5670ed715b419e44ab895627d2116c22d0ed71d4c4fe476794221d9e1bb84008d3f1a7c50547618b9a1d862e381ca8eb713dc3adc6730eb719bc3adc5d709d11d664fa8759802e1d66511801c8717132c1c5c4cf071727ec1c5c0fb07151d5e2708a068eab18bc33b474d8aaa27da217c7c714150ff645683fd86f20ff64fd838b831a05321b3c09b06750d965b08b68802b0054012c38b004b00941b2cbb517810d261b3834986ca0d261fd834995220d26547834987fa0d265508349944a2a8a012c349004b0094217c42d085f2dcc217cb71085f10bc3a6cb890e9b29145c5474794161d1e62f87478d3e317239fc73f0e8f27fc3a3c7470e9b28043a6ccf10e9b0894677473f8e7e1d3650a874d99e21d363a68cee8e8f33c43a3c0bb19dd1cfe678873f846633ba39ccdb10e730d3c6d9473194261cc6398873993f21ce66eb873986623762398cdd90e630cb46eb47219bfe1c860038e008e23282c388c3791c1d1c3e70b870f80123862386c70d0e1f27fc387ca130e1f3964387c4131cad1c3672c870d8836395a324c64914251b6672286d99c8e1b6636c86e98796285236cc6d90dd31ba4508470983360742383ca150e0f1a54383c65903a105fe0c7817f82fe2862224c3bb08911c1650588aa8037007400dca2d003504a61e9812992aa12c2090c1290243048450b47039a461c0e3b68d248dff34d437fcd370dff1e4c37fc79114311a2e4aa851c812b0254345c0930d1701b434546f38c8e053a377c6f913f91bb6002833c8d5f1024357c3c10d4906be35781af835e27f2374ce450dd30f0c72346e39cd639b236dc3c108111b6672286d987a6391a324ce3d0c930eec71f45598d52192210cc21913fd046e2ac89f6822f046c08bc117142d0a161428a168daf27ec36bc0fb0daf0edc36bc64702a5047608e86d7825a0cfa1cdc39b067d1b260e586c983aa1b261dc86c9833e0cea363ca0b11591a9e3538a148d8b2d2c362c54916991b0e5f386c38bde2fa235fca0b06f1129e25389f48d6f01dc35bc9f70d6f27d435bc5410d6f12fc2ac46ad84461ab610f86ad844a1ab650a86ad93fa1a9e4aa86948d4b2854352c3cb0d291a8e45689fa871b25d434a42a985420aa651482a886f322bc1bcc37914210e161c2838c8d2b27bc50a469381f6074a144cd2305131dec692427d9a6a09f669b827d84fa0a261448a168c17182c505468f83360752345c9f90d171944345c33b0d1701cc060468993fe1a260d28689811a086a343c5370d0f151c19e468593e22852341ca150d0727ac341ca8513e11a064938a0a8cff1ea4504467d844619f6112866d93d62852332c5dd0aaf01dc4fa42c18aae27da05dc2c10175197e3e588548cb7282432dc2c50cb728bc16546598e5e196639b865993fe19660cd89fc8caf1a7c32bc69b04b1194e37d89fc8ca30234328c09706751936508864d87a6260a325c8e90c971f1c493464993fa192639486fa8c8f0494323c119067d190633986418cde190619b84bc8c7723ac226c44d142518c60cd81d28c5b1e7c316c7a114310b0611b82c18e6227fa11cc555047300f411cc4d9140d08ce119823984720b0650080bb8e7227f204fc0570175027604e809f813e0cea091c73f0247) (q (ReplayFast.packedGroup 6 0x1ed2388cc8b0f69109e6458426883b10746394405880a31ca222c44518411c3e6038c208887301c613443797b62fb21ffcbdb17e50e0621b83fe86b30e041ff43578f5e0d5e1ab835986b2110e221870f8f5a1b663c786d98f16107620e86d98e4211163888445888a1c3a030c05f00c1111636c8445888a10de1bf843686f71e34500434986920dea214c34908510d961a483648c930d2432447b1869220a23d7c3490fc50d5e1a4835686b30d241ac44438692110a3d6c3490f611e3e1a487ae8f170d243d6441d86921072390c3490e411c461a487108e1f0d2438746d986921b62222c349088910de1a48436870b0d241c24595869216521bfc34906fd1e1e1a488268ebb1d743c743dd909e20b21edc90d0f150e9e4d28786847f08fc1ee4277874e09da1ecc3db07b10c1e1ed8306870726844b6436586ca0e0a324c3650c9120a61b28b7a904f0d9441444298852209a1c2c38516ed16562ca8b7686f70dec5bb4829870a2df2413c37b16f90dfe1bd837e8e1b1c3473247f38fe639921b0ce2f06c11fe671683608b03160471247f18fe238922b1c5630ff11fbe3f787f8904b158c6f540019af600023f5cd7b0fd5208e6bc87ea904335346b1481f9a96358a3f0cd4d1ac9002e0058d328f9f1f84699445d8f9e11723edc7cf0fb51f163e287da903b320c64d481b990632721c3cc31070d205e61983868e8f30cc3a3463f8c7e306200ac015182d10f631f8c1687070e0c21e442d885a10f2324c3830c910e161c28b6486f70dec5b2459586f616523fece691cd90fee55083fa8ff72a8c1fd4585954216123facaa30b0915c62b88e228a4314843fa47f98a4237b23fbc5211bcd11ae2358de48feb11ac6f4437b86f62d421b2c37b06c90e161bd83848e1b395438647f39ca61c321b0ce3506c10d8e71983628b0337e42c047f19bee16022b1cda90ac51fbe6d385628003363c00047eb9b1a000223dcd8b08f51fa66c4847a88f3361c23c47e79b0a11e2237cd8308dd1f966c0846e8fc71f8c69e435786ae34aa3f1c3571a4d002e689800a8fc33444005435f9a1e0d7a3efcd0d06bd0d76685835c8fbb34241ae435b9a0e0d6a1acc7dd06b10df6681835886af0df41ab47dd86fa341222eccdf08b91f6e66e845c88b7336c22d47d999b2116a22cccd708b11f5e66a845888af334c22b47d599a2115a221c7d5088510c6666844286fb0df421847d586fa333a3e7ccb70fbd1f1665a87de8f7f32cc3f047bd99621f823dcccaf0fc51ede65687e28f6b32ac3fb47b399521fda3d8c7b10ff1109e65287f886fb0df421347b1994e0df61be8c888f5f32341bec37d18e11eb61be8c74870f31241c3474798960e1a212cc4708491cfe62284248847310c21147399882108a20fcc3f083d1cc661e841e883b1cc420e4405987210721bec37d08091cc661d837d86fa307a390cc2306fb0df4602471198120df61be8bea8e1f2fbc1bec37d17b11b661be8bdc88a72efc2294447977a111a222c6d908890ffe5dc844486fb0df41ff46d986fa2eea21ecb99087919265cb843c88772e5421d4597972610ea21bc597086d0e065c7843686fb0df41c0459797220df61be8b7486ff0df45bc436586fe0d92214c42906c90df61be8b628b2b2d9c1bec37d169d0e161be8b5286930d241c244859ce212122c7ce7309090fee54783fa8b0b2a441fd436186c21eb21b1c3630db10d861b087ae86c70d8c32445818b021ed22b8c5710e1d16062c087b68ae315c438845818b0a163a2b8c5710b0116166fe87b88ae337ec39045638ac61ef2290c5210f7d11ae23587308ac716542b145218b0a15c2235c46b0a4116562ca8dca8b0b16146e4446b88d6371a2cac73f0b29161639c859688d711ac2c2473f9b5e1f1239ccdad0f9d11ae6d5873886af34041ab445d8fb21ec222dc7db0fa911663ee87d688af1fc43f544438fe61cfa218c7e90863332c3f7442799461fd21c3c3870f65109623587e4884711743f3441f88b61fea20ec4590ff910163a38405986e115a1ffcbb708850e065c6843086f70dec213437d86fa10921bdc37b07010df61ff842286f70dec1be43ff883e0ffe58483ff883a0ffe566840487f70ffc1fdc3fb1549204e1dd8a128d5f1abc50840618096018211cc23913ed16d627385b48a5314a450846658a161992112c22304491d964568a0a8b3b001c2ce46258c4a2802325c64b141516e62dc8a008a3f001c28f44a5894a28421c8c98314210a9e3e583908037006c4fa417f854e05fa200c401142116962d28a008b331664010406f800601ba10dc21b13fd03be1a680ee88e311c450a47258e4a27fa346c76514010d2e1a5868c8ec71d8c500471b8e3627fa38ec71d13fd1c7e38f89fe858f0b1c50442a18542281a407c401142120364f48a148b2316444fc401d803a27d200cc01913e9054e0a989fa829b05344fd46f58dea27f2391c72313fd1bf637e89fc8df71bec4fe46f78dee27f21ebc3c307ad202600488ce8a63000c298447388e62852109c21313fd12a625489f487f30f0c1fc425b84b6280212cc259140110262048a1084ab0954500425784ae2802228c4511425188e31189fa900b162c4fc44ad895a27d205fc0bf13f115762aa89f68ab715744fb40c1818227e2162c2c514110bb61a782ec85970b2c50442c98592) (ReplayFast.packedGroup 6 0x21f4193498984ca281a4c3ca13130f23ac4c3ca11130f28544c3c955130f123c4c3c911130f0eec4c3c6a7130b104c225409f8656027a4c1c83f143126064ea885e92ff0f1c1f3497d8a0a25f62e9866e92e704c41e9493586e624d24b8c7890d2925be07c81d492db27e44b6c5051009252e4fc894b8a0a20121f4c3a308ed0ade6a482b79abe0ade3f582b7908a0ade6f782b79a8a0ade4a582b79ab60ade6b482b79ace0ade6bb82b7856e0fa63f483e9867e0fa66d283e9850e0fa24b5c9770df5252e6f7894a82b7056c10c48bd8b9e22f24b4cd3712d3295469a49679a46259e1398d2492c708ac12b4961843e095a412cc6d104b1af463743e99a7e0fa641283e99aae0fa63f883e99ae60fa22b7cb730adf15bc5b848b98faa22e661288b991721eca4afcc6d12bf068463748b99172323a4acc3bf0675255e6f089579bc6252619a894986660cea498c845126324c44a4cdef129335244a4cd5f12931fac4a4c95712930a2c4a4cd69129325246b349579bde255e498894b908a20a24a4c2b7067d25163878945870a25161ac8436928735a44a1ca591acd12462c2849189220fea4a0c101039524fe691893f8eea3492151ca0b05470d0444c42a185420a8e52882a2926f35a449bcd67126f0ae449bc2af142d24d61b6833e926703ec0e549319b3e24c63e98d9c90d321a44ff492f913624be452834087672fa41d9c3b317cd24b648f8550850734dc141c2831a6924ae3e3841a92530ec417644938b0a124e24983fa924f05c4493c66f124b16242ee4923897218ca48fc5dd123f2914062491d86d60cfa47fcc8f11fd243e0d281d0921b35a4486c2b71acd242e3a2890992aa1bea47fc7b30fa923f61a683a291f731ec64948ef82e223be02888ef8ba627d2470c351067922ee28888ba820b0414470c10111c3238433748ed8e2619c2422cde1108b21146f148e78c66239e4ff88e58336086209fc13f059105c6029817182e219ba470c50513e9237e28888df919a0d0246cc51111b31ae439148d789e6144a468c6330cf1233e04e85e88bfb144438f422d845a28522fbc5fd0bed0ad66b482b5856a359a466c9ff119b1dac466c33d119b1b0439248cb942a232e2a888cb8e3e232e140886691932854464c567119323243b544f597d213d608e8be685173514145cd5b051735dc145c7e905173694145c82505171fc4145cdf305171fdc145cda305171f9c145cd71051735cc145cd690517359c145cd5705170ad4145cd3f05170cec145cd3705170a2c69a42f585ea13d22fbc5f70681232627988c992a6144a463c1a1118f066c38e48c5834223160cd8550918738a4461c3a31c4d230650a88c1942223064a9851c917f27e445fc76b0b2522f611189fe9177087c4ff45698ed615a64ff8569867a15a60cd85698ad217a245cc73118ed1bd637a88b9839a1bea45bc7f90fe522ce50488b39afe22ce45988b59a4622d61328d2482bb30740aec15d183522ce69688b38fd222ce6a288b39b4a22ce6ad88b3904a22ce6b888b38fe20fa63f383e99be60fa66d187f683ef0fa40fbc1f713fd22be07f88af81e222a632388a98916053a322c26106a9190e32286438c860d02176c25f05d90aa61548a06914f13cc43f489f93f2227e2828804913b1f0442a489589e6216a449c4d70ab92246152889181920a7a396c8ad0e59223e50a888f846611c2446c2331429222e60e888b8c66306a379ca270de7041c37940dd93fa037620c80dd8336037631880dd83aa03761db80dd87720376323802983f200a61f380298052037606e833a911300dc444c4cb029d221e1278494910b2b24442c03715951cf6714873d8b42389a396c3790e5b22ac396c14d0e5b00f450343b58e5a0ed639e8780850b2fa4142c12717cd099e1da826784ce0d5213dc27b0509220e266855c89e720e427940878a46020e043808381060cea41dc67710771d5441d488189f6220627486748f3b01dc3cec79d0ab902665b9809981322dc2143cd37050f0a1c69a487f90b621fe54588568bc31784504422f845e21fe110872290fb170443ec5d70b6d21ee117887b842a1bea27ac19909e90e861d0852e90f304941e94235846a1bd243bc64703e121d64aa86ee90e727fc439c6bd0e4521c646d88718c6e19ca437c19d03a903064fc80c180e60306060886f80820742436c19d03a521ae19389fe871b245c1c640ef81ea03ba434c34110d31ac4434c62f0e450c6e18d851c90cf0d04433c5b710cf254434a4865850219da431c26509512186283859a90b303740fc485181f6075a245c37509170dbc19f44879c52121e4828e2684f309e4243c48b090f0a34243c48710a31ea4428c7890695213e1cc884d84e20d52425c5b70d0121262db866c8243281c4554117822e0486090833e907718dc1a0483781520cea419c535067920a66a488299a8a20a64118828905b151450c48299abe20a66ad88299aea20a66b888298fd220a63f388299b4a20a66d18829904a20a63fb88299be61fc2413c729104f1cdc3c048019416225a3f1c40d0fc7105c3daca150f6b1cbc4ff47af8e761ebe39587808f5b10443d6ca150f5b16dc34a478f806a27d201bc0370f1f20044fa407180e21e3e03c833a8f1b354c6b7478b9aa635aa390cd291a7510c66948d4086fb10c41be46d98db2)))) (q (q (ReplayFast.packedGroup 6 0x170e2e685c39b8a20a2290c5cd0a433714459428b9b8a0a2e2e6828a89af371429043578b860d5e26b8356885b10b440b4747885a1d1a1a4c4d7069110a626b8428870b135c1c2459589ae16521bfc4d706fd114e26b878687ff170c1ff438189ae0e021c4c38908a51ec626b87b08fdf37143f746d98b861b6626b86d88ac737142b145818b9a160221bc5c3086d1fc62e687f08ae317342b847f79b8a1fda235cdc508d5111626b84458b86111220ec4d7083b170c20e49e58b862f7a4ecc5c317c100960128bfa93a306644e8c2ef067904262ec8109821227d2275c23309d72854275c73709d71cbc275c9fd09d713ac4ff49b5834e26d61008994931f23ac4c7c39f130f1a7c33b4985877626162098526930713cc4c1c33d1307266c289495f93f2257e3b5859092871f0c42e493f942224fe4ae848e9197274450948c18f8e282a45ac635116b18a450c488580a2221619585dc90e7014c439c50710e7263c2ee450d878614364aa847682b30564286482f875a074a401c9f71007132c2ae45758d0e15d619e857592ba15d233fc40d067d0bc642e82f18cfe0bc617282f185e20cf23c5c2e50f1708343c5c33d0f1720bc50c455593ee155626585548d7b280435ec2590d7b075435ec22d10e503c607886bd81fe0cfa35cc63f0f151926025833e8b0f28442c3c7670b0f0c0c4da443d85ea216a0d3c1a7087b1af44ff442d804a10b621e842d980610b6600842d8b0e10b65f3842d94922fa21c4c4d7071319241c4cb8b07132e241c4c389085918fe6be863f928635fa2e6ce210b9b23ac70f4025804a170e2e685c393ea170e2e1863f93f618fe5eb863f82122f522e6cbd70b9b17645ea45c397aa170e2e68bd689af27dc26bcacb09af2b2426bc88509af135c4fd458797f218fa216c7b1085908be45a822f927e281a04fc5c3013f16fc0ea401594220056505801591d20056504801591d60056471801591aa00561168015802a027e4e0809f813e08be4fe822f922208be44b822f8d5a08be1a0822f93fe08be288822f8d721c8a04fc9f7013f282c04fca13013f23a404fca09013f23ac04fc015013f253404fc331013f270404fc449013f08b404fca11013f238c04fc8d5013f2a0404fc22b013f087c04fca15013f219c04fc9ff013f08bc04fc309013f144404fc911013f19b404fc8c1013f0ba404fc723013f232c04fc803013f078404fc295013f161c04fc205013f0d2c04fc33d013f027c4afc2df12bf01dc4afc4ab12bf27d44afc4a912bf131c4afc4bf12bf13dc4c140159c62005611680159c9a00565088015929a005650580159426005619880159cc20056471801591aa005654080158b1e005623f80158496005650a80158ffa005667f8015890e00563f980158ff200564ec80158682005648d801593ee00564c3801593fa00566508015843e00564ff80158a22005600a895f8b6a257e16d88cc802b23ac00aca13002b23a400aca09002b22b400ac9fb002b22ac00aca07002b278c00ac9ff002b0a1400ac95f002b371400ac8b5002b221400acd51002b300c00ac8e3002b235400ac341002b0d3400ac88b002b0cc400acd7f002b387c00aca81002b2ecc00acb8b002b027c00ac07b002b01dc00ac073002b2d8400ac9f5002b170400ac493002b2f5c00ac9e5002b30d400ac015130b321c4c2c1c9130b261443449e593ea27961bc89e58716157204fc331013f249404fc09f13cb17744f2c32713cb01444f2c5c113e9278e1db8644919b202c466c8151199276650a89d98612276647c89d992a2276630f89d990a6203246fc8df13fd2496029892493a713542ae49d1875a14ba4e7c955091d27360a989cd946a05524e4c72f0ed127164aa87aa9387295c20449c19426270620989c1865611324dfcb4b137f020c5a649bd942626f6209845091b7236c4ddc9ab141126b64d68a08937303e40eb49b7822616724dac301067526ce2e489b38aae1d824d8cd23136309b469249af84d626be0898354842f085c4ff48e781060b02042c327010b239c33c408181020216042833a935b01442f049ab942626ae195852e935305844ff49a78e521da24a6ca0b129b246c42a49458e9e28621edc3db128b25341fb4645820619161ba864492631c3c202438781c2267a1b2c07703950056012801597f200566098015985a005639f801598fe005664b8015802a0d961c38365903a0d963de836588ba0d963e783658f0e0d961b2893188a624c65f0893197ea24c66078931985224c639c893198f624c664989318f6e24c622d89318fbe24c66988931904224c62cb8931888e24c65ef893197e224c66058931984a24c6398893198ee24c664789318f6624c622c89318fba24c6697893192622516696894586b625163ea894588ae25166638945884e251604c8945928a10124d2cb8b134b1414193478796c21e1a4d1c4d71347132c4d0c9f51343098c00b499f8586267e52882c491af284c46bc5e70a5d219e4338a148aef2dcc2bbc57716e1078638f81e183c21c8a0f7c1cf03df07bc2a846f5942a1bd637a88d6933b282c4cec483133b284444b4995932a27fa4cbc05702f126562888722932717dc37d48eb91d6282a437c0f310dd2646209877e834306844c8c6cf03a1263e1958a08845b08cc116498d908628624c5c8f91317) (q (ReplayFast.packedGroup 6 0x22364fe888d911a2a6e3b48a9b8fc62a6e5518a9b941622b2446c69b141518962758625910e1896312888d8856223650a888d882222364ff888d911a2a6e4138a9b945a2a6e3b48a9b8cae282a443c69f110d22364fe888d881a22361d6888d942222360e3888d876e2236551888d941622b2312ca9b0c4b189444644eb89d6282a551c9fb1547191c4e644eb954613ae34d84eb89d61da2351ca110d4700f43514aab807a0532551c3ad154710ac551caa915471f8c551c827154727f4551c1c115470edc551c3bb15472a8c555c9fb1557191c555c64d07cd2a8e1d68aa295531da4554c68d15531a7c12e4aa78a3a1d4e1e18aa4846f284411bc9550a3908ce11b823384661d4e4fe87538ea62852552c9fd154b021c0fa4aa394222a8e4568a0a94ff29fc2934aa193f62a8601a8a50953f14443394a9d822a2a762e381d48c4b0924312c625153b2a6c54ec9ff153b1d4c54ec23713f92a0e541811c87df09141f7c69f07df13ac1f74a9b84921a3226cc05309b3015c40244cf899e136626c8a9b93ea2a6601a8a06932707944c94a978a16201254aca0b152b16dc45048b7942a22de3fe88b7890e22da549c19b15271c241ecc5db0ee105ae504816b828e05ae0b5899e847b0f6411e4a0d941a2802198c40f14290cb61968331866227e2548ca0b15230634548c83b11312a3e0988150951b068c0eb4a8b8ef60cf2544c9f715131a1c2914a858a822a1629d85b0950700242fb4a7f88be102253ec9fb14fb053c53ec15514f303cc49a4a778c8e29de08e86fa94eb120c53ac5af1415146628c88048173014c05c459b8a16166a538ca1b141106460c8859294df0acc50c4993932627f2534c69f14d3063424a40b9865a02e605c880494cf086c533c1690bd1299610c8a6581c6086a531cd5114c725a46a74a6186321a0252fc68714bf27f452fc6ed14bf191c0fc4a5d91d626aa52cca1314b3261452cca5b1379295e116825694ab285452ac9fd14ab1bbc52ac4f114ab1a1c52ac5b705e5294e4fd8a53899a294e2678a53940e29461bb814c949b075c502c07d1409292e1918526949310443534909942a24264fe890990ea24264aa890985ea144a3dac40f0f6b10643da412d825a24260928908948f03841624a4593fe29162888a458ed629163928a45950e1c72439c50510e5290e288867094832854520c78914832864520c83f1019258e23f8962947f18cc51a4a3d882226524d1c9a3140d27661cf8a0893070cc44a6488391d2282a33fc9f70cff151c291447388e211ce239867f879e19fa3afc75f11051b0617e86c0924f0cc44934025804a30522ecc02518250e261c489d8822b176408ac11513e90cc61988a1291df260c50a40dd882e0372457c8af13f5234e4698a0a90e721cc4fc410581f6041246ec69f11dd1bce37989fa90032004508484b9096282a2d1c5a3140116b62d68a008343204c0d04885910a27e246dc8dd11b524a618189289217242c4fe4515845a14524f1c39913c527364e689fa82e31a7c0b84493892627d251dc41508a928e60d78218946f0f2419d4a3593fe28d61118a3588220862519c3c7067d234e3e388d38f06234e469892e8e43355c390cd590e431c846a848359466280228dc8350a3528ce35084948e0708bc381c703141128be40c885486df04941b7c36f02a128b65008a2d8e521a3247ec9f711fb13542ae45a191fa16823a6c4d50e9927164e28a10945731b4515c1a718dd21de43b89fc94530f0c514c3f10a39289e2668a2789b21662390cd4f0e4325a43904a2593fa289634386f6821304240e94a239b46236211ac9fd046b255411ac23510e9242648489fc811f023c1b34a2188f6288646c8a219b4628863f38a2188f2288631f8d6c842b0854510c2310ced287e0b084b890eb21d44fe4a1d80060cea50dc9f51437040450dc051143700d450dc263143701dc00b4a0f8a46283e0b6855c941b063412a49e58262279609584769263284c498c3230af1158e40785638196102226bc82309af35d426bc7e909af369426bcd7109af1f9c26bcda309af158c26bcd6d09af1f9426bcda109af135c498c581126337bc6f9409d96e602765b8809d8ade027604e89fe8973222c25cc9f10971115e3ea845788ae24c66648931884e24c647d89308ae315c4715400f93ea003e3fd800f801e1fd2223c44713c90fd61fa89fe80df00340374a0384e627d247dcc1d11f718e460d48258fb2209622d8825999220963db8825904a23ea46ccda511b3158c46cc7f714050fd646c834084cb281c132ca0904cb09941fa436582020d924b3c64712cf06741f3422f92ce08be11789f4940b01d419d4a039be61fc24f9cbe913e717dc5f343078656115206dc30701b51b064ff86c18a221b064ff86c18d8227ce38e89f38332148a4f8cc1d13e3306c4f7c63913df05944ff49ed8332156a4f5c3c7081127a63e58a0a93cf0e7c29743619be60d861b089e79be215c24e8c4fb14311bb629c86ed8a961bb637680828fa71f4c50548bf8e5222fe39788bf93fa22fe1e08a1487370e541cd48b3900a22ce4e885929107082c441c66f110719dc441c1851431056602c8158905327e4414c8bf105320544024817942a205e5098817881a205e23b8817826e11423c3c88313ed17360858364856f371415bc5cd056d) (ReplayFast.packedGroup 6 0xeb4197c32f084327ec210ca0b08432844456432f8c4a0cbe34f832f8dbe0cbe11b832f94020cbe1d6832f94220cbe0e4832f87760cbe0c6832f94160cbe247832f912e0cbe435832f92aa0cbe50a832f88fe0cbe2d1832f88420cbe12b832f93fe0cbe116832f911a0cbe2ea832f897a0cbe2e9832f932a0cbe4fa832f865e2216442895d8c962822446c69f111b27e4446ca11111b2284446c015107521ae1dd886b875a21ae508886b846e21ae500886b941621ae247886b912e21ae312886b831a21ae34f886b8dbe21ae4fc886b838e21ae0e4886b876e21ae4fe886b92c621ae50a886b8bbe21ae450886b956621ae503886b90d62236504888d94362236439888d8cde223600a888d84ae2236215808490d7282c435c8e910d719bc435c66510d70cb4435c7c710d726043254625875a18965088625838e189650586258bbe189645686258c4a281a36fc6df10d72234435ca0910d708dc435c3ad10d72844435c1c710d70724435c3bb10d72ac4435c9fb10d7123c435c86b12bb257450a486b877621ae1d6886b942221ae11b886b940221ae36f886b956221ae4fd886b941621ae247886b912e21ae446886b941221ae0e3886b839221ae1db886b92aa21ae450886b915621ae4fe886b940e21ae55a886b953a21ae559886b955e21ae12a886b84ae21ae34f886b843e21aa557c3b7155f071c557c3ad155f2844557cab1155f27ec557c237155f2804557ca0b155f0eec557c48f155f225c557c955155f27f4557cab5155f2acc557c1c9155f2234557ca09155f22ac557ca07155f2a74557c8a1155f10ac557caaf156f1a7c55bc24301092abe55789fa956b280455ac18d155d2ace4558ab3940e2ace25e8ab38ba62ace0048ab393ea2ace3238ab3806a14aa4aeca0112bb282c4aec89712bb11fc4aec5a312bb258c4aec42112bb09544aec25712bb28344aec9ff12bb27f44aec69f12bb08b44aec95d15671b4c559c4bd1567174c559c63715672354559c9f515671c94559c67315671dac559c0531567160c559c23915671fb4559c273002d2ac61d68ab194222ac64568a0a9557266438f44219402108623f84218b4610864b184208dbf1b7c555c9fb15570eb4555ca11155722b45054a9d80a62a76282878f8f1e268236fc88d0dbf282436fc2370dbf280436fc3ad0dbf070436fc1c70dbf0ee436fc1c90dbf0edc36fc3bb0dbf2aac36fc2410dbf093436fc6df153b0de454eca11153b123c54ec95b153b255454eca15153b08e454ec523153b1b7454ec6e5153b1b4c54eca9d15631754558c4bd1563174c558c15115630024558c59915630174558c33f1563279451ec41314791b7e50586df891e1b7e1e186df84821b7e4fe86df87ce1b7e32386df80121b7e24786df849a1b7e12086df94221b7e44b86df8a521b7e25e86df8dbe1b4a557ca11155f282c3964aab838e2aae11c8aab8aba2aae1bc8aab829a185a36fc3930dbf0f0c36fc6b10dbf1b7c555c9ff15572a94555c41715570c7c2264a9b9546281a468c819110d2236505888d903222363e38854910f1f1c42a47998a461e66173848e8c2b234410d45c58cf217161938a3e89d7087c275c22309d71e644fe433986721c921f7c6390e4508de1d68237942208de11b83ef915a282a11bc3ad046f284411bc23707df281c1f7c8ab141508de4fd823789d608de4fe8237876e08de0e08237877608de1d682378a3a08de1e18237910e08de1f7823787ce08de3238237801208de09c82378d3e08de30a8237863608de11b85c5838e17160e485c5911a171617e85c58b8a2a6e5348a9b897a2a6e042876d80a61db6439876d8a161db64fa876d8eda005a2e2c3bb0b8b0eb42e2c1c90b8b18542e2c9fb0b8b221c2e2c1c10b8b13ac2e2c51d0b8b0f0c2e2c3ef0b8b0f9c2e2c9fd0b8b0edc2e2c6470b8b00242e2c88d0b8b0bf42e2c69f0b8b0c6c2e2c2370b8b2a6c2e2c5c515572aac556c87301092aae53489fa953727e454dc3bb15370eb454dc1c9153727ec54dc8871537070454dc4eb1537147454dc3c315370fbc54dc3e7153727f454dc3b71537191c54dc0091537223454dc2fd15371a7c54dc31b153708dc54dc9f515372a6c555c0531557013c555c09f01092a6e4fc8a9b910e2a6e0e08a9b87762a6e1d68a9b8a3a2a6e1e18a9b89d62a6e1f78a9b93fa2a6e0fa8a9b8c2a2a6e1dc8a9b83922a6e2ee8a9b86462a6e0418522911b14a45054887838e221e443888d8c4a281a443c3ad110f2844443c8ab141518561bc8615838e185644386158c2a22364fd888d8472053230ac3ad0c2b284430ac8ad141513ae2758a0a85ef0bdc39244eb89d618565038615875a177a275ca0b09d713ac30ac1c10c2b08dc30ac615111b223454dc22d15371a6c3b4488d84322236394888d8ed2223634d8a0a8c2b1854446c3b7111b0564446c3ad111b071c446ca0b111b2844446c6a30a5518562758615846e18561d68615838e18561dd8615911a18563b486158c2a2a6e34b89fa8c2b1a7c30ac6150c492236508888d845a223639b888d942a223623f888d8a1a1472275c1c709d71254275c69f09d713ac312c9fb0c4b0de455544eb906a282a11bc23709d7281c275c3ad09d7177c5054237875a08de508823789d608de4438237838e08de1db8237877608de3128237846e))) (q (ReplayFast.packedGroup 6 0x19da4e1c9c3080d15f65b9857d813215f2568c47f1429180e4fa8603807e180a2a7c2690a9d1906340864186321902154c0d10551249e34f892681db149c076c0ed08992b3e23f8acf89062b3e4e28a1492cb0cac31048d993ea236613588d9820e005a30aca150c2b1d1430ac9650a25175e2eb86158b820d022e1caaf0b8735242e1cd450b8735842e1cd750b871fa42e1c0010b8723642e1c5c30c2b368c30aca630c292b361e083e69597191c42c43d987b20742564c0bb0ec51876471861c90b321641f34ac79bde2b1e4228a20958b34fc561cd5714432abc5104ac194022b060c6825a957f0e2455fcbb5157f28ac55fc22f157f2abc55fcbf5157f303c55fcc29157f1ce455fcc7b157f324c55fc7b7157f10a455fc597157f111c55fcbf1157f302c55fcc25157f1cc455fcc77157f323c55fc7b3157f116455fc7dd157f34bc55fc9ff157f332455fc099157f1f5455fc349157f0d6c55fc359157f34b455fc437157f351455fc70f157f356c55fc405157f35dc55fc427157f000455fc37d157f10c455fcd57144335cc510474793fe1d1e0d2870393fe1c0e04685e88bb301ec2eccb610bb30d2423dc6c508f726fc4fe442d850e10b6141842d87a610b63b881ca86ff0e241bfc15d06ff00941bfca2b06ff08bc1bfcaaf06ff30b41bfc73f06ff31fc1bfcc9706ff206c1bfc7db06ff1f3c1bfcc0306ff2fdc1bfcc0f06ff30a41bfc73906ff31ec1bfcc9306ff1efc1bfc7d906ff1f7c1bfcd3106ff20841bfc3ff06ff302c1bfcc2506ff1cc41bfcc7706ff323c1bfc7b906ff1f5c1bfc7dd06ff34bc1bfcd4906ff357c1bfc9fb06ff0dfc216c7d5085b0d6c216cd2d085b3514216cd5b085b35dc216c001085b1764216cd3f085b18fc216cd5708f50dfe515842c86cf0dfc1b3c34906cf0fec1b3cb7306cf2dc41b3c09d06cf00fc1b3c36713f117661c485d9804a17660ae85d9955e176611785d99456176640e85d9985a176639f85d998fe176664b85d98fb617663e785d9903e176660185d997ee176660785d99852176639c85d998f6176664985d98f7e17663ec85d98fbe176669885d99a8e17666af85d98fd617664fd85d987fe176660585d9984a176639885d998ee176664785d98f7217663eb85d98fba176669785d99a8617666ad85d99aee17663f485d991b217666d185d98fce17666b985d99aae176669f85d99a5a17661ad85d98faa10b63d9842d8e2210b664f842d880a10b6142842d886e1c3a150c2a1140d0576012815d8e8e05760ae842d91f627fa0aec02502bb1d1c0aec42d02bb057461a40258712009601285d997ea176638185d993fa17662ec8abf850a3002381c3890e070094381cbf50e071764144c6c3180508be381822f940e08be1178289851228223a3cc2d0e8d2af60a68abd8a2e24d20f8c6ed03e126c630989b1806e05321c4cbb507111fee21487fb8b2e1fee21d87fb97121fee04c834885130a243fdc9b113e91fd64ff87f58d521fd63b5855080231fec008c0110fe9146e6f0851b8a36378a2bec57d13fd2aee61a8abb82ba30924b4cd4912d3357c4b4cd6112d3353c4b4c9691a85279e4f38a1295730e7c4d54ab791e6202255ac9fb1161280e1bb8a03940e13823b8c07b0ee10fa61f48a148eeb1dd45014a2383361a4a23dcd7108f735b423dc47b144711e45114ab38a0a2ac62eb866e844319bc110c2210ce52abe6cf8aaf8fa636720b2c7e302cb059410c48378bda20da4b3c37312cf27f44b3c96712692a5e1e18a9792aa100a51fc263059122361bb888c8eaf0ddc3ab498187260cfa4b0c0f9067d257647589bc911b223450548bd942222b245cc6a10ed122363e58a06910b0f0c442c379110b25e4204408993f202260698089811202fa09fc13f0c3121ae36f886b94e620ea36fc6730dbf19bc36fc3170a21133e4fb84cf899e1572351c69f0d471a6c12a46159a7e18563f386159aba35c22e8c72f0bc517164b08a008aeb08ac45e44b38d361da21ddc9ff0777331c1ddc8fb11710cbe4fc832f90322a5a0e4c6b30679027e04f81c9838e07260e4832f93f60cbe11c832f86f2053217bc22b05ef15d44fe423793fe08de288823785ee26520e4c3ad039328440e4c8ad1415070650081c186f6070612c81c193fa070611181c1938a285204fc6df013f08dc04fca01013f0cbc04fc3ad013f284404fc1c1013f071c04fc3b9013f072404fc3b7013f0eec04fc69f013f090404fc24d013f282c04fc8ad013f27ec04fc18d013d1086328862482b327fc0acca1502b328d40acc41102b3056423b409f9422027e505809f915a027e4fd809f8bbe027e503809f9142027e18d809f891e027e1e1809f93f2027e210809f8d9a027e559809f813e12ce2e984b38a4612ce4fe84b3943612ce37284b392aa12ce50484b3942a12ce32584b3947a17c2210ca1108432284210c9f90843179c210c31b0843123c210c3c308431084259ca1509672714259c4b30b8b07d42e2c5c50ba302f42e8c0530ba30c9c30a45c58ca2171601785c593fe171619d85c590761716071863a88432844210c5df0843281c210c6a308432284210c31b08431714210c4210ba3014c2e8c8e90ba323542e8c63b0ba328242e8c5290ba310442e8c9a10ba317444ff442190761082312c4190bd1108651f8676865f) (q (ReplayFast.packedGroup 6 0x2d660458b5990b22d665538b59824a2d664098b598c622d665a28b5987a62d6610c8b59828e112a3d0c1d10f431e845acc81316b30ee45534b57872628225aac63304312d4e50588a296a3309457e4b4f94162d3e2db860a96931f0450c4b47822a2d1e439866e968b27f45a2c0bb168b19645a2c7b5168b1f8c5a2c1d3168b0f645a2c10315951486664852182ba148601285218e7e14865738521992e14863ed85218f9e14864ff8521813214863d885218b2e14862238521871214865f885219822148661485218e7214865748521992614863df85218fb214863ef852195c6148641085219afe14866058521984a1486398852195e2148664785218f7214863eb85218fba148657285219a9214866af85218fd6148650485218f66148655f85218faa14864df852186b6148615a85219aea14825a1ca0b11312d0605d8b4186762d063da8216906719cc419ca730ced150e2a18832967f17a459fc097154d2cf64038b3d90220cf259dc8c316770d3439e4b39912e2ce64508b398bae20ea59bc5c10ea907c634381f0966b0cb44924b338fb21f7a47fcaef11ff309447f4b1f86922c7a598c9d510fd2c961db81ca88d711ac6f848d391a628222beca0b0afb284445545778aee15f2563ccc7158f2b74563cc0f158f2bac563c9ff158f23ec563cc29158f1094563cae7158f325c563c7bd158f1f64563c7df158f2b8c563c57b158f111c563cbf1158f302c563cc25158f108c563cae9158f324c563c7b7158f1f5c563c7dd158f2b94563cd49158f357c563c15d158f1f14563c7cf158f2084563c845158f37bc563c3bb158f0d6c563caef158f3514563ca21158f356c563c37d158f35dc563c427158f0004563cac7164b1014592cd57164b1c3c592cd3f164b10dc592c283164b2c941ac4ac193f62b065008ac1831a2b065608b2f83b22732596c69f0ce92c463e982c485230934588416385220da20afc15f02c7058c596c27d161d2cae5048b2b9afe2cae49b85c285730cb442a42af97d20abe5418be6822f35a408bcd67022f243408bc2b9022f0abc08b428b9afe0a2e3f5828b91860a2e3fc828b94120a2e4ab828a9653165c2234187942e061e08f8186964f1fcc3714b1b856a170a57fc10315ff0f4c57fc64715ff0f3c1f3451b92ae146e1a7851a8af710a458d4573940e15ce663857395ba15ce607857395d615ce4ff857391f615ce6148573884a15ce5738573992e15ce3de85738fb215ce3ef857395c615ce21485738b2e15ce223857397e215ce6058573984a15ce211857395d215ce64985738f6e15ce3eb85738fba15ce572857392d215ce0ae85738f8a15ce3e785739a9e15ce4108573877615ce1ad857395de15ce6a28573944215ce6ad857386fa15ce6bb8573884e15ce0008573880a15ce3878573886e15ce1ac8573869215ce5b9857396e215ce2bd85738ae62bfa125c0bb0497092c3b1428b961a0a2e145833e964b2c041a44a6d94da112a57dcafb086d0e761c2835882b7105c0ad4397873a0e5e1cb864681ff27ec07fc14f01ff053407fc0ff0c8d11ae3f2846a961f110c587c731161f2bc4587cc8f161f1ecc587c459161f115c587c7dd161d2c8e4ab8b238006146a58fc359163d2c86021833a963f0df458fc437163f2abc2134b1d888e2c6e2cb8b1b88762c6e5c58b1b8ade0d223f3c7e715c12c661ac8436962f23ac58bc801107528ae34c8a2a962b00d41534a39947227fa589c69713910a7e2db868484df281c137c26f053f0c0c14f4adb95b6282a415c44b105729ac22643dd87ba20aa586cd7f161b2824586c0eb161b2434586c8c316192c460b885dc88070f24201c30108052c3e5728b0f86b62c3e6a18b0f95de2c3e6ad8b0f9a7e2c3e6bb8b0e8553281c154c30105530aa420143618fee0d862358360961f355c5634b0b961619da586c5c30ff128862188a219aba288611788e19aee2382008c01113e923860008a208afb2dc42becb010afb15f44704b0b94f619e2584c0591613016c10c4b079aae2c1e2358b079ada1f963f28aec960b1f5c581c7dd15c9190e60e86438c86306a57fca0715ff353c57fc6ff15fd23fe39888ff86b623fe57888fe96032dcc580c08f16e12bfe6ad8ac495fb1cc45784af58fae2bd63ea8af58fba2bd61ad8af595ca2bd257dc34906b1287e60e8a1f943e306a57ccb4b15f3152c5a64af786b62bba1a3c4d3068d2586089896095eb2bbc2e14af38afa2dc2557c70f080928ae4fd8a2b8b8e28ae4528a2b913620ea46cc05311b1207601a814c8e43284445645eb8d3217aa1ddca2b077508be1178720888f2ed422344d7955e135a22bca2b08ad0ade55782b68a432abc290428b955e0a2a1abca2b06af2ed41abc22f06ad0e065da838086b32ed41ac400b845e002a3f7caaf0fdd10c611784308db328ac36ccbb50db111165da84448f9f08bc3e7441d976a1076515841c880b28ac202415d82ba2076515881c903728ac40dc15d10352bc65158c7695df08bc6964aed955e3682012c02518590e261c48bf695d700946174ae9945631ea573ca2b18fd2b961178d2e95c708bc6984ae1955e368a56fcaaf1b492b761c48bf495b738c445b4ad9806a0542561cd5b158734fc561cd7715852b5e07a8ad7820e0cfa2a7c3030a9d2b562618ad589a22b562e38ad3916a) (ReplayFast.packedGroup 6 0x35fc1bfca8106ff05741bfc47f06ff28541bfc84506ff37bc1bfc9f706ff22b41bfc8ab06ff25d41bfc91106ff300c1bfca0706ff35441bfc68506ff1a541bfc9e306ff210c1bfc83f06ff090c1bfc3e506ff27fc1bfccc906ff02641bfc41906ff105c1bfc7db06ff13d41bfc42d06ff2b741bfcc0f06ff30a41bfc73906ff2ba41bfcc9306ff1efc1bfc7d906ff002c1bfc81f06ff155c1bfc07b06ff17641bfcb6106ff11ec1bfc43b06ff0e041bfc44706ff0dfc2caccff0b2b209c5a24557990e155e01285578e7e155e5738557992e155e56e8557981e155e61485578e72155e57485579926155e3df85578fb2155e2298557942a155e38485578e0e155e4fe8557993e155e67f85578d8a155e3db85578fbe155e2ca85578fae155e57185578876155e3ee8557888e155e572855797e2155e15b84ad981623fa1f2c9f507cb0c9c1f2c74907cb13fc1f2c4f704cb2864132c7a904cb12fc2554243902609920dfcb59037f1fac0dfc47f037f28540dfca0b037f26740dfc1bf04872714121c64d0487177c121ca070487090c1f2c5d307cb155c5a042438fd6090e5058243933a090e25682439142090e23f8243942a090e369824390ca090e12183e5838a0f961f286c18d3e1cb21f2c1a707cb27f41f2c67707cb20ec1f2c64b07cb0a041f2c9ff07cb28241f2c34107cb0f94360c9e3052b002432342438fd6090e505824388fe090e50a824390ca090e0d3824393fa090e4ce8243813e090e0eb824381e6090e08182438202090e4fa824384860a5634882958d3a0a564908295852a1b0612386c1843e1b0214ac9f5052b069c14ac9f7052b126c14ac1f5052b157414ac523052b0cfc14ac53f052b14e414ac855052b215c14ac4bf052b002414ac83f052b13cc14ac341052b286414ac2df052b0a5445dc4f70951090e0d382438fd6090e04f824393fa090e0eb82438206090e33b82439076090e52f82438c66090e4ff8243848e090e1218a3890cb245c432c8650b6d12b64fe84ad813e12b647584ad91aa12b647484ad8c3a12b625e84ad941212b636984ad865612b64f184ad834e12b635884ad889612b64ff8243882e090e32383e4837f1fac0dfc9f7037f26740dfcb59037f11fc0dfca15037f282c0dfc93b037f24f40dfc6d1037f1b3c0dfcb1b037f281c0dfc03d037f12b40dfc8bb037f07140dfc79d037f01dc0dfc1bf04871574121c523048727d4121c16d0487131c121c379048725d4121c52b04872494121c14d04871a7c121c2431487192c521ca4316bf278c50448bb895a22ee5ac88bb93ee22ee3f588bb963622ee50388bb807a22ee36788bb8da222ee49e88bb927622ee4ce88bb88fe22ee50a88bb941622ee45d8b5f849a2d7e1238b5f8aba2d7e2918b5f82da2d7e1bc8b5f915a2d7e4ba8b5f8b3e2d7e0a68b5f82062d7e0808b5f83762d7e4fa8b5f898e2d7e4928b5f94862d7e3488b5f92422d7e42b8b5f90862d7e41f8a71943229562748b5e94872854521c677148720ec521c633148727fc521c2191487104c521c41714871a14521c64714870474521c8311449249648b8925922a24964808925920624963ad8925931a215a3a5c9ff0e9714443a5c6710e9713dc3a5ca190e971d2c492c1ff0e4922ee01e88bb941622ee2f388bb8d9e22ee36888bb927a22ee49d88bb92ea22ee52188bb94be22ee34f88bb8d3622ee49088bb8b3e22ee12d88bb90aa22ee11688bb924a22ee52a88bb917619c252fc66f14bf192c52fc87314e1290e48b8a43922a290e3378a43924a2152360c9ff0d8321cc52144ad96b212b64fb84ad8fd612b658d84ad940e12b601e84ad941612b62f384ad8d9e12b636884ad927a12b649d84ad933a12b623f84ad91d612b647484ad8c3a12b629284ad941212b64f184ad922212b625686c180f61b060df86c18a461b063608a5f848e0052360c4130d832854360c9750d831a14360c8310d8313cc360ca5f0d83105c36044ad96b212b63f584ad963612b650384ad941612b647484ad941212b64f184ad943612b620984ad933a12b630e84ad88fe12b650a84ad895a2d8e1268b6392ea2d8e2cf8b638d0a2d8e4188b6389e62d8e5448b638d822d8e4fe8b63882e191a256c413095b1fac256ca0b095b27dc256c99d095b1874256ca81095b2d64256c47f095b2854256c94d095b21cc256c9ff095b19e4256c417095b13a4256c28d095b08c4256c627095b25d4256c685095b20c4256c843095b20fc256ca25095b191c256c52b095b0404256c4ad16c712fc5b1c4c714312d7e27b86709683282c5a0c11516831b1c5a0c4bd1683174c5a0c8f1168327d45a0c8ab1683281c5a0c03516832d045afca0916bf192c5afc69f16bf0de40a64b5d8d3627225adca1516b71d143534b5994162d664fd88ac9667282c455498396662b8a4a6c983129b25345acca8116b3238c5acc925064d2d064fa8b4180a21e3a1edca11112d0996171826587b6099258dca0b1637120c58dca1111551fae50087eb892a1fae34d8a0a8c8b084c322c5210c8b02b45c543af875e191231fc0f30c7f068c0ea40018fd60006000863f8c7e35d2565ca09159735fc58d417f82fe12b20a3c9fd028f08640a3c217028f051c56547a18e6e1e864fe87a18cb21e8605d87a194261e864ff87a18f422d0603d8b419682))))) (q (q (q (ReplayFast.packedGroup 6 0x5fe4fa817f83a205fe0d3817f8af605fe338817f89d205fe50c817f8a8205fe25f817f82fe1bda2bdc4f70af728642bdc4bf0ab90a464fe829186ca0a464fa829194160a464fb82918cde0a4633b82918eb60a46340829189fe0a463e08291852215ee35b857b8aae15ee50c857b8c4e15ee31583408aaf14ec29142918fd60a46325829194120a464f1829186560a4650582918d020a463e0829186ca0a464fa82918cde0a4627f82918a0a0a464fe829188fe0a4650a829193ee0a460e882918522155e0d385578aba155e2918557897e155e44485578a76155e54185579432155e3a7865284cb0684132c09904cb1ec4132c1bf04cb321c132cc3504cb222c132c02504cb1cfc132cae704cb325c132c7eb04cb282c132c21504cb22ac132cd5104cb0dfc132c81304cb0574132cb5904cb27dc132c47f04cb2854132ce4d04cb0a14132c21f04cb1c24132cadd04cb09942abc69f0aaf1a6c2abc6910aaf1a742abc6990aaf096c2abccff0aaf15142abcc030aaf02c42abc0a10aaf02cc2abc0af0aaf303c2abcb8b0aaf30a42abc5970aaf1ce42abc4470aaf2ba42abcbf10aaf324c2abcc0b0aaf1efc2abcc250aaf11742abc7310aaf1f3c2abcaf10aaf323c2abc7b90aaf116c2abc7df0aaf2b8c2abc8210aaf155c2bdc5230af724842bdc5370af721542bdc8570af70b842794557850a155e04c85578f62155e2cb8557888e155e5f885579816155e3f585579026155e31885578336155e5b08557843e155e6a88557940e155e1b2855793ea155e643855793ee155e23f8557942a155e61a85578b1e155e650855787aa155e3d98557843a155e2f4855788b2155e31c85578fba155e338855795ca155e27b85578a0e155e6a485578a7e155e0b585579abe155e1a4855787a6155e000855786b2155e1438557886e155e587855795b63982132c81304cb1c24132c19b04cb087c132c36504cb27d4132ca1504cb282c132c66f04cb1d6c132c68104cb1654132c4ff04cb25d4132c7c104cb104c132c3d504cb1a14132c69504cb1d3c132c6b7131906863f581a19416068610a81a19156068650381a186fe06865ac81a1837e068640981a186ca06864fa81a188fe068650a81a193fe068628881a190d6068634f81a18d3206860d08265822a09962eb826583a609964e68265801209964cc8265834e099602d826596b6099638e8265891609964fe826593620996551826593c60996504826593da099644382659022229a0d0c7eb034311fc0d0c9f703432d640d0c37f034308540d0c1bf0343204c0d0c365034327d40d0c9ff034321ac0d0ca0b034315140d0c69d03431a440d0c511034322ac0d0cd510343281c0d0ce4d034319c40d0c4f70343141c0d0c265034306844fe426593ea099650a826596b609964908265933209961fb82658486099613283408a8b28542a2ca0b0a8b1f042a2c83f10ad068650581a1902606861b281a193ea06864ff81a190d6068634d81a199fe068664381a1986a068634c81a19806068614281a19942068628881a18ce2068628281a19716068627b81a18d3a068634881a1942a06862c781a18342151603d854596c2151629f8545958e151656d8e608a7f2d2c29fcb4d0a7f14fc41641a19416068640981a186ca06864fa81a193fe068643581a18d36068667f81a1998e068664381a1986a068644581a18d32068660181a1850a068656e81a1981e068661481a18e72068657481a1992606863db81a18fae06863ee81a195ca068601281a18e7e068657381a1992e06860ae81a18fb606863e781a18f7e06863ec81a18fbe068657181a19042068628881a18ce2068628381a1941206864f181a19afe068634e81a18d22068650a81a18b1e06860d0854590de15165b085458a8a155e2bd8557888e155e5f885579816155e1dd855786b6155e5778557856e155e56d8e608a8b2d2c2a2cb4d0a8b15143a5421586fe08565ac82158fd608560df821593ee085623f82159416085610a88a087ef210c42b43dd98220f7661483dd8e720f7657483dd99260f763db83dd8fae0f763ee83dd95ca0f7615b83dd95de0f761ad83dd87760f7660583dd98060f76265855c842b285410aca0b042b204c10ac365042b27d410ac87d042b16dc10ac557042b0f7410ac955042b245c10ac865042b08541fbc3f70bb315042ecc6b70bb31c2437b43f790fa0fde48b83f78cde0fde27f892487bb204c1eec36507bb27d41eec87d07bb27f41eec3d507bb087c1eec19b07bb1c241eec59507bb1a7c1eec69b07bb24641eec25b07bb02c41eec0a107bb02cc1eec85507bb215c1eec5e907bb0b841eec83107bb14441eec3f707bb19c41eec94f07bb141c1ee45958cee165641d8b548aaf282c2abca150aaf16dc2abc87d0aaf27fc2abc755122d10b64ef842d939626521bfc7eb06ff26741bf43e597162b1a1bfc7eb06ff163c1bfc47f06ff39341bfce6106ff2b6c1bfcb5906ff06fc1bf43d593fa0f5610f83d588320f5620b83d581ba0f560cd83d595260f561e983d587aa126a1bfcc8706ff30d41bfc31306ff222c1bfc02506ff1cfc1bfcae706ff325c1bfc7eb06ff204c1bfc36506ff282c1bfc61d06ff124c1bfc45306ff0d341bfc8d506ff27d41bfc5d706ff23ac1bfc8e906ff28241bfc32b06ff112c1bfc41306ff) (ReplayFast.packedGroup 6 0x5f44904187836e2cba0bec9f502fb0fdc0bec85502fb215c0bec83f02fb28640bec4bf02fb156c0bec17d030f14d40c3c4ab030f0b7c2794089810a02263f5808988fe022650a808982fe02264e2808993fa0226505808987b602260df808996b20226044818780ee061e4fa81879066061e0c381a18a22068631981a1829206864ff81a1885606860de81a1843e08620c3ca0b030f05fc0c3c2fd030f0bec294414993fa052628881498c6605264ff8149843e05260cd814987aa0862044c7eb01130214044ca0b011311fc044ca15011305fc044c8ad01132714044c9fd01130f6c044c1bf01132d64044c089029310ac0a4c441029322840a4c7eb02932ccc0a4ca07029302b40a4c11502931a3c0a4c9ff02930de40a4ca9f029304540a4c7eb029329cc0a4c9f50293286c0a4c035029328240a4c665029309340a640ad907602b64ff80ad843e02b60cd859481130214044c7eb011311fc044ca15011305fc044c9c5011327f4044ca0b01130f6c044c1bf01131c24044c1cb011327fc044c115011320ec450408596b202163f5808588fe021650a808582fe02164e2808593fa0216142808595ba02165058085915a02166018085981e0216650808587b602160df8085990e02160ae80859c9a021661a80858b1e021647580859502021646a808591d2021647180858c3a02167308085941202166bf8085911602161a6808595b602161958085804a021639f808595ce021664b80858f7a021622e80859156021650380859aa2021650d808593c602162eb8085810a0226039808980ee022603d808996c20226249808988a6022661480898e7202265748089904a02266498089801602263db8089811202b621580ad837a02b60568149971605262cb8149888e05265f881499816052661281498e6205265788149991e05263d9814988b205261af814995c605264108149823e052667f814984a605264e481498f421da2056c0b3015b02b40a4c505029300540a4c3270bd1047e61a811f95ba047e607811f9852047e39c811f95d2047e649811f8f6e047e229811f8b2e047e223811f97e2047e605811f984a047e398811f95e2047e647811f8f66047e22c811f8fba047e572811f856e047e577811f86b6047e1dd811f88ae047e04c811f873a10da044ca090113286c044c32b011327f4044c28501133284044cc87011330d4044c44b01130f54044c9ff01130c9c044c9c90113014c044c505011333fc044cb8b01132b1c044c387137d02163f580859416021623f8085942a02160bf808587b6021646a808596b202164748085941202160c38085915602165038085943602162eb80859aa202162c780859c9a0216730808595b602164718085950202164e2808593fa02166508085837e02166438085834202162158085823e02161238085810a022627f8089923602263f5808988fe022650a808990ae022641f8088823f005455640898fd602265058089950202264568089980602261bc808993ee022623f8089942a02261fb8089885602261dc808991aa02264748089941202264558089940e022650d80898bae02266a8808991c6022644580898c3a02264fe8089850a02266508089908a02266f78089986a0226044811f8c4e047e33c811f8a0a047e439811f9716047e126811f84a6047e123811f90aa047e5b0811f99fe047e290811f8e92047e1a5811f84f2047e093811f939a047e444811f8202047e0dc811f8ab6047e255811f83f2047e16f86ec81131fac044ca0b01132354044c8e901132824044ca1b0113175c044c9e301130cac044c8e301132a04044c9fd01130854044c21f0113066c044c0850113014c044c505011321cc044c0bd0113022408fc24d023f035408fc091023f194408fc859023f191c08fc11f02930b440a442159416085646a82158bae08564718215950208564fb821593fe08562bd832683431fac0d0ca0b034323540d0c8e9034328240d0ca1b0343175c0d0c9e30343321c0d0cc350343238c0d0c88b034300940d0c73f03432b9c0d0cc97034305740d0c7bd034311740d0c61d03430d340d0cd7f03432a040d0c28503432b740d0c9f7034311fc0d0ca1503430d940d0c7090343124c0d0c9ff0343331c0d0c45303430c9c0d0c94d03431f640d0c5050343094c0d0c00b03432e2c0d0ccff0343165c0d0c7df0343111c0d0cae303432fc40d0c82107b9061e505891082ff1fac0bfc99d02fd052650481498726052619581498fd6052602981498a0a052627b814990e6052605e814982d60526162814994320526069814981aa05261238149804e05260a48187855a061e1a1818682ff282c0bfc8a102ff282c0bfc21502ff22ac0bfca0702ff0dfc0bfcb5902ff06fc0bfc81302ff0d940bfc9f502ff27dc0bfc1a102ff05fc132c11504cb1b1c132c5d704cb072c132c63104cb074c132c00904cb27f4132c1a304cb122c132c6b704cb155c132c26505231a7c148c4cf029909965058265906609963ad82658d02099631582658fa22d220bfc7eb02ff282c0bfc21502ff22ac0bfca0702ff0dfc0bfcb5902ff06fc0bfc81302ff0d940bfc9f502ff27dc0bfc47f02ff28540bfc26502ff27f40bfc95502ff0de40bfc29102ff1a440bfc69d02ff24840bfc54502ff0fdc0bfc17f0bb31adc538417f93fa)) (q (ReplayFast.packedGroup 6 0x100e2018a108ccb25944fc464592c62802315c4cb14a5090e18a82428c4f20ac50946038d3e26c22ecc9c31421172e01586028b2f204c52c4449865a1122246c6470a55122650584898912123634d848d891a1252141ca0705073544141c28315850ec607d83b180f60ec61d881ca8aef323c2bbcc0b16a11236509848d810a1236241848d94161236508848d8e4212364fd848d81f612361fe848d806e15721cbca09072f27ec1cbc379072f22ac1cbc153072f281c1cbc397091b015c323448989121236500848d8906284a244c489091b1c84505448994261226500848993f61226042848981f61226241848994221226505848987fa122601b855c883f0d7c23d435b9abe0d6e4b48d5082d705740b5c7c502d71f3c0b5cadd02d7303c0b5caeb02d710a40b5c59702d7111c0b5cbf102d7302c0b5cc2b02d710940b5cae702d7325c0b5c7bd02d71f640b5c7df02d72b8c0b5cc2502d7108c0b5cae902d7324c0b5c7b702d71f5c0b5c7dd02d72b940b5cd4902d71f840b5c9f502d721140b5c81102d7201c0b5c57702d70d240b5c35902d710dc0b5c70f02d7107c0b5caf102d7323c0b5c7b302d71f540b5c35b02d72bbc0b5cd4502d728840b5c37d02d7109c0b5c41d02d712440b5c3fb02d716140b5c69102d70cf40b5c48902d712340b5c9531481015e504805780ae05ae0b589968b87107c578411b8236170e37086228a9713cc42445458f121a122a1c7e915bd14fe3ef8ae28a6b27ec29ac1d30a6b273429ac1a714ed14866ab88e08a2f1a6c1564491892227d2274ca0b115502163f58085810a13a650884e98906284a255c90d0b85057e664815f93fe057e3fd815f888e057e1c4815f981e057e575815f8e7e057e573815f9036057e3e2815f8f9e057e6a8815f97e2057e605815f9856057e39c815f95d2057e64c815f8f7a057e3ec815f8fbe057e571815f9042057e649815f8f6e057e3eb815f8fba057e572815f9a92057e6af815f8002057e04c815f8692057e503815f908a057e6f7815f86b2057e55f815f886e057e60e815f82be306a249c51709272af4249c9350de50b46168849384ca28620bec17d13e9115e0808aa082fb0b440be445396a62d3a1eec9fd07bb191c1eec97f067d02163f58085810a172a1cec54b06790e1e61a838787760e1e22b838781322bea1c2cd49070b357c1c2c001070b230c1c2c7f9070b35141c2cb0d070b356c1c2c33f070b35dc1c2c28715890dfe6f0837f9bc60dfe423837f908228621afc34f06872d2c1a1cb4d06872be41a1c53906790b7e003888a810b021450942c589d20b12168c4f705a318d433842c589ee19d2158c9150d050ab639b8768855727ec456429190860a4641f829194320a4615582b084f3184c2ae4265897e09962a1855a81d703ac4fd42538726191a123c077048f040434741a181e621b2075c0eb034106fe58c870e82ff2d841c24109942a04264cc8b5a816f1b146504089819a0a82042c17f010b0224042c085016f282c05bc2fb016f0bf429440898fd6022623f8089821202261db80899416022604480b78d3e02de50a80b782fe02de45680b796b202de4e280b793fa02de1ed80b7822a02de0df80b793ea02de05b82478bbe281a0dfc115037f282c0dfc5d7037f00240dfc8ab15350216044808594160216456808596b2021604281bf93ea06fe08081bf8afa06fe50380b78d3e02de01a80b7829a0de2042c7eb010b282c042c089010b1a6c042ccff010b27dc042c47f010b2854042c17f010b2714042cca1010b06fc042cc87010b30d4042cb59010b27f4042c285010b2b74042c8ad010b300c042cc0f010b2bac042c73f010b2b9c042cc97010b1ef4042c3db010b222c042cc29010b1ce4042c825010b1f7c042cae3010b163c042ce4d010b0424042ce61010b2b6c042c441010b10ac042c3b9010b0edc042c15d010b1174042c7cf010b1a74042c691010b1a7c042c085016f211405bcdef016f295405bc247016f01dc05bc1c3016f06f405bcb61016f15f405bc17d016f281c05bcd51016f1f1c05bc9cd016f2a8c05bc821016f282405bcd7f016f046405bc009016f0d0405bc493016f047c05bcb8b016f02dc129c50504a705ac129c67104a7144432242478fd6091e505824788fe091e50a824787b6091e52a82478d36091e67f824793ee091e4e28247990e091e4fe8247850a091e34e82478d22091e10a82478d1e091e080824782fa248210ac9c5042b328410aca0b042b0f6c10acc35042b27fc10ac511042b19c410ac505042b13dc10acb8b042b15f410acb61042b281c10acd51042b2b1c10ac53f042b1f0410ac83f10ad0426505810982fe0426084821585fa085617d8528834303cc551410996b204263f58109837e04261b2810993ea042650581098112042634f810988fe042650a810982fe04264568109938a04264fe810987b604260a481098342042608a8109821208562eb82158c6208560ce821580120856455821593fe0856503821593320856551821589160856463821593c608564d88215941208562ad821590fe0856443821590220bd20d0c7eb03432d640d0c1bf034327dc0d0c47f034328540d0c17f034327140d0ca0b03430f6c0d0c14903430d940d0c9f5034302240d0c69d03431a440d0c085034319c40d0c4f70343) (q (ReplayFast.packedGroup 6 0x466456811890872824421cb310c951f9628a8a8a8d1f192c347c8f1072b141c1cac5d70ce9046650981198bce0466244811993fa04660a38119980604661d681199c9a04661dc8119876e046667f8119940204661428119994204662428119990e046608c83958d3e0e5632b83958d460e561bd839590620e5650a839596c20e562be8395940e0e566a88395872a1a3e4e6868f986a1a3e0ec868f83d21a3e0ea868f96961a3e059868f97161a3e563868f95b6398208cca130233179c08cc489023327f408cc147023318ec08cc3b7023313a408cca0702330464347c42d0d1f0e54347c68d072f27d41cbc39706f11a36419868d8c6e2ce21caca01072b12241cac18d072b2a8c1cac395089910b6509842d875a10b61ed842d89d210b6503842d828e10b6500842d93fa10b6244842d84b210b60c6842d8b4210b64fa842d943610b603b842d848e10b6504842d83aa10b643f842d8c9610b60d3842d88ae10b22d0c8330b4318dc59c41e390fe078e4f0864a8233284c08cc5e70233122408cc63b023313a408cca0702330edc08cc1470233280408cc9fd0233285408cc831023308ac08cc18d0233168408cc11903c7191c0f1c00903c72ce40f1c9f503c7286c0f1c07703c728240f1c1d503c7192c0f1c1e307d1168644b85a19142168629585a18a22168601a884288ef282c23bc8e908ef192c23bcb3715290c1e1cc8306872f01dc1cbc035072f07541cbc1d902a1051e4fe81479426051e0a38397872e11de4ff8477883211de20b847788ee168607985a1820616862d0868d81761a3610f868c8b4327f42d0c6470b43066c2d0c3dd0b430f9c2d0c8590b4319342d0c813152511de4fe847781ba11de1bc84778fca11de301855c872f282c1cbc489072f284c1cbc147072f0e5c23bc4770b4303ec2d0c1010b4327d42d0c1150b431a6c2d0c8610b4328242d0ca5d0b4319dc2d0c637167111de2198477886a11de50584778d3611de2d7847796ba11de3b48477942a11de1168848872f051c1cbc9f7072f27f41cbca13072f0e5c23bc36508ef072c23bc1d308ef27d423bc07b08ef01cc23bc3e108ef067423bc55d08ef281c23bca0b08ef27f423bc69b08ef16bc23bcb5d08ef1da423bca1508ef08b423bc7b508ef1f8c23bc33b08ef021c23bc48b08ef0f4423bc38b08ef21dc23bc9e308ef282423bc8e908ef141c23bc87116710e5e0a3839794260e5e5058397875a0e5e40983978c9a0e5e1dc8397876e0e5e2ef8397940e0e5e34d8397915a0e5e4fe83978b5e0e5e3b483978f6a0e5e3f183978c8e0e5e55183978a560e5e01b8397848a0e5e4fe839791ce21da0a3ca0b028f27f40a3ca13028f12240a3c5e7028f0e5c0a3c103028f1a6c0a3c477028f27fc0a3c19b028f1f940a3c5a1028f11540a3c5db028d16864fe85a18d3616864ff85a18fca16860cd85a18912168650985a1820616861dc85a1828e113223bc0fb08ef18ec23bc69b08ef040423bc9f508ef045423bc67708ef18dc59c439793fa0e5e5098397872e11de4ff84778d1e11de0cd84778c6211de03d8477902611de1d6847786f211de2ae84778c0611de3f28b3e872f284c1cbc5e7072f12241cbc527072f284c1cbc5e7072f27f41cbc489072f204c1cbc3ad072f0edc1cbc64d072f177c1cbc31b072f22841cbca07072f1a6c1cbc63b072f17441cbc511072f16bc1cbc769072f28541cbc22d072f11dc1cbc3970b4316843254397915a0e5e504839794360e5e419839794d20e5a10bc747042f122410bc21710d70cec435c1b914952196475866e909314bc424c44d109306e4424c40d0d8d10c62268431826e11da117c431045d009e01380bc908f19bc423c673108f0c442884843906627d2310c0770c411d6e141875a870f321c1c3c0f3070f040c1c3c133070f0e141c3cbe7070f0e1c57b4841899a1572418ca0110631224418c22b04b120b62ec882d881220b62708a0681371ec404dc42901372dcc04dcb710137026c4df482b8bb2281a236cd7f08db2824236ce3108db37bc236c48508db393c236c5d908db1fec236c46d10570e14593482593ee2096265855c8ff728543fdc2b715b51fc661287f188861fc64f887f189ea2c623f7c03702a11fae266855c897f150425fc4bf05811fa61bc87e9915a203a3f2c21f1591057e244815f890a057e643815f942a057e0af8ada8097012c10d46b98ea21ae63a7879a88df1f94237c6b908dd1f7e1e185d88c9327fc324c3c90c930f1c324c6510c93299c324c64904351f763e988548f5313542ae47a18f3a27da3adc33b0eb7255c565474b90261d2e1bc874b92f610223a4cd7f0e9328243a4c1170e9304d43a4cd710e9334d43a4c7e70e9334fc3a4c7f70e93355c3a4cdf308d735b4235c46b0ae116063f785808e631fbc3f8446f88de2bb2212caeb0849009601287308e7f2bac39843898712304239cc389181d0ffe56e8c0e87030e041ff435986b20ffa21bc381086d11e623c8ae086bb0d745724425884a2b9a398c73f15cd108e2118ae8888f1ce4574443b8876111a0aac69902ab1a7c0aa47078d3e2a4237bc39f162d1bb655482568dc3197c505447388e62852132c26513ed1b1e57f89fc85530aa450844579142282a075c45713f5039e07380ea8d8322b450845578aae27da35bc8ab1415) (ReplayFast.packedGroup 6 0x404040c9f501030454040ca1301030eb4040c1c3010303cc040c11901033984040ce4d010310d4040c43301030ee4040c3b7010333fc040ca0101030a14040c48901031214040ca0b01030434040cb61010337bc040c081016b08b405ac209016b08ac05accc7016b285405acadb016b1f6405ac6c1016b15f405ac53f016b033c05acc03016b354405ac3ff016b30a405ac447016b324c05ac7b7016b1f5c05acb03016b352405acd5f016b02d406cc7c701b323a406cc8d101b3221c06cc80701b3204406cc3f701b321c406ccb8b01b30d0c06cc69d02d502d666380b591f602d61ff80b5985202d622380b5992602d63db80b58fae02d658180b5804a02d664b80b582ba02d63de80b588ba02d63e780b58fb202d629f80b5904202d604d80b5941202d66bf80b5856e02d657b80b5877602d660580b597e202d659480b5887602d65c580b58ade02d605a80d9869203660bf80d9937e036624880d981c2036658885b48103282c040c0cd010303ec040c101010327d4040c1190103284c040c435010310cc040c3ad0103051c040ca0101031224040c65701032124040ca1501030f6c040c8a101031444040c08101b323a4347408193ee02065098081875a02064fe8081828e02060668081820202064fa808181f6020608a80818386020650080819416020608680818912020608c80818866020621a80819092020650a80818afa02066a8808199fe0206643808191f6020661a8081804a020664b808182ba020665080818f7a020622e80818f9e0206142808184b202060a28081980602061ff8081985202062238081992602063db808188b6020629f8081904202061dc808183720206099808190b20206580808183f202062f480819cc2020624280819c9a020656d8081831602065b0808181360206069808181aa020650480819afe020606c80818832020620b808188f6020619d8081810205a61e9816986ce05a60188169926e05a61438169887605a61fd8169904605a66a3816997e205a621b81699abe05a66058b0e821b2804086c489021b0f7c086c01510d5033e50388aa819b0464066ca13019b3984066c3ad019b3934066c433019b0ee4066c3b7019b051c066ccff019b2804066c9fd019b0a14066cca1019b1224066ca0b019b05a4066cc35019b0e5c066c0cd019f15f4067c6c1019f281c067cd51019f0434067c657019f033c0f4ca1b03d328240f4c8e908590436601810d96c20436244810d890a0436643810d84120436115810d8482043656d810d939a04360ec810d83d204360ea810d9696043605983e4819f284c067c3ad019f051c067ca01019f27f4067c119019f282c067c0cd019f15f4067ca07019f0edc067c433019f05a4067c489019f0374067c657019f033c086c47701b3284c06cce6101b3122406cc48501b30eb406cce4d01b3051c06cca0101b3282c06cc9fd01b3195c06cccff01b3328406ccc8701b30a1406cc6c101b3300c06cc57d01b3354406cca0701b30f6c06cc3b901b32d8406cc09b01b30edc06cc5a101b335fc06cca0901b330d406cc8fb01b30ffc06ccc2901b3111c06ccc9301b31edc06cccc701b31f5c06ccb0301b3009406ccc9701b3057406cc7bd01b3117406cc7cf01b3116c06cc53f01b3208406cca0b01b3235406cc8e301b3187406cc5d701b30d3406cc7fb01b32bdc06cc3bb01b3302c06ccbf101b3269459440cf8772033e1db80cf93fa033e20780cf881a033e23280cf88c2033e32380cf90ee033e1f380cf842a033e0ce80cf8d92033e19f80cf8916033e06c8368819b284c066c3b9019b27f4066c147019b0464066c3b7019b2804066c489019b2854066c831019b103c066c22b019b1034066c69f019b191c066c215019b21bc066c6c9019b0cfc066c3d1019b21dc066c083019b0334067c0cf021b0364086c473021b04341d1c3a30d1b1adc346c64b0d1b2824346c2a10d1b00dc2ad421580e608560de82148bd3281c455439794260e5e4fe8397828e0e5e500839782320e5e5058397875a0e5e1db839788660e5e0b4839789120e5e1ef83978d460e5e00a839789d20e5e3608397940e0e5e346839682d3282c0b4ca0102d312240b4ca0d02d31c840b4c18d02d309640b4c57d02d3281c0b4c9cd02d32a8c0b4c1d902d305a42f4c1d50bd302bc0bc4119828e0466500811993fa046650981198912046608c85e993fe17a62e285e986f617a60cd85e9843e17a62f487038e0621b6050886d812e21b60ea886d83a221b6099886d8772085642c833a8233046410aca13042b122410aca0b042b179c29341f183e2156a08cca0b023322b408cca1302330ee408cc9fd0233051c08cca010233122408cc119042b045410ac0fb042b040410ac9f5042b282c10ac9f7042b0eb410ac5e7042b18ec10ace4d042b204c10accff042b321c10ac285042b121410acc03042b21b410ac22b042b087c10aca15042b398410acadb042b21c410ac69d042b1a4410ac215114121c6505887181f621c6080887193ea21c608a88718cee21c631b8b3890db051c436c11910db03ec436ca0110db1224436ca1310db0454436ca0b10db179c436c63b10db195c436c89710db228441d486b90e621ae351866e82330464435ca1310d71224435ca0b10d7179c29341198232282a430c8eb0899)))) (q (q (ReplayFast.packedGroup 6 0x30624480c19416030650480c194ba030650080c1804e030611580c1942a030602680c1908a03062f380c199fe030608c80c187aa030666380c19942030664380c191f6030661a80c1804a030664b80c18f7a03063ec80c18a7e030608180c181e603064fa80c1850a030634f80c1848203060a180c1828a030627480c1820a030643580c1980603066a880c19716030606080cd9cc2033629780cd80f603361ff80cd827a03365b080cd985203361e980cd888e033664980cd8f6e03363eb80cd96060222026ca0b009b281c45540279426009e24480278106009e07d80278102009e50580279412009e52e80278bce009e0a3802799fe009e08c80279402009e1ea8027998e009e6508027990e009e47d8027986a009e0128027992e009e3de80278fb2009e29f80278206009e079802793fa009e1b28027850a009e12c802787be009e32b80278316009e0c980278282009e09980278286009e0a2802781a6009e27480279806009e5b08027940e009e6a8802787fe009e6148027888e009e64980278f6e009e3eb80279606009e08280279716009e0268027942a009e42280279cc2009e2978027827a009e1e98027804e03360e880cd8bb603360398088804f2854013c845004f2e2c013ccc7004f321c013cc35004f0ffc013cc29004f111c013cc93004f1edc013c7d7004f2c0c013c025004f325c013c7bd004f1f64013c53f004f0574013c7c5004f1f3c013cd51004f2084013ca07004f35fc013ca09004f282c013ca13004f179c013c489004f1214013c1b7004f067c013c089004f0d3c013c25f004f24a4013c027019b3934066c7d3019b2b6c066c857019b047c066c49109e502266bf80899a9202266af8089850e02266a180899ab602266bb80898a8602265058089942a022624380898912022624280898ffa0226643808982ba022666380898f8a02263e78089904202266f7808994120226718808981360226594808997e2022660580898776022657b80899a7e02263fd8089856e02266ab80899c9a02263fc80899ae602261e380898816022638680898fce0226180808986c602263fb8089867602266f98089856a11aa026ca07009b2824026c9fd009b103c026c40d009b0f4c026c6c7009b0f3c026c1b7009b067c026c57f009b0224026c33b009b0bb4026c25f009b009c026c7d3009b0a3c026c681009b0e941b44027940e009e5048027854a009e13d8027809a009e01382c88113281c044c27f0111020e4fe80838102020e0e5808383a6020e0a380839402020e4fb80839416020e3ce80838106033609080cd81b2033611580cd830e033650a80cd8d3e03360c680cd91d202d2041c0cd010727f4041c0810107074c041c08302d307640b4c1cb02d327dc0b4c79d02d31d5c0b4c15102d300dc2ae40839412020e06680839416020e4fb80839426020e2f3808393fa020e04080838396020e3ce808380f6020e0e98083833a020e08c8083828e020e244808387be020e057808389d2020e1bc8083940e020e4f180838a5e020e09e80838c8e020e19f808382a2020e1e38083806e020e205808390ee020e2ad80838536020e14b80838106033e07082c8819b27f4066c081019b072c066c9f7019b1e74066c1d3019b051c066ca01019b0334067c0cf02d309040b4c1d902d3054c1bc40cf828e033e67f80cf9426033e08c80cf9402033e04080cf87aa033e66380cf9942033e64380cf93fa033e14280cf8396033e4fb80cf8f3a033e60180cf87fe033e03d80cf96c2033e04d80cf819a033e05980cf9716033e59480cf97e2033e60580cf9856033e21280cf992e033e3de80cf8fb2033e29f80cf9c9a033e0e980cf833e033e0ce80cf82ba033e3e280cf8f9e033e24480cf890a033e12c80cf831a033e61a80cf8776033e22380cf95ee033e64980cf8f6e033e3eb80cf9606033e6a480cf8fc2033e06c80cf9412033e6bf80cf89d2033e50380cf9aa2033e4f180cf819e05a63fd8e6081b3051c06cca0101b3122406cc9fd01b3284c06cc25901b3063406cc69f01b3282c06cc1cb01b301ec06cc1d301b3067c06cc36501b327d406cc11901b323a406cc64b01b3115c06cc0b501b321fc06cc89701b3052406cca1501b3252406cc39501b3103c06cc8f701b30cec06cc3d108e1033e4fe80cf881e033e20680cf8676033e32380cf8916033e1e880cf82a2033e2bf80cf806e033e041855a819b3934066c9fd019b0a14066ca13019b0204066c1cb019b27dc066c79d019b300c066c3ff019b01ec066cb61019b026c066c1d3019b0674066c147019b33fc066cca1019b321c066c15d019b0464066ca01019b0f54066ccc7019b1f14066c7cf019b1224066c485019b0954066ca0d019b0f7c066c645019b1a7c066cc35019b076c066c015019b2854066c8fb019b0094066cb4b019b13a4066cc29019b325c066ca07019b3544066c447019b1ef4066cc93019b1f64066c7b7019b14fc066c7d7019b2084066cb03019b2c74066cbf1019b302c066c3bb019b2bdc066c0b5019b2824066cd7f019b278c066ce610ff502d625b80b5941602d650980b586ca02d64fa80b5828e02d650080b588ae02d60a4868e81033284040cc8701030334040c0fb010323ec040cc3501030094040cc9701031ef4040c9f7010327f4040c1470103) (q (ReplayFast.packedGroup 6 0x564d38015941a00561ef8015802a20ca019c9570eb5009e4fb80279426009e244802793fa009e6508027850a009e0a380279402009e67f80278232009e013803393fe00ce2e2803386f600ce0cd8033848e00ce2088033883200ce20b803387aa00ce10f803381aa00ce06980338d3e00ce0c6803393ea00ce50a8033875a00ce1db8033877200ce06e803396c200ce5058033986a00ce72680338d8200ce1ed80338afa00ce323803388f600ce7308033822a00ce601803390b200ce0af8033867600ce5c58033800600ce34480338a0a00ce45080338b6a00ce3198033923619d2013c083004f03ec013c115004f284c013c081004f0d94013c9f5004f0464013c147004f27dc013ca0b004f009c019c7c7006723a4019c033009b2854026c0b5009b1a74026c691009b221c026c87f009b0fdc026c807009b2044026c83f05a100ce4fe803386ca00ce4fa803381f600ce2838033941600ce4748033822a00ce5008033906200ce20680338d3e00ce1e9803388ae00ce33a803386a60522013ca0b004f284c013c5e7004f27f4013c081004f0464013ca09004f009c019c04d00670304019cb6100670334019c699006700cc044c07b0113176c044c2ed0113097c044c1db01130764044cb4b011310a4044c0d9011304f4044c16701130b2c044c29b01130a640a74033810600ce07d8033941600ce06680338d2200ce34e8033828e00ce5008033942600ce244803393fa00ce060803384aa00ce4fb8033810200ce1b28033822a00ce504803394ba00ce0138033845600ce50a8033845a00ce2f38033823200ce1ea8033882600ce01980898012022609e808982ce022604480af83a202be0578121962205f2044c1a701131c8c044c62f0113219c4504033828e00ce5008033942600ce244803393fa00ce060803384aa00ce5b08033813600ce67f8033823200ce040803387aa00ce6638033994200ce6438033810600ce07d803391f600ce61a8033804a00ce64b80338f7a00ce3ec80338a7e00ce0ae80338f8a00ce3e78033850a00ce5058033819a00ce34c8033980600ce1ff8033985200ce2238033992600ce3db80338fae00ce58180339a9200ce3f080339bde00ce06a8033804e00ce1158033942a00ce0268033908a00ce1138033845200ce081803381e600ce24280338c8e00ce1e98033891600ce0a780338066022606c808983a202260398089816602265c58089965202265f88089981602261dd808995ee022659580899cc2022656d80898112048672681219aa204861e38121853a102a06ccd7f01b3051c06cccff01b3284c06cc11901b3280406cc08101b30f5406cccc701b3328406ccc8701b3020c06cc0fb01b323ec06ccc3501b3009406ccc9701b31ef406cc7d901b314fc06cc9fd01b30a1406cca0b01b3033406cc69901b3300c06cc3ff01b330a406cc44701b3324c06cc7b701b31f5c06ccb0301b3352406cc48901b3282406cc02701b308ac06cca1501b3013406cc3d301b30a1c06ccd4301b3358406cc22901b3030406cc25501b3035406cc22701b3040c06cc64701b303cc06cc48b01b3053c06cc03301b324dc06ccd7501b3150c06cc15d01b31f1406cc7cf01b31f8406ccb6101b337bc06cc48701b3211406cc48501b31ff406cce3101b3076c06cc1dd01b32d2c06ccb1d01b32fc406ccc0b01b30eec06ccaf701b32cac06ccd3f01b31fe406ccd5d01b335c406cc7e701b31fdc06ccdf301b3398406ccadb01b31c3406cce4d01b30d8c06cc40b01b315c406cc29d01b337c406ccd51160d03360a380cd9402033650980cd891203364fe80cd96c2033604080cd8106033607d80cd9416033650480cd804e033611580cd809a03366bf80cd8bce033667f80cd823203361ea80cd998e033665080cd990e033647d80cd986a033601280cd992e03363de80cd8fb2033629f80cd8206033607980cd82ba03363e280cd8f9e033614280cd890a033627480cd9aa2033641080cd819a036603d80d98bb6036649480d983b6036672680d99696036621480d9963a03665f880d98712036661480d9888e036664980d98f6e03663eb80d99606036606c81218776048657b81218ff6398208fc1670585036621480d9963a03665f880d99816036660188ac819b284c066c147019b1224066c0c1019b0954066ca0b019b2824066c04d019b179c066c119019b033406cc0af01b3036408fc13d023f059c4cf40d993ee036606680d98f3a036660180d980e603660a380d999fe036650980d98232036650080d9810203661ea80d9998e036665080d9990e036604180d981f6036661a80d991f6036624480d99412036652e80d9820a03665c580d993fa03665b080d98136036659480d9850a03665f880d98712036661480d9888e036664980d98f6e03663eb80d99606036627480d99aa2036601380d98456036650a80d9809a036642280d9804a036664b80d98f7a03663ec80d98a7e036608180d981e603661e980d9891603667308088819b284c066c081019b020c066c489019b282c066c04d019b179c066c0f3019b0464066c52f019b04f4066c48b019b27f4066c9f7019b0204066c365019b27d4066c027019b0744066c1d9019b0304066c8890ab903064fe80c1828e030650980c1810203061b280c18106030608a80c181f6) (ReplayFast.packedGroup 6 0x2fc4019c389006730a4019c4470067324c019c7bf00671f64019c53f00670574019c7db00671f3c019c08300673544019c82100670f4c019ca07006703cc019c48b00673984019cdef0067034c019c0d5006700cc044c8c301130a1c044cd470113357c044ccc7011333fc044cd7f011338c4044ca0b01131224044c4850113321c044c69f0113195c044c699011320c4044c45f011311a4044c4630113119c044cc030113327c044c6e301133784044cc0b01131edc044c3bb01131f5c044caf701132c0c044cd4501130e14044cd5b01131fcc044c70d011335dc044ce4d01130d8c044c5430113102c044c7490113058c0a7403381f600ce4fa8032810713342ae405f93ee017e013805f9426017e504805f945a017e00a805f86ca017e4fa805f8102017e291805f8a76017e6f7805f897e017e5b0805f9416017e026805f99fe017e244805f8656017e1d0805f91f6017e643805f83a6017e0e5805f80f6017e039805f8f3a017e059805f8142017e1f0805f8aba017e5c5805f96e2017e503805f806e017e263805f93c6017e041805f8826017e02f8089986a022673080898a5e022609e8089811202be50a80af96b602be4aa80af8e8a02be48080af90fa02be3c480af8a6a02be27b80af916a2cb2044c20f0113331c044ca090113281c044c9e301133544044c4850113103c044c33b01130224057c377015f0efc057c3010815022636280898852022658e80899806022639c8089985202262128089992e02261a4808986b202266058089984a02262118089992602263df80898fb2022629f808995fa022664780898f7202263eb80899606022627a8089963202263878089880a022638880898faa022657b808982ba022622e80898f9e02264108089834e022671880899416022672680898a5602266a480899abe02260f2808980b6022608e8089851602264858b2680bf282402fc32b00bf063402fc39f00bf265c02fc05700bf0e2c02fc05f0915020e50580838742020e22a80838726020e1cf80838066020e34f808382aa020e0a6808380b6122a040c0270103282c040ca1301032824040c04d01030054040c365010327d4040c48901030cac040c3a101031a8c040ca0d0067282c019c833006718dc59c401594260056504801593ee00560138015941600564098015875a00561db801586f200563d58015938a005618d80158bbe005645680159142005650a8015940e005650d8015809a005600a8033822a00ce07d8033838600ce08680338a4600ce36e80338dca00ce51e8033941600ce2ef80339aa200ce5098033941200ce5168033809a00ce67f8033990e00ce1578033980600ce1ff8033863600ce3218033985200ce2128033992e00ce07d8033986a00ce2238033992600ce3df80338d8a00ce5b08033885200ce58e803397e200ce6058033984a00ce57e8033991e00ce3dc803388b600ce29f80338f5600ce5038033943600ce29180338de200ce64f80338f6600ce22c8033960600ce6a480339abe00ce37580338dca00ce0ae803388ba00ce3e78033904200ce25f803381a600ce06a8033938a00ce50a8033967600ce2448033890a00ce37180339c9a00ce3268033865600ce6bf80339c6200ce43080339cc200ce22680338fe600ce1c980338ff200ce1e98033850e00ce6a180339ab600ce0198081838202061dd808195ee020669f80819aae020626b80818aba020608b88888067321c019c0fb006730d4019c64300673094019cafd0067323c019c7b3006737bc019cb61006703cc019c11500671444019ca090067286c019ca1500671224019c69f00670904019c67500670b14019c10500670fa4019c4ff00672e2c019c34b00670dfc1c34015804e00564fb8015941600565098015941200565168015809a005667f8015914200561d680159026005618d80158a2200566438015876e00561578015915a0056601801587fe00563218015985200562128015992e00562ef8015940e005650d8015938a005650a8015967600566a880158912005624280158dc6005672680158f5600561bc80158772005671880158d8a00560ae8015802a00ce06a803381a600ce5b080339bde00ce2148033963a00ce5f88033981600ce6128033884600ce64980338f7e00ce22e80338f9e00ce0418033882600ce2088033881a00ce7308033998e00ce3f980338fb200ce3fc80338a7e00ce4108033810200ce03980338aba00ce2918033871600ce3788033986a00ce64f8033877600ce3db803395ee00ce3eb8033960600ca040ccc7010333fc040c4890103321c040c1d501030204044cc9f01131edc044c7d701132c0c044c089015f2bdc057c3bb015f30d4057c18d0d7902266a880899a9202266af8089940e02266bf8089941202266a28089806602266ad80898352022619f8089850e022669f80899aae02262ae808989ae022601b8089822e0542041ca130107009c041ca0b01072284041c8ad01070eb4041c81301070c6c041ca2d01070de4041c5df01071444041c0830113133c0a640838912020e50480838656020e4308083940e020e50d80838d3e020e0c6883280673544019cd490067357c019c0010067351401940818de202060f280818fde0b02026c69b134d00565048015940e005650d80158912005650580158d46))) (q (ReplayFast.packedGroup 6 0x436509810d802a0436508810d875a043603d810d80e6043619d810d8bce04362bc810d93fe043645f876881b3284c06cc48901b327ec06cc01501b3284406cc3ad01b30de406cc5e701b3158c06cc9f701b30d9406cc9f501b324cc06cc3b101b301cc06cc33b01b30364086c38b0ab9036650080d9875a036629380d98f6a1d8a066ca5d019b23a4504404d81c6013602680be818316dc060c32101830a0432940af80be02be0cf80af878e02be19d80898606102a041c48901070c8c041c44f0107038c05e405f86021e42026c0530cdd00ce2e480338a0e19ba013c093004f255c1414015802a009e4fd8027941622b200aca0b002b009c00aca13002b0054019c9ff0067020c019c4130067017c019c4890067195c019c6ad122d009e4fb8027804e00ce026803380662822026ca13009b0054026c9ff009b020c026c411009b1224026c04d011327dc044c5e7011302d4044c4b7011302bc044c41301130d94044c9f50113009c044c9e701130304044c2590113148c044c233011314ec04440c19426030600a80c193fe030604180c18822030601380c18826030606080cd90ae0336341891481831224060ca1301830134060c9f70183179c060c0b5018313a4060cd51018302bc060ccff01830054060ccc90183321c060c15d0183279c060cc35018327fc060c09901831ec4060c02701831b14060c05f0183020c060c41301831064060c41701831044060ca1501830304066c3df019b2d84066c349019b10ec066c52f019b0e64066c4f5019b2fc4066c389019b1cfc066cc97019b1f6c066c7cf019b0d94066c9f5019b148c066c4b7019b14ec066c537019b0224066c6e7019b327c066c7bd019b1f64066c53f019b2084066c74f019b12fc066c0d3019b064c066c18b019b281c066ce61019b1214066c83f019b13cc066c9df019b2094066c55d019b1a04066cc03019b131c066c853019b2284066cc0b019b2864066cc2b019b0d14066c2c5019b111c066c27d019b1264066c4a1019b324c066cd47019b1614066c7ed019b1edc066cd5f019b10dc066c97b019b0004066cb0f019b393456d4089897e022650a80898d4e022648180899202022643e80888183281c060c20101831ab4060c1d301830f64060c90501830504060c1330183050c060c3d3018309fc060c2a10183032c1b440b591d614ba057ca13015f009c057c015015f27fc057c083015f1044057c517142902262ae8089898e022650c8089858a2282041ca130107179c041c489010701342934081968e072a02fc5af14150136244804d802a01364ff804d90260136013804d942601361d6804d938a013650a804d882201363d5804d8c9a01361bc804d87720136505804d8bbe01362f3804d8b5e0136111804d8e8e0136094804d9292013643f804d94120136244804d93fe013650a804d88220136111804d8a1a0136244804d942a01364ff804d84460136456804d877201361db804d809a017e0e1805f837a017e2ae805f82b21fba026c489009b27fc026ca15009b1044026c44d009b04dc026c63f009b0cfc026c9e5009b0444026c04d00bf14ac02fc2a100bf11d410b404d806e157200ac9f7002b009c00aca0b002b0054019c8870067201c019c81100671a1c29140159c620056505801593ee005601380158d8a00565098015990e00560ae8015891200565048015865600565168015802a00ce47d8033874200ce1b2803393ea00ce026803399fe00ce04080338a4600ce5b08033897e00ce6f780338a7600ce29b8033885200ce58e803380be00ce08a803381f600ce0818033986a00ce0128033992e00ce29380338a5e00ce2098033827a00ce27a803387a600ce5f88033871200ce6148033888e00ce64980338f7e00ce0418033940e00ce6a88033850e00ce019808988ba02260398089836e02263ce80898166022605080898f9e02262ae8089980602265c5808996e2022640f8089806e02262638089981602261a48089984a022658c808995fa02263878089991e022620280898f720226388808988b6022622c80898a7e02265818089811202be50a80af96b602be3c480af8c6a02be27b80af8cea245a044ca0901130cac044c4890113149c044c52f011304f4044c0f30113281c044c48b01133544044c3d301133984044c103011333fc044c4850113103c044c5a90113146c044c3d90113331c044c27f01130f34044c7d501130a84044caf701130c04044c38501133934044c7f301131b8c044c465011311a4044c369011304cc12c4033942600ce5048033865600ce2448033802a00ce4fb8033804e00ce5058033874200ce1b2803393ea00ce29180338a7600ce02f8033822a00ce07d80338a4e00ce2978033827a00ce0798033810600ce5038033891600ce1e98033882600ce25f803383a200ce0d380338066022650a808996b602263a28089920202260968089920602262ae8089898e02264448089916a02262bd8b2c8067009c019c9f70067282c019ca1300672824019ca2d00670134019ccff00670054019c1d100670cac019c48900670e84019c365006727d4019c0810067017c019c0fb0067149c019c20f0067331c019cc87006723ec019cc3500670094019cc9700671b14019cb61006710a4019cb1d0067040c019c52f006704f4019c4f50067) (q (ReplayFast.packedGroup 6 0x20e1d68083819a020e34c80838bce020e7278083990e020e66380838776020e33780838fae020e57b808380a6020e5818083904a020e4fa80838226020e08c80838a16020a08cc4850233282408ccd7f0233044408cc33f02330ef408cc7fb1cc104364fb810d834a0436020810d93fe0436337810d80a6043605e810d8b12043633b810d913a0436291810d8c522a1206cca1301b3005406cca1101b30eb406cc48901b3203c06cc07b01b31ddc06cc1d101b3072c06cc0cd01b3013406cc69901b326cc06cc5e701b3158c06cc40901b3067c06cc3c701b319bc06cc0d9021b0cec086c10d023327d408cc1130233046419f410d80a60436019810d8a0a0436504810d817a0436088810d81c60436183833e81b30c0c06cc6e9140d02065098081802a02065088081875a02060e880818912020602680818d32020640780818bce02062b180818812020604080d993fa03664d380d993fe03660d280d98af202ce4fb80b3867602ce18180b38f52281a040c3c10103066c040ca1501032c4c4ff407b942601ee00a807b942201ee1d6807b8b9a01ee4fa807b809a01ee4fb807b89961572039ca1300e70054039ca1100e70eb4039c04d00e70d94039c82513e90136509804d802a0136508804d875a01364fd804d86ca01364fa804d93ee0136026807386ee01ce5038073899a1572026c081009b01cc026c07b009b0134059c69f016727dc059ca1301670054059ca1101670eb4059c9fb01670d94059c9f501671224059c4090167158c059c10d01670cec059c1d301670c8c059c0b301b30f4c06cc4150a4d02ce09880b391121572040c3790103282c040c08101672804059c48901670134059c69f01670964059c22d016727dc059ca1301670054059ca1101670eb4059c1d10167069c059c40901670f0c059c1dd0167194c059c80f0167158c059c9fb016733fc059c933016730d4059c7770167072c059c365016727d4059cc030167321c059c5e701671fac059ca0701673544059c30301672c04059c0b301b30cec06cc0d90233105429340d98206036634f80d9823a0366444855c81672844059c3ad01671024059c1dd0167327c059cb61016727f4059c6c5016710a4059c5630167203c059c30301670d9c059c43b01671ce4059c73f0167325c059c7bd0167040c059c15d0167000c059c1a50167010c059c9ff0167331c059c3fb016723ec059c7c501670e04059cc2901671f3c059cc0b0167111c059c3bb0167324c059caf701671f64059c7b7016714fc059c7d701672084059cb03016702cc06cc3ad0a4d02ce20980b3879602ce3bf80b388be02ce48c80b3942a02ce42a80b3908a02ce27980b3902202ce730846c81030134040c69b14150136505804d93ee0136509804d802a0136508804d875a01364fd804d86ca01364fa804d9c9e0136244804d990e0136066804d86f20136204804d8ac601362f3804d81b201360268081810202ce03d80b380e602ce05981199602046619d8119971604663d881199652046608c812199fe0486090813783a604de2bc813793f604de0798137820604de08a8137986a04de60181378e7204de39f8137992e04de1d68137890a04de0ae813793fe04de663813791f604de33781378fb604de61481378a0e04de3e78137888e04de50481379afe04de64981378f7e04de3ec81378a7e04de088813787a604de27a8137877a04de0978137878e04de5f881379a6a04de64f8137981604de3f581379a8e04de3db8137877604de50381379aa204de3f081378fae04de57b8137960604de3fd8e60824306dc090412d951e0cfa090ca1102430eb4090c379024327d4090c121025b141c096c64b025b19bc096c527025b21f41984121942204861d68121881204864fd812193ea048650481218aba048601b8121899a04860a88121940e048602d8121826204864f1812182220cfa08cc081023301ec08cc4890233284c08cc0150233284408cc3ad023327ec08cc3790233158c08cc07302330cec08cc04d0233028408cc9f70233102408cc365023327d408cc5af0233092408cc24f0233043408cc119024318944ff4119917e1da2088c393147504360db810d8c561572040ca1301030054040ca1101030eb4040c489010327ec040c0cd010327dc040c0d901030d94040c1cb01030744040c081021b0454086c105021b19bc086c0530105020650980818912020600a8081942202061d68081819a02062f38081822a02064fa8081820a0206337808180a6020605e8081808202062c38081940e0206266855c809b0364026ca13009b0054026ca11009b0eb4026c489009b27ec026c0cd009b0de4026c5e7009b158c026c365009b27d4026c081009b01ec026c073009b0cec026c10d009b074c026c115009b0eb4026c105009b0134293410d9426043600a810d942204361d6810d93f604361b2810d93ea0436244810d819a04361bc810d8ac604362f3810d81b20436086811187be0446040811180e6044603d8111867604462048111836e04460ee81118aba044601b811182a2044602d8111826204462bc8111836204460da8111847e04461eb8a7e81030eb4040410d81b20436509810d891204364fd810d802a0436508810d875a0436066810d86f204362b1810d881204361b2810d93ea0436040810d8912) (ReplayFast.packedGroup 6 0x276214809d9652027639c809d98520276223809d992602763db809d8fae0276581809d97e20276605809d984a027657e809d991e02763d9809d8faa027657b809d9a8a0276012809d992e02763de809d8fb2027629f809d82ba02763ed809d8f9e02766a4809d8fc2027613f809d80020276141809d9442027604e8b1e85a30dc448e42cb94620742164c2a3059319640eb42c18f9a0b062808346856b233c4ff42a3875a284a14ecaf715950a6e505829b8546228a14cc2d705330b6c4af429793e60a5e1d9829793fa0a5e14289fa851f14142c9428b93de248a140c639135109fe6a4835a84d72b344fe405f86d6017a12fc6910695091e10f83dc84530b94291412385ea148a07fc6b30a610236509808d811a03fe07f81238906048e50881239416048e1288123810a048e09182298452091e123872c8453284c114c08d045303fc114c48304532844114ca0b1159048e5098123811a048e07f81238906048e50881239416048e4fd88ac81ff16bc50540f1899603c601c89f4811b282c046ca13011b0234078c01501e3027c078ca1301e3179c293408d94160236509808d811a03c641384b2811b282c046c123011b284c046c0f1011b27f4046c0ff011b0054046c08d04531574114c523045308a41bc424781f627ea114c9fb045300dc114c13d045323ac114c413045305b4114c1b504531a7c114c18d045312cc114c3b504531ebc114c229048f0454123c151048f191c123c399048f2824123c7c7048f1904123c897048f0654123c655048f13ec123c4bd048f2864123c62d156d08a63d782298d3e08a60b68229930e08a63378229832a08a63af82298f8208a63408229914208a644b8229920208a62888780836b27ec0dac14d036b053c0dac0f70c8d048e50581239426048e00a8123813e235a07fc5af141503c650580f1915a0236505808d9426023604680f184fe03c604f801481670e7c469408d94160236123808d811a02ce39b84b2811b0054046ca13011b027c046c9fd011b2844046c229011b0234059c24701670054059ca130167235c059c55d0167148c059c8eb016704f4059c16d016702cc078c4b301e30de4078c69b01e31744078c3b501e31ebc078c7b501e3203c078c9ff01e303c407fc39901ff282407fc7c701ff192c07fc64101ff240407fc50313a103c605d80f193f603c61bc80f193ee03c611c80f18a4603c64fe80f18c8e03c609180f1829e03c60a880f1810e03c629c80f1849e03c608a80f1869e03c605480f1924e2252059ca11016708a4059c9fb01670634059c0ff016703c40da408d848e023604680b38d2e0ab2046c015011b284c046c09f011b282c046ca11011b0704046ca07011b08a4046c5d9011b091c046ca13011b1a84046c9c9011b27fc046c417011b1064046c8d7011b1fa4046c8eb011b27f4046c9ff011b087c046c3c7011b0f24046c015011b0704046ca07011b02cc046c303011b1574046c555011b023412fc1ad04bf021c12fc9f504bf086c12fc1f904bf00e412fc05904bf0cfc12fc0f704bf09ac12fc75904bf171c0bb4247848e282a124c1a91371091e00a82479426091e1238249813e09fa123c2470493284c124c8270965091e5058247848e09264fd8249942a092600a824994260926124825f84be0a0604f827f942609fe2f3852684bf27f412fca1104bf10cc12fca030db5092600a82499426092604f88d6848f0054123ca13048f2844123c9fd048f2854123c3c1048f0704123ca07048f027c2ec423f8a8e2cf2119c41b04670b8c17842298b5e282a07fc9fb01ff0db407fc23901fd089e44484a6842f104c524421593fa08564fb82158a8208562af821582f61bf2091c8770247048c51941e996c207a64fb81e98f6607a638881e9994207a620281e98d8a07a657d870e81372d8404dc9f701371ec404dc09b03d310a40f4caf306bd07761b1870c80f301e42a741db8a9e19420ecc11d03b3001c2fb41c381f22a320e0c9d313ed06fe3d981bf8e2206fe65081bf880a06fe36181be836b08e40dac379029906be50a81af8d6206be359854a830f28540c3c3c10be105f644b8a1082ef014c0bbc1770cdd05ae54280be82d315644fe416389de27f20afc1af13fd043e407810f821e101a0acc0c102b321ec33a4149806e15720a3c7fb0b1d051656d858e828322dc2c741378dc6163a090c7fd0b1d0466021801e821b30a421240d997e20e22041cd4701071f5c041c7d50107357c041cb0301072bdc041c0010107350c5614081864601ee2078526802b00541bc4073833e28da00ac015141501364ff804d8336013610f8420802b013400ac7a1002b122400aca13002b0054039ca1100e70eb4039c0cd00e70134039c69900e726cc039c80f00e7179c039c40900e7158c039c07300f7300403dcc8700f7057403dc1cb00f7074403dc77700f701ec040cc3501030204041ccff010727dc041cb6101070364041c9fd0107327c041c6c501071b0c041c42901070ffc041c73f0107325c041c7bd01071174041c7cf010722c4041ca0701073544041c30301072c04041c10d01070d24041c33b010710ec041cbf10107302c041cc2b0107111c041cc9301071edc041c45b010714fc041c8210107020c08cc5e70af1020e64f8083986a020e24480839426020e00a80839422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x334002c6d3000b1284002c5d9000b1a8c002c3c3000b19bc002c6fb000b1bbc002c541000b14dc002c53b000b1574002c195000b0234002c8b5000b0954002c465000b27ec002c767000b0c04002c31d000b251c002c687000b0f34002c00509231dc4493431d863a0d02232c9fd08cb27fc232c2f908cb0054232c2e508cb11ac232c23108cb284c232ca1108cb00fc232c4a108cb1aa4232c6ef08cb14ec232c53708cb1504232ca0b08cb0eb4232c0cd08cb1a8c232c66f08cb1b4c232c46108cb18dc232c62908cb18d4232c4ed08cb251c232c01508cb27fc232cad508cb1344232c7a108cb2cd41e64459930a24b21e6c7c107990b9617c82e594220b9611882e594260b9600a82e593fe0b9623282e590260b9604682e594020b9624c82e593f60b961728459940e116622c84918c0e1572172c2e513f511de0b3845080f30ca403c4465802a11964fe846593fe119601f84658d521b4a231c6a90da50be600a82f993fa0be64ff82f98d520be601f82f98da60be604682f984620be640982f9807e0be650582f985f2118e2308463941a118e4fd88ac88c30334230c6a30ced0bfe55c8a1285f30be417fc9ff05ff144417fca0b112d0be64fe82f9807e0be64ff82f9802a0be649d82f98d521b4a118c46b0463282c118ca1304630054118c9fd046327fc118c6a90463120c118c47f04632844118ca1504631194118c3b3046308c417cc48305f3284417cc9ff05f327f417cc47f05f3285417cc74505f321d417cc2f905ff242438d42f993360be634389f68463120c118ca1104631e9c118c23105f30c8423042e593ee0b9626a855c807f005401fc5c7007f27fc01fc9fd007f005401fca0b007f124401fc03f05cb0214172c66105cb19ac172c46305cb2984172c68105cb12f4172ca1305cb23c4568403f93fa00fe248803f802a00fe4fd803f807e0b9633f82e589760b9642a82e5967a0b9650482e58ba60b9650d82e5940e13a201fca11007f005401fc9f7007f045401fc523007f12ec01fc55d007f215401fc857007f0b9401fc32d007f2cf401fc2e9007f284c01fca09007f1a1c01fc34f007f205401fc3ad007f113c01fc8cb007f04f401fc5d3007f27d401fca1b007f01dc01fc477007f281c01fca27007f075c01fc0e3007f00fc17cc06305f30cec17cc9350ac50a5e17c829785fe0a5a1cacd45072912863948a5688b3095c22cc4590bb1124e3078492893306342dc4109942a04262db8108892729444fd4491802a124650584918f9612463e38491940e124650484918b8e12462e98491943627ea244c32b0bc9022e2e3808b8ba6022e4fd808b93ea022e1bb8b14809b022c02643b387662842160c69d05810fce1ec853c852327d4148c9fb0523281c148c03509b508ee50a823b93fa08ee4ff823b8e8a08ea139ca0904e727d4139c27307e50396072874882b305642db40af86d602ba07fc291142901a616b80fe804f01a4013448590a625b2026c06b0099013e0278014810302045094111863e044223cc8b113f511de31089f888eb1a2c5084473892627ea238c3d9134d0b8e1718a0082ef23ac0bb446f902626f2236c8dd002911ae0468a0088cf10a458e446593fa119600a84658d521196485846595a2284a231c52d1401118644b8461942611861a0846188fe042222fc61102a111661e185ce88af1b0c22bc4f513f50a2639c828985120362216c22d085b1cbc12c4425822a1096080842593ea1096282842591da164a20dca2b13f507de0fb86d2882b27fc20ac4b5082b066c10c4283850610565658a04809f014c027c04f0bd50fee3ac833a83b719940edc32b03b50e8650083a184aa0e861d0825a837f0d640dfc577037d0fa650383e99aa2051a1f2c03707cb224c4fd43618f1a0d8623c836188de0d8219cc3390aa10f7e50983df86460f7e0eb83df864a2c821eec03707bb0de41eec61702990f6634d8a0a87ab03cc1eac19d03a90f464fc83d1903221521e7c9f9079f142c28c43cd8f1621721d9c93d0d150e96196852e83031bec0c0c18110e90e861d083a594d6284a1d0c3a1074b204c1d2ca4f074b28541d2ca11074b255424743a194260e8621f83a188820e8650583a187420e921d8ca09076335fc25543a593f20e9642a83a58cbe0e9650383a58f2a20121d0c9fd0743087c1d0c9f90743284c1d0ca4f0743282c1d0c483074308b41d0c3a1074b28441d2ca15074b0b6c1d2c839074b254c1d2c5b50747245440643a193f20e8650a83a193fe0e8640583a1902a0e8650583a18ed60e861ed83a187420e8e46f83a38a222aaa1d0ca0b0743284445043979a8e0e5e69f83979abe14821cacd5d072b356c1caca631a7d0e26196838990320e264ec844c870f205432f438194220e0649a838193d60cfa1bdc94106f7227c4fa4371863e11521b6c32d06db104c293436993fa0da610f80dc80f7284c03dc47f00f507be1cc898081ff27fc07fc1ef01ff1dec07f436793fe0d9e1b385b481ff1dac07f436783de0d9e3bd83678ace03fa1b2c6f302990d8e02181f486bf0c9419d435b93f20d6e19e835b9016257a1a5c6db14210d1e0d381d286630cec198ca05066306a44b7432394260c8e536852e860f1f1c51742f189aa268a176c1830b210a2e2728a1285030a04145415b82b627fa171c6970a79) (ReplayFast.packedGroup 6 0x6c61a481b1836206ce50481b39afe06ce4d581b3873206ce50d81b3872606ce28281b3892e06ce24f81b388ae06ce5c581b38b0a06ce5f881b3963206ce22281b3883a06ce60581b3888606ce2e181b3992206ce64a81b38f6606ce3dc81b38faa06ce3eb81b386ba06ce57b81b383660936079824d87a609361de83e88367284c0d9c9ab03670e4c0d9c39903670f0c0d9c9fb036700540d9c6a9036705440d9c12d036729dc0d9c05b03671d140d9c1d7036728540d9c0810ee106c659e81b1941606c63e38854804327dc010c9fb004312ec010c78700430f84010c9f500430404010c0210363075c0d8c0630363282c0d8c7cb036304b40d8ca0903632cf442a412d93f604b6509812d935604b61cc812d872604b649a812c802f005400bca13002f27dc00bc09f002f284400bc55d002f02c400bc9fb002f00dc00bc005002f014c00bc5d9002f101c00bc409002f281c00bc373002f1e1c00bc3e1002f27d400bc101002f008400bc0170363075c0d8c0a50363018c0d8c043036306c40d9c935036706cc126c277049b09d4126c393135502c600a80b1800a02c650980b1813e02c60aa80b1838202c650380b1816217620aac8eb02ab29ec4dd40b1941602c64ff80b1809e02c601f80b1878602c605881558cee055631b81558eaa24ba058c9ff01630054058c55d01630234058c69f01631814058c5cf04b1013e2ae804f93fa013e4ff804f802a013e354804f807e013e509804f88d6013e04f804f8466013e504804f8da6013e02780b1885e08c2027c04f016327ec058c9fd016327fc058c46b016327dc058c4cb016327d4058c01501630704058ca07016303c4058c6a90163042c058c0050163014c058c0770163005c058c26901630084058ca130163027c058c23301632824058ca11016310bc058c5d90163075c058c3c30163010c058c0b102ab28540aac74502ab1bbc0aac6f902ab151c0aacb3d10a902c60408958809f11ac027c0fb009f0634027c55d07b90016002804f9426013e01f804f802a013e4fe804f809e02c6058815588d6055604f8155838a05562ae81558f4205564fd815582aa0936297824d849a0f720aac01502ab27dc0aaca1302ab27fc0aac46b02ab1aa40aac07702ab27d40aac6d302ab1e840aac9fb02ab15740aac3e502ab07140aac0b102ab23ac0aac2e502ab28240aac39f02ab0e4c0aac39902ab02140aac66f02ab282c0aac98502ab1a7c0aac65702ab055417cc62b05f308b417cca7705f3284417cc95b05f324ec4ca42e5847e0b963e38a0a847f27dc11fc523047f12ec11fc23f10a908ce00a823393ee08ce4fe8233942608ce4ff82338d5208ce195823385fe08ce1cf8233864608ce2418233942a08ce5088233876608ce3a2823392aa08ce43a82338cfe08ce29b88ee84630054118c93d02eb0ba4544404f9426013e01f804f802a013e4fe804f93fe013e04f804f8462013e4fd804f8466013e0278175941605d61958175941205d64fd8175819a05d634c81758cf605d63ff81758c5e24ba027c9fb009f0054027ca13009f27dc027c09f009f08cc027c52f009f23ac027c1c1009f281c027c523009f12ec027c555009f224c027c547009f27d4027ca0b009f17ac027c04f02eb0bfc0bac17505cb005c172ca0905cb09b4172cb3d125508ce53a8233941622f2118c015046327f4118c9ff046300fc118c005046311ac118c9f704631aa4118ca130463027c118c6d3046308c4119ca1104671574119c93d0467148c119c557046705b4119c687046708cc172c2e505f3021417cc24d05f303ec1ee42e594260b964c282e585ca0ba642a82e985d2215a172c52f05cb23ac172c9ff05cb065c172ca0b05cb1f04172c8b505cb1c8c172c67b05cb08b432b4233942608ce1968233865608ce5048233910e282a118c015046327f4118c9ff046300fc118c46b04631aa4118ca130463027c118c6d30463148c118c4bb046308c4119c32d04670cac119c2e5046708cc17cc48914150b9650982e589060b960668a0a846327f4118c9ff04630054118c46b046327dc118c6a90463284c118c09f0463120c118c5230463151c118c4bb046300fc118c6d30463232c118c8eb046308c4172c2ff05cb2824172ca0b05cb1f1c172cb3d046508c600a823193fa08c64ff8231807e08c62358231942608c62418231919608c64758231889e08c609e82318d5208c604f8231847208c62ae82318da608c604682318cde08c633882318d3e08c630982318c6e08c612c823194fa08c6116823183b208c637d8231878608c64bb8231881208c653c8231926a08c602d81d68187014c061c0c50187030c118c32b0981001617c8005942200165058005846200165098005807e001600a800593fa00164ff80058d520016172800588d600161d6800588c2001606680058c6a00163148005800a0c76503831d89420c76351831d8cde0c764fb831d8da60c7655a831d811a0c7610a831d8a460c7612a831d8a6e0c761f0831d80a60c764ff831d966a0c7622c831d802a0c76195831d94120c76281831d92860c763c5831d928e1c1a002c9f7000b27fc002c2e5000b27f4002c03f000b284c002c231000b282c002c2f9000b2844002c015000b1aa4002c3ad000b1184002c637000b18a4002c62f000b18d4002c46b000b)) (q (ReplayFast.packedGroup 6 0x644095c9f502572acc095c83302570a04095c0dd02572854095c12b03672004288412b942604ae4f1812b942204ae4ff812b946a04ae0cd812b834604ae2d4812b882204ae4fe812b902604ae226812b891e04ae1c9812b829204ae286812b867e04ae095852a81bb1da406ec5d101bb196406ec2ad01bb27fc06ec0dd043106465088191941606462748191940e064650981918f8e0646504819193c6064608a8191806a06460c881b38ba206ce15681b393fe06ce4fe81b381ba06ce22681b384a614aa0c8ca0b03231f1c0c8ca09032328440c8c4e90323281c0c8c263032300d40c8ca130323278c0c8c115032328540c8c379032314ac0c8c2a703230a940c8c891032304d40c8c1910367204c0d9c3b9036728a40d9c1b303ab191c0eac33f03ab27f40eac33103ab016c0eac05903ab11c453241918396064603d8a0482d328440b4ca0b1159055650581558116055646a815582aa05a625e81699422225a0aac08b02ab09440aac24502ab00540aac9f902ab23a40aaca0902ab23540aaca1102ab199c0aac8eb02ab284c0aac11502ab178c0aac15502d3072c0b4c1d502d30ee40b4c8ad02d319640b4c91b02d3225c0b4c9fb02d328540b4c5d702d3154c0b4c14902d316640b4c04302d30cec0b4c35102d321540b4c81502d322cc2914155802a05562f1815591d605565098155900a055619681558892055631d81558a5e05562478155904e05563da8155877205560de875281170944045c08b02ab199c0aac08d02ab23ac0aac80502ab0cb4465408b9426022e027808b84a2022e122808b8d3e022e045815582d205560c88155813e05520d9ca150367284c0d9c40d086105562ae81558b8e05564fd8155806e05562e9815593ea05562df81558baa0556046815593f2055650581559426055608a8155836605560aa8233942a08ce1568233969e08ce4fe82338d7e08ce503823382a208ce3238233860e08ce2ce8231873228220d9c5bf036717540d9c0090367205c0d9c4bd03672d3c0d9c4b7105505562ae81558b8e05564fd8155806e05562e9815593ea055608a8154836313a4416415593f605560468155942605565018155865e0556204815582a20556504815589d205562d48155940e05564ff815584c60556238815593fa05560aa864683231a7c0c8c04f0323022c0c8c169032302340c8ca13032304540c8c251032320bc0c8c54d03230a8c0c8c0a9032300b40c8c76903230cbc0c8c82d032319640c8ca09032313a40c8ca150323281c0c8c30103230cec0c8c31f00f505a60468169942605a608a816987c605a60b48191905e06463b48191865e064645f81918cb20646504819193fe06462d48a1482d3148c0b4c55d02d305b40b4c3ed02d30f8c0b4c08d02d327e40b4ca0b02d304540b4c5c702d3174c0b4c5d502d316fc0b4c9fb02d327d40b4c03702d305440b4c169032328540c8c84b032312cc0c8c1970323082c0c8c73b03231f040c8c5b1032328640c8c1910ce505a62918169878605a6046816993ee05a65098169878205a64fe8169897605a62a38169879e05a650481698b5205a64ff816982d206c64278a8282ab0e641aa408b9416022e027808b84a2022e122808b8d3e022e0458155811a05564fc81559426055608a81558ed20556340815594c205561bc8155862205563c281558a1605565048155836205562df81559096055650a8155813e05560aa840a8363284c0d8c82f03630a8c0d8c6590363102c0d8ca1502ab22fc0aac5a913fd022e509808b822a022e3e5808b940e022e04581558f8e05563b48155905e055650481558cb205561518155942a05562d4815593fe05562388155917e05564fe81558816055640b8155833a0b42058c2bf14dd013e0c6804f93f6013e306855c807f08ac01fc2230009005e00b803f811a280200bca13002f27f400bc015002f120c00bc47f002f285400bc3b3002f005c01fc4bb09e5005e00b803f93fa00fe567803f941600fe1188914802f27f400bc085002f2b3c00bc47f002f282c00bc683002f104c00bc231002f005c00a4021942a00864fe80218dde008629b80218d0e0086279802185e600862898021922a0086175885e802f1f1c00bc489002f282400bc39f0a4900164fe8005802a00164ff80058d52001601f800594260016002801788d6005e04f80178da6005e00b8021810a00862418021846600865058021942200865048021910e00863d28230802f02c400bc015002f27f400bc9ff002f11ac00bc01700431aa4010c03f00431b4c010c93d00432a24010c93b00430014010ca130043027c010c04f00430554010c08d0043008440040b193fa02c64ff80b1802a02c600b80b18d5202c601f80b18da625ea010c9ff004320ec010c23700431a7c010c22d04b1005e4fe801793fe005e0028017802a005e509801793ee005e04f8017809e005e046801799fe005e6638017993e005e5b080178d8a005e23380178512005e61a80178e7e005e47d80179852005e22380179932005e3de80178fb2005e29f80179036005e3e280178f9e005e02980179cc2005e50880179c9e005e2ae80178162005e4fd80179806005e01b80178a46005e25d80178a8e005e00b8021804206c650381b19aa206c61bb81b18ece06c641081b18ac606c618181b19602) (q (ReplayFast.packedGroup 6 0x28140aac9610591037603380dd88a2037650480dd82e6166a045c04f011727ec456407f809e01fe4fd807f854601fe4568a1080bb28144a0404f9426013e505804f831a013e009804f84a2013e027805d80fe017602e808b8116037603380dd941203762cd80dd811a27e2045c05d0117282c045c18d0117004c045c25101170914045c08b01bb166c06eca0901bb0a8c06ec5df01bb281c06ec81301bb0c6c06ec8a101bb03740aac63b02ab0cb442a40dd8d3e037633780dd82e203762ca80dd820a037628280dd837a1e3a045c08d13f1017602e808b811a27e202ec69f00bb091402ec01300bb063402ec08b00bb037402eca0b00bb1a7c02ec76900bb238c02ec18d00bb004c02ec89700bb187402ec34d00bb0edc02ec15500bb27fc02ec32700bb052402ec50500bb01744fa4155904e05563f18155848a05564fe8155902605561d68155876e05560cd8155867e0556326849a81bb282c06ec67701bb298406ec8a101bb20ec06ec63301bb27fc06ec41101bb027c06eca1501bb005406ec0dd02ab04144fc408b831a022e009808b84a2022e34f808b811a022e4fc808b9416022e3b4808b876a022e2ae808b8256022e291808b8cde022e340808b94c2022e0b6808b89f2022e280808b9142022e41d808b8f121e0203fc04f00ff284c03fc07f0117022c0aac08d13f1022e508808b8546022e128808b848a022e127808b8dda022e413808b93fa022e1da808b811604ae475812b874a2152045c25101172844045ca0b01170634045c01301171a7c045c66f01171d5c045c681011713e4045c50101170d2c045ca150117148c045c55d011705b43c4407f809e01fe128807f942201fe151807f8572149a027ca0b009f0944027c245009f1a7c027c7c7009f1f2c027ca09009f281c027c04f00ff284403fc88d00ff284403fca1300ff278c03fc2a300ff203c03fc06700ff176403fc76900ff0c0c03fc82700ff1ed403fc7e300ff27f403fc08700ff191c03fc07303f1013e505804f8f96013e503804f8f8e013e504804f9426013e0c6804f8026013e128804f848a013e127804f8d3e013e046804f93f2013e3b4804f93c6013e027807f93ea01fe01a807f820201fe02e807f80ce01fe48d807f914201fe44b807f8cde01fe2ca807f837a1db2033c5a714250176080805d904e01763f1805d93fa0176323852a809f27e4027c505009f19bc48d4023825e0a92009c25100270914009c69f00270454009c04f0027284c009c08b00272844009c1550027282c009c12b0027171c009c5d3002727ec009c9f50027064c009c18b002705a4009c4e90027281c009c05d00271904009c7c700272824009c263002712cc009c01300472004011ca0b00471904011c7d3004719cc011c5c7004727ec011c5d3004727d4011ca07004700d4011c5d500470454011c4bd00471444011c6bf00470024011c52b00470a94011c647004704d4011c9fd00470cfc011c8271611004e4fa8013940e004e3e380139412004e13180138fa6004e4fd8013806a004e509801386ea004e1cc801384ce004e0768013962a004e0a880139122004e15280138a66004e32d80138046004e41380138f6a004e5148013906e004e009806780ce01fe50b807f93fa01fe19d807f8b3201fe03f836280bb171c02ec9fb00bb174c02ec9f500bb284402ec4e900bb281c02ec03500bb16fc02ec5d500bb284c02ec11500bb014c02ec1d500bb1da402ec50b00bb06cc02eca0900bb1f4c02ec37900bb098c02eca6100bb187c02ec15100bb007402ec4bd00bb0174119c009046708cc11bc399046f027c42642338c8e08ce19f823393fa08ce41389e483ab02344fc41b380a606ce2e381b393f606ce2e981b393ea06ce50881b389d206ce50381b3806a06ce50981b3822a06ce28581b3941206ce2f081b384c606ce1c981b3873206ce50581b38d7e06ce308852a82d3013c0b4c12b02d305540b4ca1302d31a7c0b4c16903670cb40d9ca0b036719040d9c489100905a60958169811605a6127816982d206ce04689f882d3014c0b4c5c702d327ec0b4c5d302d327d40b4ca1102d313a40b4ca0702d300d40b4c32d02d3284c0b4c11502d3142c0b4c76d02d328240b4c0ab02d30c7c0b4c26302d31d640b4c33b02d3171c0b4c9fb02d3174c0b4c9f502d3281c0b4c03502d321540b4c7d302d322441bc412b811604ae0aa812b942604ae027812b84a204ae122812b8d3e04ae0b4812b93f604ae09581b3865a06ce0d981d58fa621520d9ca11036713a40d9ca070367282c0d9c015036727e40d9c32d036704540d9c14903670c1c0d9ca0903670c7c0d9c1b303ab29cc0eaca9d03ab27d40eaca0503ab098c0eac8910d7d06ce00a880482570054095c9f902571da4095c12b03671f4c0d9c681036729840d9c31103670acc0d9c7850367215c0d9c21103670b3c0d9c523036715740d9c16d0b6104ae508812b941604ae274812b940e04ae0b4812b93f604ae00a812b93f204ae509812b822a04ae09581b38d0206ce53081b386f206ce18881b38f0a06ce02981b394e606ce28581b393ea06ce50481b3806a06ce13181b393c606ce2958191827e1842095ca110257282c095c4e90257281c095c015025727e4095c169025727ec095ca1302570454095c7c702572824095c9e30257) (ReplayFast.packedGroup 6 0x2fe02080bf811e02fe32880bf82d202fe11680bf816602fa054c4af1109025624188ca808327fc020c041012b005404ac483012b023404ac255012b027c04ac0cd012b14bc04ac1730835010600a8041805e01062418041811a010612a80418d3e010624c80418b8e0106020809593fe025604f8095819a02563aa8095930e025631b892e8083120c020c041012b23ac4654041890601060b48041805e01060468041837a010602080958932025612a8095845a02563748095940e025605f808f8906113a020c483008305a4020c207089d00be1d6802f812a00be046802f93f600be24c802f890600be0de802f942a00be0b4802f84aa00be34f802f845a00be00a802f819a00be297802f8a4e00be209802f840e00be071802f883a00be054802f940e00be180802f860600be19d802f811e00be020802f805600be01780c5859203162ee80c592fa03164fa80c58b9603161b380c5806a031609980c5846e07ca054c52f01530334054c9ff01531074054c5270153104c054c0cb015302a4062c08f018b1c7c062c62f0189030e32380c2818b1a7c062cb4f1145030e0778380815327fc054c0a90187247c061cb4301872d4c2fe4095811a02564fd8095893202562418095837a025650a809584aa025634f8095802a0256062809593fe02560708095883202561d68095819a025604a80c3940e030e1f680c393ea030e06580c380e2030e06181b18442114a065c0cb036102562418095875a0256046809593f602560668095818a02560b4809593fe025607080958402025620c809584aa025634f8095860202561818095812a0cea05fc015017f0fb405fc0bf13e9025604a82938ee20a4e08281d682e30d240b8cb1902e310dc0b8cb8b02e325f400740e18906113a062c483018b05a4062c015018b0314070c00501c30824070c09f0a4d031604680c593f6031624c80c58906031612a80c5837a031650a80c582d2031611680c5843e03161f980c58846031621780c5940e031618080c5817e031647580c591d203164d680c59412031614980c580a2031616180c587d6031205fca15017f0c0405fc413017f1a7c05fc015017f02fc070c5bf01c31754070c5b701c31a54070c68101c31dcc070c433110902fe34f80bf82e202fe33780bf818a02fe05f80e18a1603862c480e180e2038650480e18fba03860708a3e885f0234217c255085f1a7c217c42f086310c4221c75508a510c62098431802a10c6471843191aa10c65a18868885f0234217c255085f1a7c217c015085f16fc217cb43085f187422944238906113a210c9fb08430454210c5bf08431754210c151084316dc210c6470843192c5ab441d8d3e107600a841d80a61076236841d82ee1076110841d941210762ea841d8b6e10763e3868087e702341f9c01507e727d41f9c25507e70fb41f9c8eb11950fb62e983ed8d3e0fb60b883ed92fa02fa1cdc34d0735007e19d801f80e2007e006801e879b1f1c1e643eb81c201c21f1ca0907c71f1c1f1c81910a90f863e383e18a8e0f8629b83cd967a21520edc9f903b701c40ed43b792d60ede3ef86fa876b08b41dac22b076b15d41dac96b0fbd0e764fb839d89760e762a3835a86f70e4c22a4185888e061655d842281ff061407fca1501ff148c07fc55d01ff082c07fc16d01ff065407fc0ff0a890dd6500837589020dd601f825886c714e41ce435d94020d761ec849486ab1d344fb431d845a1f92188c9530d090c16318830594621c22147c28f13f10be64ff82f9802a257a172c3f314010b4650082d184460b4623f8258859f108c167c8fb1849036e50980db8822036e23e845081af0c1406bc0db01ad0b264ff82c98d520b263a28550857f302c15fcc0d057f300c15fc6c316310ae62ff82b98d520faa159c7c30567206442a42ad92620cea13bc9ff04ef10845524275928e1fb2134c9e71411099e4fd826782a2099e01b855c84bb16ec3aa425391d6094e1918253865a2012128c6a9068d093e01b855c82d305a412e424d8eba138a122ca01048b063412c40af833a02be057833e846f04f411bc8eb046f0ddc11bc483046f1f4c11bc7cb046f1f1c11bca09046f0e7c11bc237048b25f4122c9f5048b098c122c02315ad08de32b823792322642119c03709250876046821d93f20876080821d93ea08761ec821d820a08764a5821d865a02d2109c3ad042727e4109c54d04270dec109c3a5042723ac109c3d9020907562d68a0a837b00fc12b40978726025e0d980978d3e025e1e18097873e025e1d6809794b6025e1cc809791d6025e4fd80978266025e0988097823a025e3238097867e025e02c809780b6025e0eb8097812e06f64fc81bd92fa06f64fa81bd940a06f632381bd93fa06f60de81d58d52075653b81d58e8a075650a807a837b27fc2bc4097800a025e3b88097812e06f620c81bd843a06f62e78212836727ec0d9c14d036725cc0a741698026095a0afc6070ab9037635a815e8117104c3d640138026282a03fc41906e1013e3da804f904e2a9a009c69f00271da4009c013009f02344fc401384a2004e03f80138116004e41680139422004e5098013809e004e4fd80138026037606e816982aa05a640189f482ab209c0aac9fd02ab0f1c0aac3c902ab22fc0aac9ff02ab10440aaca1502ab1f8c0aac7b502ab)))) (q (q (ReplayFast.packedGroup 6 0x1e2ae800787ca001e2f380078a5e001e293800793fa001e1bc8007827a001e0da80078482001e0c6800780de001e50a80078826001e291800782da001e503800780f2001e4fa8007898e001e2e9800780aa001e25b8007800e021e323808782a2021e04380a983760f9a043c4b7010d015600a80558ba601564fd805586f201564fe8055880201562048055860601561e38055810e015647c805594c2015635780558c9601563e08055841601565048055873201563238055867e01560a8805580aa02a65698648810f27f4043c3c7010f0054043c5d3010f27ec043c379010f001c043c647010f0cfc043c0f302a1001e00380878732021e16280879412021e3e380878c96021e1fb878880f3120c03cc01500f327dc03cc02f00f3038403cc01f00f327ec03cc06100f3157403cc3e500f3179c03cc52f00f3149c03cc9fd00f30de403cc13d00f306d403cc24100f301bc03cca1500f3104c03cc079010f021c054c56301531024054c3c701532b5c054c1510153191c054c00701530e64054ca0901531f1c054c87f0153192c054ca61015308a4054c8f10153277c054c3cd015321a4054c0030559021e03c80878906021e00a808793ee021e017808781c2021e00f808793f6021e03080878aba021e1f280878bce021e29780878a4e021e4fe808786f2021e09e8087836a021e1208087831a021e0378087942a021e2098087896e021e0388087810e02a61e480a9878e02a61f880a995ae02a615380a982a202a634080a990ae02a632380a991e202a64ef80a9845202a645080a9873202a643480a9941202a649880a9943a0f32043c079010f0054043c483010f102c043c301010f021c054c07701530404054c081015303740eb408793fa021e4ff8087833609da040c83b010324ec3694071884201c62df80718baa01c61cc80718bca187a037c37900df27f4037c08100df0d2c037c3c100df13a4037c40b00df281c037c30100df0c0c037c33b00df067c552406189060186030806f910a01be241806f80c201be34f806f806601be504806f80ce01be209806f811a01be1ba806f84b201be116806f8d2a245a030c09f0029014604f801480670054019c09f006700cc028c9fd00a3007c028c9f700a3120c028c09500a31574028c5e700a30f94028c52700a304f4028c1b506f100ce3e3823e803f0eb400fc1c1003f281c00fc483003f007c019c5d91159007e0e0801f940e007e00f803380f200ce2aa89f4803f22b400fc159003f120c00fc1b1003f02a400fc13d003f070400fca07003f27dc00fc033003f27f400fc005003f24c400fc051003f282400fc399003f224c00fc555003f12ec00fc9f5003f007c030c26300c3017c030c36b00c304bc030c1db00c30a94030c7d30b6901464fe80518f8e08fa00fc9f5003f098c00fc051003f120c00fc931003f0cfc00fc01f00c3158c1bc401f803e27d2019c483006706c4019c0a9006705cc019c159006704f4019c41300670384019c3c700670f24019c03300c30bfc030c39900c30cfc030c69900c30d34030c78300c31f04030c06100df0054037c9f700df148c037c55d00df1554037c85b00df0834037c9f500df2b54037c9ff00df24c4037c65100df06ac037c33b00df021c037c07100dd01863e0806185fe018634c80618786018600a806183820186503806193ee018642980618796018628980618a4601862ae80618aaa018610580618dce01864fa806195aa0186028806184c601864ff80619262018632880618356018619d806180c2086a019c1b100672824019c1bd00672044019c8a700672064019c3c900670f1c019c1590067120c019c1b1006702a4019c43900670054019c0e10067000c019c33b0067038c019c699006702cc019c033017b171c05ec9f5017b05dc05ec077017902ce1cd80b2837b28240dec7c710a902a629380a9891202a20d8c483036328540d8c1730363149c0d8c06703630cb40d8c887141105ce2418173838205ce5038173882205ce0028173878205ce2ec88ac82d723140fa4159890605660778159813e0052077c52f01df26ac077c32d01df221c50440e1890603861d680cc8197027c00a40c5940e031615080bf806e02fe07889fa81530cb442a4095890602562f3852e811f2214047c9110d2900be017808f8912023e1968854805f120c017c02f11950106450808a805f120c017c02f00830104047ca07011f0de4047c8ab011f0eb440740418082023e4fd808f86ee023e475808f811a023e24c808f805e023e241808f837a023e50a808f84aa023e34f808f82d2023e116808f93ee023e0478095843e02564fe8095952e02561d680958a4e02563b38095840e025610b809592020256481809591420256045809582b2025611a809580a605aa047c3ad011f0234047c041011f27ec047c377011f00bc047c483011f06f4047ca15011f05a4047c22d011f0054047c527011f1d9c047c40b011f104c047c4b7011f2644047c8f1011f21a44504041805e010624180418082023e047809588661fa2020c483119500be241802f82d200be116802f802a00be01780418082025610f8095812a02a604780a9886602a605480bf811a02fe24180bf84aa02fe34f80bf812a02fe01780bf837a02fe50a80bf91d602fe37480bf940e02fe18180bf8602) (q (ReplayFast.packedGroup 6 0x1260668049932a0126365883a80830214020c015008323ac020c9c10083238c020c8d510d100ce4fd80338aba0f72017c483005f01ac017c06d005f0eac2c3401b8b7e1d52003c379000f006c003c005000f001c017c9f7005f148c017c483005f00bc019c411006700cc020c06700830f845044033813e0052017c3ad005f007c017c041005f099c017c9fb005f0404017c061005f007c017c9fb005f00cc017c0e1005f00bc024c4830093001c024c01b00930014024c18d009327dc024c0410093099c024c93100931574024c52300930f84024ca0900930254024c3930093019c024c41300930124028c11500a3062c028c24100a30f94028c0d500a3034c028c3d300a327dc028c01500a31574028c9f500a3131c028ca1500a3114c028ca0700a3148c028c3e100a32824028c06700a3155c028c4bb00a305b4028c05f00a3014402cc85500b305d402cc68100b30d3c02cc2e100b31e2402cc33b00b3118c02cc4f700b31a2402cc63d0ce501461a9805193ea014650a805188a601465038051882601463e980518f820146028805980b201be341806f8f1201be1a2806f89ee01be13d806f8ce601be152806f831e218a02dc3c300b72554204405989e6016642980598efa09d2028c2c500a32864028c88500a31d3c0454049822a01264fb80498aba01262918049942a01262ab804982da012617e804986120126080804993ea01262638049858a01263c480498d02012644280498f8201264a286948083001c020c9f700830054020c02f00831574020c52300832854020c3e1008335fc020ca0900832114020c48700830484020cb6100831b14020c4290083006c020c00500830264020c349008310ec020c2890083007c020c9fb008300cc020c18d008330d4020c73f0083206c020ce310083327c020c3e500830184020cc0300830384020cdef00830354020c0d300830234020ccff0083120c020ce61008304cc020c049008324c4020c09500830e64020c3930083045c020c4f500830474020cbf10083302c020cc2b00830614020cc9900831ef4020c45d00831f3c020c04100a30bf4028c34d00a31aac028c4b900a304b4028c33f00a33094028c40900a301e4028c13500a32bf4028c4e900a3242c028cd3500a33254028ca0700a33544028ccc900a3207c028c7b700a3017c028c7d900a3208c028c7d700a30cec028c53f00a32c0c028c17100a309fc028cd4300a31c3c028cd7500a3356c028c40500a3150c028cd7100a33244028c7e700a31ecc028c7f700a31f54028cdf300a32bdc028c58100a30394028c7f903b90106003804193ee010600d8041800a010600f804193f601060198041805e01062ae80418a46010650a804187c20106504804189060106070804180c201061f28041848201060248041812a01061cc80418726010608e804182660106020805180a201663a28059921601663298059878620b2028c45300a3281c028ca0900a324c4028c05100b304b402cc33f00b3102402cc07900b3017c02cc33b00b3069402cc77103ad014602c805180b6014610d80518142075a020c01f0083001c020c9f70083006c020c00500830054020c55d0083148c020c3e100832824020c48300830f94020c04900830254020c06700831b74020c6d500830104028c82d00a3158c04b4049813e0052019c3ad00670054019c9f700671574019c3e50067007c019c08d00670dd4019ca1500670de4019c14f00670534019c0490067120c019c01b00670014019c259006700cc028ca0900a308b4028c00700a30254028c06700a30e64028c39300a30cfc028c13100a31024028c95500a313c4020401b800e006e4fb801b8aba006e1f2801b803e006e046801b8906006e00d805184b201460f6805186f2053a00dc007003700bc00dc4bb003727dc00dc5230037151c00dc051003701bc00dc0610037007c00dc4830037090400d406f890601be03780878a5e021e4d58087865a021e4438a0880df0e64037ca0900df2cf4443401b93ee006e291801b8dce006e378801b8a92006e25d801b8aba006e1f2801b93f6006e037801b869e006e194801b8a1e006e293801b8826006e09e801b8c8e006e00d808783f6021e1e08087942a021e27985128037079c00dc0790037102400dc5d90037101c00dc3810037050c00dca070037029400dc06300371e1c00d407989d201e61bc80798112281a037c01500df27dc037c55d00df0f94037c06f00f3079403cc37900f306ec133406f8bce01be00a806f93ee01be291806f8dce01be378806f8a9201be25d806f93f601be297806f8a4e01be209806f827a01be323806f83f601be1e0806f878e01be50a806f8a2601be19f806f89e601be1a6806f86f201be352806f884201be133806f8b6e01be324806f928e118a003c051000d015625e8055852a0542003c9fd000f0054003c9f7000f00bc003c523000f1574003c16d000f0f94003c061000f007c003c9fb000f0384003c483000f0de4003c5e7000f14bc003c527000f04f4003c1b5000f0904003c18d000f01bc003ca15000f001c02ac7cb00ab114c02acb5300ab13a402ac60b00ab2d0c02ac4d300ab0fdc02ac34d00ab16fc02ac78900ab0e0402ac8810461001e2418007802a001e4fb8007805e001e0708007803e001e4fd800780c2) (ReplayFast.packedGroup 6 0x3244028c7b900a31f5c028cb0300a30adc028caf700a31f54028c7b300a302dc36c4049942601265058049800e01265088049802a01260358049847201260378049810a01260268049807e012650a80498bce01264c28049803e012649e80499276012602880498d3e01260208049885a01261ed80568037005400dca130037282c00dc0070037284400dc04d003724ec00dc06f0037021400dc03f0037285400dc0170037017c00dc16900371a8c00dc9ff003708b400dc4b70037006c024c04900ef122430f404d80de0136042804d809a01de02f807793fe01de00a807780de01de5098077941601de04280778d4601de00b8077800e01de01f8077942a01de0be807780ee021e0438089897a02260048032810f282c043ca13010f001c043c015010f016441d4077810a01de0358077942601de00a8077822a01de0e2807790d61e7a038c9ff00e3284c038c01500e3105c038c09f0a4d0136038804d8482013634f804d94260136505804d800e013601f804d942a0136326804d802a013623a804d80b201360be804d80de0136042804d802e013603b804d80660136004804d8a52013602680878036021e09e841480ef01ac03bc01500ef045403bc13303ed01c65098071941601c60038071942201c600a807180d601c611c807186f201c636080718bce01c60378071810a01c63968071829e01c60928071813e01c61e9807181de01c609e852680df01ac037c0fb00df01ac037c18d00df282c037ca1300df001c037ca110e59015e0d78994802f01c400bca13002f11ac00bca0b002f23a400bca09002f0cac00bc483002f284400bc01700af01ac02bc08500af063402bc8eb00af08e402bc06f00af2c6c02bca0700af01dc02bc0fb00ad01de0358077831a01de01f8077942a01de5098077915e00ca038c1d500e301c403bc077010f204c043c0cd141501de03b80878636021e3268087861a021e00a808791d6021e5098087809a021e04f88da809b0054026c9fd009b284c026c4bd009b0d04026c6d3009b027c026c0dd009b1ac4026c52f009b27fc026c04d010f0ca4043c21f154901de5098077800e282a038ca1300e301c403bc007141501c601f8071942a01c6038807792aa01de1c88077902601de0668a0a80e311ac038ca1100e3284c038c007141501ae4fd806a80df284c037c00700df2844456403f802a00fe505803f942600fe037803f807e01c623f80718bce01c604f8526807f282c01fca13007f01bc01fc007007f284401fc47f007f005401fc411007f27fc01fc03f00e31a7c038c07100ef063403bc05900ef225c03bc51100ef022403bc01500ef00fc03bc69f00ef021c03bc5d300ef01dc4fa403f942600fe037803f88fe00fe01f8095811a0962043c071010f08e4043ca13010f1044043c9ff010f01bc043c47f010f01c4043c005010f00fc043c08d010f0914043c015010f282c043c007010f2844043c059010f1034043c897010f1444043c087011319dc044c09f0199021e4558087940e021e44b8087822a021e2df80878ba6021e29580878c3a021e323808791b2211a038ca0b00e3284c038c06f00e3001c038ca1100e327ec456406f811a2802030c19b0435007e509801f80c2007e508801f88d6007e00f8a0a80d7284c035c46b00d70184035ca1100d7007c5054061941622b202fc21f02d100ce019805f800e017e50888ac8083087c020c08d04b100ce0038033942200ce2f38033802a00ce4fd8033806601060c68041810a0106020805f80be01864fe80618976018623a80619026018649e8061930a01862938061882201860ba806189e60ac202fc9fb00bf00cc02fc52300bf157402fc16d00bf08e402fc05f00c31afc030c15100c31a7c030c9fb00c3001c030ca1100c30634030c08500c3204c030c0cd00c30054030c80100c3179c030c53300c30164030c13b00c3191c030c07100c30e64030ca0900c31f1c030c64b00c32204030c3f700c31e24030c1950cdd017e4fd805f8066017e0c6805f810a017e003805f9422017e11c805f8d3e017e2f3805f8a3a017e295805f8c8e017e02f80618732210a02fc0cb0a5d01064fd80418066010600380419422010611c8041831a010634f80418bce01064ff8041800a0106020805f80a2017e28e805f8bbe017e4eb805f93b6017e295805f940e017e325805f90ae017e323805f9412017e48d805f84c2017e1cc805f88da186a028c01500a32844028c05900a30214028c81300a314cc028c0cd00a32004028c83b00a31afc0384041800a010600a8041800e0106508804193f60106019804180b201062ae8041847201062918041831a010634f80418bce010602880418082017e02484b680831a7c020ca110083078c020ca09008327fc020c00500830054020c0590083179c020c31b00831474020c5df00831444020c04100bf277402fc37900bf281c02fc83b00bf20cc02fc46d00bf215c02fc0710f250166508805985fa016617d8059927614a2028c9ff00a30214028c3db00a305b4028ca1100a30054028c51100a314ac028c12700a3191c028c0ed00a3104c028c86900a31c7c028c30b00a323c4028c8d500a32024028c1ff00a3187c028c66d00a3097c028c84700a30624028c2cd00a3065c50c404993fe01260428049802a01264098049930a))) (q (ReplayFast.packedGroup 6 0x1361e9804d836e126a00bca13002f005c026ca0b009b29d4026ca11009b22b4026ca0b009b12cc026c017009b0b94026c47f009b2854026c72f009b27fc026c737009b27f4026c04d00df066c037c09f00df29d4037c99d00df0164037c03f00df0f64037c24b00df01bc038c59500e323ac038c91b00e3112c038c32d10a901be4fd806f941601be259806f802e01be172806f88fe01be50a806f8e6e01be4fe806f802601be53a806f942201be0a4806f80de01c62cf8071824a01c63f183d280df005c037ca7500df2844037c9fb00df282c037c0130e59013600b804d94ea0136508804d94160136009804d822a01362e3804d93f61cb200bc017009b171c026c9fb009b08e4026c115009b004c026c14d06f1005e1ec8017800e005e04f80179416005e00980178a7a005e3b48017807e005e2cd80179412005e00b804d93f601361bc804d809a01be4be806f93ea01be11c806f80ce01be3f1806f904e01be1b289fc809b246c0954017802e0136508804d941622b200bc007002f013400bc9fb002f282c00bc835002f005c037c5c700df166c037ca0900df200c037c9f500df027c037c6a100df1da4037c06f00e30554033406f809a01be4fd806f941601be04f806f956a01be503806f8bb222b2035c26300d70e64035c1130a3d0136026806b838e0872030c16513fd01460028051800e014605a805184a601461968051913a16c2026c013009b15741ee404b84720532024c62b009300dc024c47313e9004e34f8013802614f2020c1d300831144020c9bd0083069c020c2010e45006e002801a807f005c01fc9fb007f004c01fc0fb007f00fc020c14d06f100fe01b855c80670cb4019c4130899007e22a801f86e20d7a00bc379002f005c00fca110ec9005e00b8a0a80371f1c1e840178906005e00b801b915a006e151880e802f282c00bc0170037006c00fca111159006e003801b93fa006e241801b860e006e504801b873e006e00d801f865a232a00dc0050037001c00dc6a100371da400dc3070037282400dc39f003708b400dc65f0037215400dc85b0037227400dca0700371f4400dc211003727dc00dc8030037157400dc30300370c0400dc8050037136400dc9f50037130c00dc5910037060c00dc76f0037286400dc31f00371cac00dc7af00370cec00dc9ff003706b415a4017802e006e505801b942222b200bc007002f001400bc483002f282c00bc8b9002f1cd400bc733002f209c00bc389002f227400bc9f7002f157400bc805002f0bb43cd40158d520742005c0051711001e4fc800588d600165058005802e00160028007807e001e50a800793fa001e3a28007802a001e3548007807e001e50a80079426001e003800b9422002e4fe800b92aa002e4fb800b803e0082002ca13000b282c002c007000b2844002c06f000b0214002c03f000b2854002c017000b27f4002c955000b0054002c0050017002c00dc48f0037204c00dc5330037149c00dc13d0065002e2f38a12800b002c002cd51000b281c002c041000b001400dca0b003701bc00dc0850037006c0384041820601aa005ca130017282c005c007001728444554005999200160358005800a002e14383d2800b284c002ca0b000b001c002c03f000b005c002c9fd000b1e9c002c0050017287c005c06b00170abc005c0990017327c005c06f001730d4005ce61001738c4005ce4d0017002c0a0401f9422007e01f801f942a007e00a801f927a11d200dc5e71425002e509800b800e002e005801b803e300a005c0250017206c005c7c500170ffc005cc290017111c005cc9900171ef4005c7d90017002c00dc81f00371ec400dc03f0037285400dc9f700372d8400dc08d00371b1400dccff00370d2400dc53f003710ec00dcbf10037302c00dcc2500372bf400dcc9500371edc00dc7d700372c0c00dcd430037356c00dcdef0037006c020c84500830e5c020cb8b00832bdc020cb1900831f54020c70f00831ecc020c4051921006e00a801b807e006e50a801b8766006e2738a88802f01bc00bc085002f282c00bc03f002f398400bce31002f284c00bc007002f393400bc141002f285400bca11002f005c00dc06b0037005400dc2850037013400dc813003724ec00dc01b0083034c020c0d50083179c020c09b0083007c020c5330083149c020cc03008304f4020c55d008300cc020c115008303dc020c049008327fc020ccc900830264020c21f00830104025ca1f0097195c025c18b009712dc025c4e90097281c025cd510097012c028c05100c32e2c030c0a700c319dc030c63300c10146046805199fe014661a805187fe014639f8051903601466148051888e014664c80518fb601463e78051903e014608a805196c201464fb8051802e0146594805197e201466058051984a014657e805180a219ba02bc3ff00af1cfc02bcc2900af111c02bcc9900af325402bc7bf00af1f6402bc53f00af206c02bc7db00af1f3c02bc81f00af323c02bc7b900af07a4041404b93fe012e143804b84fa012e19f804b8122012e0d5804a80a30ffc028c73f00a330a4028c44700a33264028cc9500a31efc028c7d900a314fc028c06b00a300fc028ca1500a303cc028c10100a327d4028c50700a3125c028ca0900a335fc028c58500a305fc028cb1900a31c3c028c40500a3) (q (ReplayFast.packedGroup 6 0x1edc0a3ca07028f35440a3ca09028f35fc0a3c7d7028f039c0a3c821028f278c0a3cb03028f051c0d9caf703670eec0d9cc35036703ec0d9cac10d2506c650981b1959e27f2081ca1302070f64081c69f02071a8c081c483020711fc081c25b020708b4081c1b1020727f4081c21f02072844081c97502072844081c9ff02072854081c30f02070e34081c8970207245c081c92102072664081c51102072034081c85502070d04081c839020506c650981b18d4606c623f81b1942a06c60d881b385ae06ce49080bc8363284c0d8c6a3036311fc0d8ca1500af0264544400b8016015a002c00504a506be0028590800f0acc00341ab80160afa0cfc0050739065e1f18006832b001414740d7800a035a0c7c00b037d062e3ca8006831300141d04185800a12120c1c00503071094003417d800a0a620bcc2c1000d05d61c3800682e70d9c003406980d2001a0b8c2b5000d0596002835a813b001c04ec00b0139056600581e8820b0414003415780161fc20aac00b1631053e00583588293002c5944143801615ca09ec7f5000d04d654e8006825b001419740b98172001a095c0051009049e5228006824b00144594121800a227a08ec0051051045e002895e8207233400340f7800a2012077c56f000d03b6082800681cb25f400340e38ad2001a070c8c9000d0376002889e81ab001440240d380160d5a066c779000d032e3b58006817b16d400340bb800a16f205bc5b3000d02ce2d88006815300142c640a78a02001a052c4f9000d028600285908137142c003409989ce001a04bc815000d0256405800681232064003408d8a0a001a044c56b000d021e2b28006810b160c00340838ada001a037c567000d01860028592809f0014402403f8fa6184200fca13003f282c00fc01f007f0eb401fc855007f120c03b401f803e00fe4608a08803f001c00fc04f003f03ec00fc82f003f069c00fc3ad003f007c01fc03f00c3120c030c24500c308b4030c18d00c30e7c030c07700c31e5c030c06f00c305e4030c3ef13fd013e3e5804f940e013e3e8804f911a013e01f804f8906013e122804f8106013e042804f843e013e4fe804f800e013e002804f93ee013e50a804f807e013e241804f848a013e116804f89ce013e291804f8aae013e544804f8a82013e030804f902a013e402804f8b22013e0c1804f809e25c2042c005010b2234042c7cb010b281c042c8c1010b2824042c39f010b020c042ca15010b00fc042c483010b0914042c22d010b27fc042c085010f204c043c449010f11bc043c299010f2254043c93d010f251c043c5d9010f1a94043c4fd010f23c443440858f960216503808593fe02160438085911a02160c68085810a02264fe808981f602263698089813e022606e808990a202264608089941202261cf80898f9602265038089875e0226446808993ee02262418089831a022601e80898aba02260ab808987160226323808993ea02260888089893a2812043c005010f001c043c8c1010f2824043c39f010f27dc043c03f010f120c043c245010f0634043c115010f19a4043c233010f2014043c593010f0cb4043c815010f189c043c76b010f156c043c4130a290216354808581f602163698085849e02160a680858c1e1572041c005010700fc041c48301070914041c18d01070b44041c22b010727fc041c9fd01071aa4041c24f010703ec041c09f0107055c041c14d010701dc041c5ef01072014041c3b5010719a43694077800e01de1968077903209a2038c005129501be003806f875a01be07d806f83a601be0fe806f80de01c6029807182f201c628589d8803f001c00fc061003f104c00fc03f003f120c00fc245003f063400fc3ad003f03ec00fc36d003f24cc00fc1d3003f00b400fc06f003f014c00fc50b003f282400fc39f003f05e400fc01f00e307f4038c35105f101be002880480c30014030c48300c3104c030c3ad00c30b4c030c2d700c3019c030c3cf1411016e1cf805b914e2822027c09f00b501362da8006802f001400bc58b000d00560d380148027004c00bc017009b2844026c8ad1415005e5058017800a005e00b804d85460136509804d80260136350804d8a7a01363b4804d89060136465804d88a20136196804d913e013632f804d93ea0136503804d82aa01362ec88ac802f001c00bc2a3002f284c00bc013002f23ac00bca0b002f1a8400bc53d002f1da400bc03f002f120c00bc779002f27d400bc307002f1ba400bca09002f281c00bc067002f055400bc5d91159004e4fd80138026005e00b804d87ba157200bc007002f001400bc04d002f0b9400bca13002f0f6400bc769002f02ec00bc013002f27ec00bc115002f040400bc103002f03cc00bc9f5002f141400bc28f002f19e400bc701002f005c027cb1b009f11fc027ca07009f2854027c149009f1cdc027c659009f27f4027c0611151005e0038017800a005e4fd80178202005e4fa8017913e005e196801787b2005e082801791d6005e3b480178176005e00b804f874a013e224804f90c2013e0dc804f8772013a026c2e5009b00fc5094017800a005e4fd8017802e0136151804d9426013653a804d87b201363b4804d81760136009804d84260136197804d86f20136504804d8aba0136033804d806e01363f1804d904e01360a6804d8366) (ReplayFast.packedGroup 6 0x4f6508813d823604f609e815f93fe057e111815f844a057e356815f93aa285209eca13027b284409ec11b027b033c09ec0a1027b02ec09ec061027b154409ec727027b0cb409eca09027b193c09ec209027b1bdc22540cf8106033e03780cf8196033e17b80cf92a62852039c11b00e70064039ca1100e724f4039c93b00e71b3c039c6d100e7204c039c073019f033c09ec22b027b285409ec05b027b265409ec6950631016e4ff805b827a016e037805b8e26016e44a805b9426016e209805b865a016e042805b8896016e475805b80b619c209ec9ff027b1c9409ec4b70a21033e4ff80cf93fa033e37780cf8d0e033e2a380cf827a033e175811680e7046c039c01900e72844039c93d00e71b3c039c22300e7087c039ca1500e727f4039c6ef00e70604039c53b00e71a1c039c54700e70bcc039c12500e70294039c0a700d71e24505401982be00663a58019838600664ff801980d60066509801980c200660af8019902600661e1801980e600661de8019877e00661e08019803227f2039c073019f057c067c11b019f01ac067c0a1019f284c067c449019f23ac067c32d019f113c067c413019f282c067c813019f1b3c067c0cf0383214c0e0c9e90383281c0e0c1c1038b195c0e2c1c3038b15440e2c6d1038b19dc0e2c0ff00c1070e03981c382be070e08d81c380d6070e05081c39426070e22481c391d6070e36881c39416070e40981c38d9e070e19681c3889e070e20981c3819e070e42981c393d2070e50381c38382070e32b81c38cee070e03081c38372070e0e181c58786071607f8512838701cc0e1c15f0387046c0e1c06b038702840e1ca13038711240e1c8eb03871b440e1ca0b0387204c0e1c6cf03870cb40e1c44f0387104c0e1c0cf0387214c0e1c9e90387281c0e1c1c10387195c0e1c677038701840e1c5d9038725dc0e1c0ff0a25070611681c1879607062a881c1844a1762067c06b019f0284067c11b019f04b4067ca09019f284c067ca0b019f057c067c449019f0e4c067c399019f23ac067c32d019f113c067c413019f0184067c2e1019f01cc067c6cf019f1b44067c813019f215c067c0cf0383193c0e0c65703831c740e0c1b90383087c0e0ca15038327f40e0c4bb09e5033e08d80cf9026033e33b80cf8d02033e53080cf866e033e18780cf910a033e3a580cf9076033e19080cf8682033e4ff80cf869a033e0dc80cf867e033e50a80cf878e033e4ef86f480d71b3c035c11b00d7057c035c06b019f0cb4067c44f019f284c067ca0b019f0214067c6d1019f01cc067c449019f23ac067c66f019f19c4067c657019f033c0e0c2e10383215c0e0c2f50a45033e11680cf8d3a033e50980cf8826033e42980cf8f82033e48c80cf8cfa033e33680cf93fe033e11580cf810e033e10a88b480d70704035c85500d71f4c035c93d00d704b4035ca0900d7057c035ca1300d7204c035c06700d701c4035c9f500d7013c035c05300d701cc035ca0b00d7197c035ca0700d7098c035c0cf00d7282c035c65f00d7281c035c5d900d701c4035c9f500d701ac0e1c263038721540e1c85b03870aec0e1c20503871f4c0e1c0a7038702940e1c053038727dc0e1c55d0387283c0e1c039038728640e1c69103870de40e1c56303870a940e1ca05038726840e1c101038727ec0e1c91b038704bc0e1c1bd03872b544ff40cf9412033e18f80ce8383216c0e0c2f50a4506fe20680e0837b105c0dec1c3067d057e53a8a1280e701cc0afca75142501ce409807380ee01ce0d7807380e6057e49e815f90b6057e17a85228237280408dc3d9092901ce08d807382be01ce02780738cc601ce24a8073803e01ce4fd807380e201ce4fa8073821601ce04d8073941201ce4098073942601ce4f38073863e01ce192807391fa01ce50380738bb201ce1e4807380e629320afca751425046e08d815f94ea284a08dc6d1023727f408dc1bd023701c408dc9f7023727d408dc10b0237013c08dc09b0237282408dc6630237014c08dc35d0237007c08dc9fb0237204c08dc15f0237046c0dfc379037f0bc40dfc563037f28140dfca13037f0c7c4f3415f93f6057e47e815f940e057e367815f9026057e1db815e837b284c0dec813037b29d403b419f8122221a00cc0530033026c00cc08d0033282400cc9f50033019c00cc40d0033103c00cca05003300640cfc33f033f09240cfc33b033f0d3c0cfc19f0a4500664fa8019940a0066089801987320066138801987be00620dcc5a9037304b450441b788fe06de1158168836702344fa41b185b622520b9c81302e71b3c0b9c347028f069c16541038d46040e08181479426051e1ec81478d3e051e241814788fe051e50a814784b6051e11681478362051e10f814782e6051a0c4ca07031339840c4ca13031328240c4cd7f0313278c1f44173872205ce490817382e606264e38856828f0f640a3ccff028f1a7c0a3c103028f1a640a3c9fb028f284c0a3c47f028f096c0a3c189028f120c0a3ce61028f39340a3c1b1028f087c0a3ccc7028f300c0a3c285028f0ffc0a3c9ff028f23ec0a3c10d028f206c0a3cc29028f03bc0a3c7b1028f05240a3cbf1028f302c0a3c2cf028f32640a3c7db028f1f3c0a3cc87028f324c0a3c7bf028f1f640a3c53f028f2b3c0a3cca1028f15f40a3c12d028f))))) (q (q (q (ReplayFast.packedGroup 6 0x197a0c0c1d1030306040e940ad872602b20c0ca31030107ce00981f3843e09620f6c19f1415063e4fd818f9802063a0f4cc0b03d330340f4cc0103d30a140aa41e5890628420f1c3ad142107763e5804c83331aa40cc401184fe00461a4801182aa00463878011880a0046213801186fa00466a28011944200461ca8011845e00466b980119afe00466bb80118a8600461c2801180220d820edc01304b1075650881d5875a10220e4c021190d047e311811e838f1aac0e3c5bf0da50716028806683870144293408586da0216042871e809300dc024c049038721e453e41c1823e188a0decc29088d06be177806080b7254c02dc1c900b5066601086d28087010c0ccc02d0b3100ee01d826a832f2a0433841878fc2061e410818794c6351a065c0cb00c106060d9806082f712f40bdc5bf02f723e40c340cf8f6e033e3dc80cf993e033e64880cf850a033a069c34313ed004600880d282c71dd44c4415f915a282a09ecca1027b079c64f40cd8026280201cc15f0073282401cc8eb00730b8c01cc13d0073284401cc11f00730de401cc1630073033401cc677007327d401cca130073296c01cc48300730eb401cc3990073282c01cc80f0073158c01cc4090073226c01cc8a5007322c401cc5110073281c01cc9ff007300e40bdc26302f70c0c0bdc06702f715e40bdc5a902f728140bdc33b02f728540bdc1bd02f7000c0bdc04d02f704bc0bdc7d30549058e0af81639412058e1cf8a1282bf23ac0afc09b02bf19bc0afca0b02bf284c0afc39f032d04f64568a0a807300e409ec0350c45047e303855c82370cec08dca05121d0066354801980321b4a07fcde301ff378407fc33301ff211450a40e3940a1b22070c6b302c9033e0aa8aae815b1034226408184e20e3a039c0630b3101462098a12804327dc00cc0730033046c00cc021003308b400cc01300330064028ca1100a3284c028c93d00a324ec028c6d100a3204c028c05101030204056c259015b1a7c056c0ad019f204c067c04f019f01dc067c865089102b629180ad825a02b650480ad8d3e02b606780ad942602b608d80ad902602b604180ad814202b622480ad8dee02b64c780ad941602b64ff80ad837203fa040c11b01030de4040c47f01032c6c040ca0b01032854040ca07010304b4040c8ad01032824040c9fb0103278c040c03d0103148c040c081015b014c056c08d015b27d4056c263015b0404056c151015b191c056c393015b020c056c0a1015b0cb4056c11f0895020e042843c810322b4040c9fb01030184040c199010302f4040c9210103246c040c0ed01030ff4337405180a2020600c8081823602065088081927a020640980818372020650a808193fa0206291808181321a1a028c9fd00a301cc028c01900a3046c028c02100a308b4028ca1100a3284c028c93d00a324ec028c6cf00a31b44028c81300a327fc028c74500a31d04028c74300a32854028c47f00a3033c028c0510103225c50540518236014623f805193fe01464fe80518026014628880518e3a014604180518d0e0146512805184b201462b0805182f6014630380518d3e01464fd8051848a0146040805180a2282a039c01900e728444ba405b92a2016e4a981268043046c010c81300430064010ca110043016c010c9ff00430084039c0ad00e727f4039c3c300e701cc070c19b01c307d4070c93d01c306e4070ca1501c3148c070c09906c502b64aa80ad83722852010c01900430084056c813015b016c056c9ff015b046c056ca11015b284c056c0ad01c306e4070c69501c3144c070ca1501c301cc070c01301c324f4070c09901c304b4070c83901c32824070c16301c30964070c06701c31a7c070c41701c3282c070c8ad01c322ac070c91101c327ec070ca0701c3278c070c03d01c303b424640ad804202b602d80ad93fe02b608d80ad803202b650880ad942602b649e80ad927602b636780ad8da202b623f80ad941602b650a80ad8a2602b634a80ad825a02b604c80ad907202b647c80ad941202b658d80ad82c602b61c680ad915a02b648880ad940e02b64fd80ad93c602b601e80ad81da02b629580ad87fa02b653b80ad882e02b2010c05b004327fc010c0730043046c010c01900432844010ca13004324f4010c93b00431b3c010c6d10043204c010c4130043033c010c47f0043282c010ca15004304b4010c09900432824010c99d00432c6c010c379004322b4010c02101c3281c070c9fb01c3066c070c03d01c30864070c63301c30384071c32d01c7112c071c39301c7263c0da40e1835e03860d880e2819f284c067c8130279016e00c805b9422016e509805b927a016e49d805b8d9e016e368805b9026016e067805b81c2016e02d813d8b2e04f61b6813d941204f604d804e80b7284c02dc41300b7046c02dca1100b711fc02dca0b00b7285402dc12d00b7016c09eca09027b1c6409ec717027b22b409ec0a1027b065409ec9fb027b0cb409ec9f5027b040409ec44b027b263c39640e194220386070813d932a04f644b8a0a81c3046c070c1b901c31a54070c31901c31444070c0e10e4d033e508897480e7046c039c01900e72844039ca1300e724f4039c93b00e71b3c039c6d100e7204c039c073019f04f4067c4eb019f27fc067c05b019f033c0afca1502bf02840afc47f06d9) (q (ReplayFast.packedGroup 6 0x281c01fca09007f0ddc01fc3af007f0c9401fc03f0117102c045c3bd01170cfc045c34d0117187444b403f860200fe19d803f824200fe4fa803f809e00fe080803f80ea04d200dc4e90037281c00dca0b003727ec00dc3790037284c00dc071003727d400dc0ed0037035400dc01b007f00d401fc053007f282401fc151007f033401fc081007f098c01fc40d007f00fc42a401f8026007e500801f9426007e241801f84aa007e12b801f82be007e4fd801f9416007e44b801f803e022e116808b8a12022e34f808b837e022e0cf808b9412022e066808b80a2022e045808f93fe023e054808f936a023e0bd89f481170144045ca130117004c045ca0b01172804045c01f0117120c045c257011708b4045c25501171424045c3ad011725e4045c5c50117168c045c08b011f1ab4047ca15011f023c060c87b018303044c341bf802606fe50081bf837e071e01081c79416071e50981c784aa071e12b81c7845a071e0cf81c79412071e0ed81c7803e071e06681c780a2071e4bc81c79142071e44b81c783d2071e2e281c78116071e0e389fc83d327fc0f4c86903d326540f4c51103d323540f4c6cd130d076e50581db93f622b20dfc4831425063e50588ac82f70eb40bdc2cb105d00ee1e0803b8c8e00ee01d8876827f023409fc8e3156102a604680a8819b004c066ca01019b120c066c3ad00cd02a619380a98b8202a628880a98c3a19ca019c033141501365058033819a00ce0098033940200ce026803383b600ce1168033815200ce08e803385a600ce06e8033832a00ce0968033865a00ce03b8033941200ce5098033902600ce1d68033873e00ce3908033927e00ce1bc8033806604fe226813f93fa04fe0df86d68153004c054ca01015327d4054c10b02710136009804d9402013609f804d809a02a64fa8138809b02a4026c013009b2804026c11d009b0b6c026ca13009b11fc026ca15009b2a1c026c839009b254c026c3a3009904fe07d82aa815302a409fc10b027f03ec09fc9f5027f200c4fd40a9802602a650080a9942602a623f80a9815204fe4fa8139915a04e6455813987fa04e654c89fa81532854054c08d01530474054c0a902730b6c09cc2d30273048c09cc04d1229048e50a8123867a048e2798310819b0334091411d811a0472091c18d024727ec091ca0b115902ee04888868167211c059c673016727fc059c28111c9020e50580838992020e0c588548087025c092403193c600c619f8031881a0dea017c33b005f0d44017c08d0239002650580099686002630e8452800b0de4002c5c7000b0454002c9fb000b11fc002c013000b08ac002c245000b0024002c55d000b148c002c16d000b00bc002c9ff000b180c002c031000b063c0024031941600c604d8031817600c64748031810e00c632080318ce600c63dd80318f9222d2002c115000b171c002c9fb000b08ac002c5d3000b0014018c9f5006308e4018c5230063282c018ca070063010c018c14d00631574018c60300630544018c16d006300bc018c9ff00630f04018c15900632824018c2630063020c018c04f00630184018c0310167025c059c06f01670cf4059c12301670d44059c85701671f4c059c09f016709bc059c07b0675020e505808380a6020e3338083810602ce53080b38d0202ce42b80b3897a02ce47980b3841a02ce47a80b281072824041c7d30107186c041c13f01070e64323404393ea010e1968043809e010e050804390aa010e44380438106010e24e80439412010e1a7804384c606e2004c0090087171c021c23913f500260218009940e002600280098b8e00264fd80098eae00262e38009822a0026002800993f6002650580098782002623f8009845600262ea8009829a0026204800982a2002634f8009875200263238009801204e6206813982f604e609c860a80870014021c3c10087171c021c9fb008711fc021c37703a900be002802f878200be2e3802f93f600be23f802f845600be2e9802f93ea00be2ea802f8b7e00be08a802f83e600be208802f8d3e00be505802f8be200be09c802f8c1600be35f802f8d0200be021802f940e00be204802f805e07a620181e9806a07a61d481e982a207a632381e98f8e07a650481e984c607a61c981e98c4e06e618f81b981720fea09cc6670273218409cc32d009d010e2e3804393f6010e11c8043800a010e5058043822a010e44b80438a56010e25e80438012010e3238043875206e2002c0050087027c0dc40058b8e00164fd800588fe001600980058456001612280058b7e001650580058086001634f800582720016333800591aa001600281e9902614a209cca0b027327fc09cca11027308e409cc5d50273045409cc8010273144409cc4bd027319cc09cc0090273026c09cca09027322ac09cc52b0273281c09cc9e30c8d010e50580439422010e4fd8043822a1cb2018c06d006327dc018c159006304ac018c09700632a24018c031008700dc021c13903e100c62f68031808600c62cc8031806207d20d7c85b035f215c0d7c32d0edd063e50588aa82cb0b540b2c2d902cb0b740b24159835e056616a8159812a056605081598106148a0a5c7b1029705240a5cbf1029707a40a5c18f029730940a5cafd029709640a5cc8f0297052c0accc0302b106be0d7804e820f041c42641f7865a) (ReplayFast.packedGroup 6 0x27dc078c19f01e32824078c9fb01e3284c078c00501e3177c078ca0701e3278c078c8a101e30de4078c64d01e30c6c078c51d01e327f4078c15901e3014c078c0a701e30234078c9f501e3148c078c55d01e31e64078c10101e300d4078c16d01e30a44078c14d01e314ac078c4df01e31374078c24101e3191c078c3a701e30e0c078c39301e309cc078c3f901e306bc078c08101e30bd4078c9c701e3276c078c36302d503ae002857c81b700cc054c13f0151015608a8055941601564fd805586f2015644c805481ab1cfc06acc9701ab1ef406ac7d901ab116c06accc901ab1edc06ac8fb01ab06f464940d1980603464fd80d1852e034614280d1993e03463d980d1991e034657e80d1984a034616f8156819b023c066ca11019b27f4066c3c1019b08ac066c483019b259c0ea40c18182033650580cd8bbe033650380cd86f2033604780cd93f603360c680cd807a033607d814c8183282c060ca111159010e47e80438086030650586c080870304021ca0700870334021ca0b0087023c021ca1300870014021c48300871764021c3c3008727f4021c9f70087148c021c55d0087155c021c5410087151c021c0d100870294021c0430255034626880d1942a03464fe80d18f1203464de80d1942a034634280d18d2a034641f86b8819b023c066c005019b281c066ca13019b120c066c5d9019b27dc066c555019b1574066c0f1019b0334068c09701a304ac068c08f01a3014c068c34f01a327d4068c3c901a30f1c068c48301a30084068c9b701a31fb4068c85501a31e8c068c26d01a31f4c068ca0901a30b1c068c61901a306e4068c0f901a30cfc068c16708a1033604780cd8a46033606080cd9426033624180cd942a033601080cd819a034646580d1865a2252066c1cd007d031604780c59422031624080c587821762060ca130183281c060c0c1018b2844062c8ad1415030606080c593fe036a060c08f01830014060c47f01831764060c3c1018327f4060c5c7033102be0098cfe811f004c500406993f601a60c6806981f601a2045c101011704744fa406987ba1572024c3d7009308f411d403b85b601a200fc45b0a7d006e0cb8678800b284c002c3ad000b006c002c01f000b0264002c03b000b284c002c013000b2804002c483000b0014024c9f5009327dc024c15f0093148c024c9fb00931574024c037009302bc024c32d00930244024c0970093232c024ca0900932a24024c36300930e4c024c399009327f4024ca0b00930124045c6470117022c047c8a1011f225c047c241011f14ac047c1f9011f02a4047c1bb011f023c4ff40af800a02be4fa80af811a013a040c0970fd9001600d8005813200164bd800586f20016509800580260016500800589060016060800594120016002808194620206291808193ee02060af80818aba020604080af82da02be4fd80af806e02be0a880af8a1202be50580af915602be50380af815e031618080c5940a031608880c58c8e03164fe80c59512031629b80c5812e03163f680c5817a031625180c58fa2031613980c5849a0a42057ca13015f006c057c013015f2804057c005015f057c057ca31015f27ec057c55d015f00dc057ca0b015f22ac057c3dd015f1424057c69f015f0de4057c151015f0304057ca09015f0204057c9f7015f120c057c40b015f0314057c2a7015f04c4057c0d1015f187c057ca05015f0d34057400581820016504800592f200164bd80059426001600d8005802600165008005890600160af800593f600160808005928200160eb8005834e001650580058a1200164558005940e001609a80058256001603080058da600162918005812e00161b68005800a03362df80cd85ea0a7a060c0910183221c50540af82220cfa047ca13011f0244047ca09011f004c047ca01011f120c047c32d011f232c047c399011f0e4c047c097011f068c04740ad93ea02b619d80ad940a0462047c01b011f0264047c08f015b066c056ca8913f9023e00d808f8132023e509808f8026023e500808f82f6023e4fa808f9006023e544808f93f6023e12389fc81171a7c045c699009301244fd403b942600ee009803b940200ee241803b8076022e1d6807680f3282403cc37100f30c7c523403b80e200ee009803b940200ee4fa803b821600ee09c8a0a8037285400dc01b000b0cb4002c095000b025c002c091000b2824002c03b000b284c002c013000b2804002c47d000b0eb4002c28b000b0084002c36d000b27fc002c9f7000b2a24002c523000b27f4002c363000b0c74002c00500f30ae4369403b942600ee009803b940200ee23e803b875a00ee465803b851600ee056803b80f600ee1cc803b93fe00ee045803b867a00ee1a8803b942600ee1d6803b802600ee500803b80f200ee19d803b8076023e4fa808f80ba023e4fd818e8077200c01dc9fb00772a2401dc9fd007708ac01d4079942601e61d6807988fa01e6544807993fa01e61e080788117284c045c3ad011711f4045c06f01170604045c4e90117281c045ca89011702bc4fe403f8b8e1b4a00dca150037282c00dc8ad0037006c01fc6e1140d006e4fd801b807e006e00d808b8d3e022e075808b824227d201fca13007f0eb401fc47d007f23ac01fc451007f232c01fc40f007f103401fca0b007f197c01fc8e9007f))) (q (ReplayFast.packedGroup 6 0x7e4f1801f8336007e059801f831a007e026801f82b61b5a00dc1590037321c00dc2850037288c00dc63100370c1400dc115003703cc00dc9f50037016400dc0af00370ffc00dc10d0037325c00dc15d003730d400dcc290037111c00dcc9300371efc00dc1b100371edc00dc01f0037061c00dc08d0037282c00dc1210037018400dc01b01a7025c069c71501a7034c076ccc901db0524076c18101db2fc4076c4ad03110276047809d902602760ca809d941602763e3809d941202762ae809d806e0276076809d813a16a2076c08f01db03ec1fe409d942a027604c809d82be0276505809d832a0276490809d92360276010809d902602763e3809d941202763e5809d940e02764f1809d83f2027661a809d81da0276318809d813a073e09289fc813b016404eca15013b008404ec813013b157404ec037013b282c04ec8a1013b2d8404ec631013b0d1c04ec52b013b27f404eca83013b242c04eccc9013b398404ec145013b02bc04eca15013b211404ec1c9013b282c04ec7cb013b300c04ecdef013b27f404ecc9f013b0abc04ec9f7013b1b1404e419583f606564ba819594160656455819590aa06561748195812e06565448195811e06564098195941606560cf8195941206562d48195942a0656010819593fa06563188195860a065608a819593ea06560468195839e06520fdc1fb03fb023c0fec9f703fb013c0fecacf03fb27f40fec21f03fb21540fec09703fb0ba40fec00503fb0f0c0fec19b03fb07d40fec3630a4507ee4568a0a83f3282c0fcc8ab03f3282c0fcc1f903f707ec0fec0bb141107ee04781fb902616a20fcc9f103f330740fccc1b03f305840fcca0703f3122c0fcca0b03f300840fcc81303f328540fcc9f703f3067c0fcc09903f328240fcc9e303f3287c0fcc31703f30c540fcc93903f307e40fdc69f03f7193c0fdca8903f727f40fdc30503f7191c0fdc22713e907e650381f9941607e60cf81f9941207e64f181f9943e07e650a81f9813207e649c81f9862607e640981f9804207e654481f993fa07e6076863083e3281c0f8c03503e301740f8c2631121073e0cf81cf817a073e0e781f1800a07c612184a881470734203408b8146022e0f1808b865a022e0f4808b839a022e0ea808b811607c640189f481172814045c3310117022c19f41e98bb207a650581e98cbe281a002c0050a3907961e28a1083b70f2450841d5877a28420e6c3bf1421071e1818a10838b0dcc50841bf878228420dec377142106ee1d48a1083730794047410b864a042a025c04b13f506de19281b880b7016c4ff418381f6060a09fc13f1315047e08f89fa836721044fb41b1815e06c622e87ce835f02bc0d7c7db0f9d065e05781978f8a1f3a0a4c429029106463d88148803f02bc00f418f815e260a0c0c0af160905ee4568a0a817f02fc4fb41738f9621520b8c9f502e305cc391416b93f605ae4fa816b872605ae1cc816b95ae117a0b4c0af02d305740b4ccc702d31f140b4c7cf02d3061c0b4c9ff02d323ec0b4c09d02d30eec0b4c29d083d047e2e3811e82cf27dc0b3c5370a45030600280c082af02bc57a411780de1c92089ca15022702f4089c9190245022e0898b2480bf06c408b40599c9a01660028e4e809f004c027c08f009f0014027ce4d009f282c027ca13009f022c027c04f00b306dc02cce6100b3051402cc19f00b3282402cca1500b303ac02cc05f00b327fc02cc10300b30f6c02cc0db00b327d402cc13500b305a402cc22d00b3095402cc06900b330d402cc13900b3027c02cc05902af07140f44139815e04e650a8139908a04e66f7813993fe04e647d8139804a04e640d8139998e04e6601813981de04e63d88139829204e639c8139985204e62238139993204e63ed81398f9e04e665081398f7a04e63ec81398a7e04e60c3813993f604e6142813997e204e66058139984a04e657e8139992a04e63db81398fae04e6581813984fe04e60008139990e04e61dd813981aa04e657b813987aa04e66a28282809f022c027c05f009f27fc027c04f13f9017e047805f9426017e09c805f80be055e50a8157826a27f209cc0130b4904d600289ce825306cc00d40ff81fe2b2a08cc36f13f5022e009808b9426022e002808b81e2022e4e2808b942a022e027808b93fe022e08c82d0809f282c027c19f009f2824027c9fb009f284c027c005009f177c027ca07009f278c027c379009f24fc027c11d009f022c027c24f009f27d4027c52b009f0594027c263009f0494027c10b009f2a24027c097009f013c094c8550253014c094c7d3032104961a78a888233023c08cca0b0233001408cc0f10233271408cca150233284c08cc19f0233282408cc9ff02330464092c3b90b5104660478119848204660788119800a04663d58119938a046650a8119942604664ff8119882204660948119811e046612081198232049604a8125812e2a2208cc9ff0233028408cc85b0233252408cc335023306940b8410b865a042e0dc810b90aa042e3e9889081ab02bc06acca101ab300c06ac9fb01ab27f406ac28501ab0ffc06ac0d5021714fc085c73f0217325c085c15d02171ef4085c45d02171f3c085c18702170eec085caf7031103c600280f18a3a03c6078810b8256042e04b810b8a46042e173812481e3023c078ca0b01e3) (q (ReplayFast.packedGroup 6 0x13c03eca0b00fb067c03eca0900fb035403eca5b00fb261403eca1500fb211403ec9fb00fb008403ec1c900fb282c03ecdef00fb000c03ec0af00fb27f403ec07d01b703b473040af912e02be45080af942a02be4ff80af8e8a02be1fa80af86160422047c003011f00a4047c1b9011f27f4047cca1011f0684047c3bb011f04cc047c1430e0900f601c803d93f600f6001803d998e00f64ff803d83da00f6504803d873e00f647d803d986a00f6012803d980600f6077803d832200f639c803d985200f6223803d993200f61cc803d872600f627a803d97e200f6605803d984a00f657e803d992a00f63df803d831e00f601e808f8392023e647808f8f72023e0c0808f8372023e010808f8052023e50a808f9cc2023e076808f908a023e04c808f9bde023e505808f81aa023e455808f80fa023e4fe808f993e023e092808f96c205a203eca0b00fb22ac03ecd5100fb281c03ec39f00fb30d403ec9fb00fb000c03ec9ff00fb23ec03ecc0300fb03bc03ec19100fb0e6403ec39300fb13d403ecbf100fb302c03ecc2500fb2bf403eccc700fb068403ec1ef00fb0a1c005403d807200f64fd803d800600f64ff803d83da00f6504803d873200f61c9803d873e00f6014803d837200f650a803d941600f6475803d826a00f6075803d93fa00f6503803d8c8e00f61bc803d914200f644b803d8a2200f601e807d836a01f60a8807d822a261a02cc9fb00b3000c02cccc700b3300c02cc9ff00b303bc02cc19100b31ce402cc8fb00b330a402cc44700b3309402ccafd00b3325402ccca100b31edc02cc18100b3281c02cc9fd00b3282c02ccc8700b3016403ec08f00fb27d403ec0e700fb1a7c06d403f804200fe01f807d8e16028201cca0b007301f401cc039015f23ac057c699015f0974057c0af021f19dc087c637125d03e61e180f98bb203e650380f989aa1572057c60d0ab901f61cf807d941201f605d8a0a8073282c01cc699007301f401cc5c7007101f64ff807d812201f6504807d94b601f6505807d81f201f60dc807d81aa01f6057807d822a01f62e4807d8ec201f60e9807d93ea01f603e810f8346043e0f7810f821e04e62bc8139823617d2057c9ff015f0244057ca09015f296c057ca0b015f1a64057c0f9015f06e4057c003015f0354057c479015f0034057ca07015f132c057c5d9015f27d4057c0af027307bc09cc10f0273079409cc1c70273046c2bc40f9941622b206ac0d501f3078c07cca0b1159035621f80d59026035602781e28123282c048c09101ab1f1c42a40af834602be07c81d280b3016409c408f80b20352034c069011d004605780108027004c0a5415b80260b420a4c1f3011d040e081808e828b2c6c047414380b20622005c0af00150506009824480f701ec0474133815e2bda097c0af028503b602c814481a72b3c04740c380b20502059c0130c8902c64ce808e813b08b4047409580b21fca040c657011d01c60c9808e80db08ac047402b80260962014c47f011d006e0098254802f0634047400d93f60702001ca0b00070034001c003002f02ec00bca09002f106400bc855002f105c00bc01b002f020400bc7d3002f281c00bc1bd002f06e400bc017005301c4014c053005327d4014c03500532c54014c26300530aa4014c1c700530a94014c33b00531d64014cad7005304bc014c5d9005310cc014c4350315003600d800d837200360068029825a00a65048066801b006c0f140038036000e0dc8003865a000e001800d83c6149a001c01b0007078c001c0130007023c001c41100072854001c4190007105c001c05100070244001ca0900070254001c0970007006c001c0810007281c001c1bd000706e4001c07700071324001c58700071764001c563000723ac001c3990007000c006c3c3001b02f4006c4f3001b1f44006c513001b0f2c006c685001b0964006c657001b23e4006c8f1001b00a4006ca89001b12f4006c9fd001b0394006c98f001b0e04006c1ad001b27d4006c161001b00340614029802600a600d8029837200a612c8029800600a619e802980da00a62088029942a00a620c802980a200a602e8029805200ae0d2802b93ea00ae30a802b8ea200ae0e8802b84ca00ae43e802b816200ae015809d930e027631e821a8103023c040c01b010306e4040c65f01030cb4040c09701030244040c09501032824040c081013b104404ec417013b285404ec1dd013b0274059c4c901670e64059c0b301a71a7c069c1f301a7059c4fe40b3801202ce1a680b3870202ce54489fc813b006c0f14081803602060dc808183c6149a014c08f005327f4014c3690053066c014c709005304cc014401f92aa001200dc08f0037065400dc15f0037300c00dca0b00371f1c00dc7d100371f2c00dc09d003727dc00dc04f00372b3c00dc47f0037225c00dc8a10037246c00dc921003727f400dcca10037222c00dc1590037087c00dcb610037007c00dc01b01030304040c0e501031574040c0050103148c040c16d01030f0c040c2910103137c040c3a7010309cc040c08101670d8c059c19b03e9007e047801f82be007e505801f813a007e44b801f9142007e027801f959e007e4fe801f832a007e10f801f9242007e48d801f86f2007e3e5801f940e007e3e3801f9412007e220801f887e007e215801f8316) (ReplayFast.packedGroup 6 0x5600180158062005600a80378e4626f200ac015006f094401bc115006f03ec01bca31025100c634c803193f600c600180318d3e00c60138031837200c60158031813a00c6000803193fa00c60368031942a00c64de803183c200c64fe8031817a00c60ee8031923200c65038031837a1aba013c027006316ac4fd40278d3e009e60e80278002009e0018027825a009e50480278046009e0e480278042009e0138031805600c6264803188de00c604e803181ba05c2013c003004f331c013c033004f30d4013c025004f206c013cc97004f06bc013c69f004f03bc013c191004f00a4013ca0b004f2a04013c699004f300c013c739004f30a4013c447004f324c013c7bf004f063c013c187004f009c018c379006302bc018c1830063093c0a640278006009e663802793fa009e6508027850a009e3db802797e2009e0c080279816023a011c023004f282c013c103004f1a64013c0d301e1008e13c804e8013158c004c153001307ac004c065001304c40244001807a000601c800193f60006000800981aa00265058009804e002650a8009817600265048009872600261cc8009804600264fe8009870200261a680098c8e0026001800993fe002652d8009838600260d080098062002616b800985b6002603780098d66002608e80098196002638e800993ea0026327800981ea00260048037940e00de0de8ad880630354018c039006327ec018c03d00630004018ca0b0063009c018ca15006302ec018ca0900630e4c018c3990063008c018c9fd00630e04018c1a10063296c018c1c3006303a4018c34d00630774018c0bd0063281c018c7d3006306f4018c5d900630f0c018c03700631a14018c85300630614018c0f7006327d4018c053006100de3e98037940e00de4fd8037873e00de505803791d600de48c80378b6e00de07280378baa00de4fa803782ee00c601a8030804700e4011c9fb00470354011c03d0047282c011c02700472854011c0bb00472824011c0010047000c011c9ff004700dc011c05d0047281c011c1bd00471764011c067004702f4011c7d3004701a4011c2d30047025c011c11d004703dc011c9f50047014c011c2630047008c0b54069942a01a604c8069912a01a62798069867a01a61b6861480cf00e4033c9fb00cf00f4033c0d500cf009c033ca1500cf000c033c9ff00cf1d14033c17d00cf01bc033c6bb00cf0db42a8405d804e017650a805d807201764fd805d800601764ff805d8e8a0176505805d813201760ba805d83ba0176343805d80de017635d805d8a62017619c805d8e4a0176146829a806f00dc2ae40578ac60de2018c26302d500be4fe802f837e20b2013c0d5004f04b4013ca09004f296c013c07b004f009c017c039005f27ec017c003005f27fc017c001005f0354017c12d005f2824017c393005f0334017c199005f0454017c5d3005f27d4017c239005f00c4017c1d5005f0734017c02f03dd00c606a8031807a00c6000803188120de2017ca05005f01cc0eb40278072009e4fd80278002009e06a8027825a009e50480278726009e52d8027807a009e03d8027804e00be503802f836600be4fa802f928200be502802f839a20b2013c5d9004f161c013c1d5004f00c4013c3d3004f06a40e9401181ba00460b9801193ea004650380119282004603a85868003015c000c137000301f4000c039000327ec000c0030003331c000c03d000301a4000c04f00030724000cc350003300c000c9ff000303bc000c19100031ce4000c8fb000330a4000c4470003324c000ca0b0003067c000ca0900030e64000c393000313d4000cbf10003302c000cc2500032bf4000cc8f00031ee4000c18100030094000c81b0003325c000c1af00031efc000c18f0003061c000c0210003296c000cdef000338c4000c0d500033984000c07b00030254000c011000327f4000cca100030684000c3bb000304cc000c4e90001004602b8011826e00467308011812a004603e80118072004601e801180d200460278011804200465058011833e0046504801194b6004606a801180f600464fd8011873200461c9801189ea00460e48011986a00466f780119c620046601801191d600463628011804e00465038011849e0046008802f993e00be036802f834200be040802f83de00be082811880233544008ca070023000c008ccc7002327fc008c0ef00230644008c739002323ec008cc290023111c008cc9300232fc4008cc0b00233094008cafd0023323c008c7b900230604008c0250023206c008cc97002306bc008c7bf0023063c008c18700230eec008c13300230004008c0f30023074c008c165002306a4008c125002300bc008c95700232d840084027941622aa000c8c300031fe4000cd45000309fc000c001004f281c013cd51004f009c02ec38500bb0174033cde100cf378c033c9f500cf20f408e405780fa015e01c805793f6015e01e805780d2015e02780578042015e06a80579416015e0cf80579412015e1c9805794b6015e001805793fe015e475805780ce015e03d805788d2015e0408057896e015e082805789d2015e05480578dbe015e0e98057940e015e4fa805780a6015e1318057806a015e00e805780c6015e0f780578916015e08c805783e2015e4fe80578fba015e170805680fb00e403ec03d00fb)))) (q (q (ReplayFast.packedGroup 6 0x35fc007c5d3001f27d4007c115001f06e4007c001001f00c4007c1e3001f1aa4007c2af001f26f4007c057001f08e4007cbf1001f1c8c007c1b7001f0cec007cc0b001f1d04007c263001f058c007c2bd001f003c01bcc25006f1bfc01bcd4f006f359c01bc17f006f2bf401bc81f006f208c01bc155006f325401bc70f006f1efc01bc0cf006f101401bc18f006f060401bcc91006f09fc01bcd43006f35d401bcd5b006f150c01bcd71006f135c01bc7e7006f355c01bc731006f34fc01bcdf3006f04cc01bc7f7006f1f5401bcb23006f1c4401bc1c90fd900c62df803188a600c650a80318ba600c64fa80318b8e00c64fd8031837200c64fe8031805e00c60598031837e00c60368031886a00c6258803180aa00c60238031866a00c601a803181ae1292016c1b9005b0004016c1e30a5d00ae0dc802b800200ae013802b83c614ba013c32d0255006e2e3801b93f6006e2e9801b93ea006e08a801b8372006e000801b940e006e01a801b84c6006e00d80278126009e0db802783c614ba00dc1b90037000400dc1e3003714bc00dc4510037037c2c3400d8136003647486728017002c006c115001b0054006c009001b05bc006c679001b06e4006c1e3001b0234006c9f5001b28c4006c1d1001b0404006c9fb001b014c006cb0b001b2824006c001001b14bc006c451001b0c94006c0df001b006c006c893001b0034013c0ad004f1354300401b8372006e0f1801b8ac60de2005c02700170024005c1b90017006c005c1e300173074005c0010017072c005c1d300170d1c005c02d001700ac005c05100171c8c005c71d001714bc005c32d001702ac005c0df001703dc005c33b001737bc005c0a70017002c018c9fd0063076c0f4400b81de002e0c8800b96c2002e0dc800b83c6002e000800b8a5e002e06f800b88f6002e1a4800b829e002e19d800b8ac6002e730800b998e002e643800b8e8a002e3a0800b8356002e2ae800b942a002e09b800b984a002e206800b92ae002e0e6800b8146002e04a800b8bb2002e045800b8192002e063800b940e002e6a7800b93f6002e601800b9a6a002e447800b898a002e0a0800b8276002e505800b9c62002e05b800b986a002e5f3800b920e002e57e800b9c52002e00587f88057078c015c1b90057000422840278372009e0f180278002009e013802b83a600ae1078450804f078c013c009004f06e4013c015004f0004013c115004f05bc013c679004f0234013c9f5004f28c4013c1d1004f083c228401b83c6006e0dc801b8002006e00d80278412114200dc09d0037078c00dc1b90037000400dc0410037078c00dc009003706e400dc0010037045400dc16f0037261c00dc0390037257400dc0dd00371c8c00dc14713e900260dc8009800200260158009813a0026004801b83c6006e00d8027804e00c601c803181ba00c64fa8031946200c60e88031937a00c60d38722804f0004013c203004f0824013c1d1004f1154013ca31004f0cb4013c0dd13e9006e004801b83c6006e0dc801b8056006e04e801b80020102004c009003727f400dc0190037045400dc5c700371afc0254009802a0026004801b804e006e0dc801b8056006e04e801b8002006e036801b8062006e04d801b9412006e00d80378cee00de01b803b940e00ee0f1803b937a00ee264803b8bb200ee42a803b941600ee1e1803b92261a5201bc015006f002401bc027006f00c401bc01b006f19dc01bc1b9006f00ac01bc06d006f285401bc149006f027401bca0b006f00dc01dc1dd00771ac408b4037941600de5a1861c803706e400dc02b003701b400dca15003727d400dc1150037171c00dc5bf0037199c00dc01b006f114c5034031837200c6015803180da00c650a8031802a00c60048031804e00c64fa80318cf200c60308031822a00c62e3803180de00c600d8031940e00c60ee8a0a804f0234013c5d30cf100260f18008803727ec00dc1bd103900260dc80098056002604e8009802a002600080098062002650a8009804e002601b800993fa00260a480098e3e002604380098112002601c800981ee002605380098012006e4fd801b823e006e261801b89aa006e503801b8bb2006e1e1801b80d61a52004c01b001100e6196852e8037000402140098002002600a8009837200260158009813a00260188009942a00260138009806e00264fe80098292002639180098d62002601c80098076002600d8009808a00265058009807a002606e800993ea002607e800983ba002650380098bb200260de8008807b0cb401ec085007b02d433d4039837200e62ea8039941600e62db80398d7e1aba01bc6a9006f006401bc723006f171c01bc00313f500c60158031813a00c6036803182b600c64fe80318d5200c600c80318e4600c6334803186da03da013c1b9004f078c4de401581de00560c88015802a009e4098027804e00c60148031837200c60f68031809a00c65058031942a00c67308031986a00c634c803181a600c6076803193f600c6601803181d600c64fe8031800600c61428031914200c644b8031924200c65f88031817a00c6605803185ae00c616d803180b200c60708126804f0054013c813004f078c013c04f004f1a6450540159416005634f8015804e00560dc80158056005604e80158002005634c801593f6) (q (ReplayFast.packedGroup 6 0x264002c263000b05ec002c0b1000b0014008c37900232284008c8ab002327ec008c0c10023254c008c003002308e4008c02300230474008c5110023016c008c2d70023025c008c0bd002303dc008c7d30023246c008c18b00232244008c677002304540db400f9416003e003800f8042003e02788ac8013132450440079416001e003800993f60026004800f8c5e003e31b892e801b002c006c001001b04b4006c0f7001b132450440078016001e003800d83720036096800d94120036192800d800214ba003c00b000f06e4003c001000f04b4003ca09000f1324003c001000f002c003c1b9000f04b4003c0f7000f014c003c013000f0024003c655000f0034003cc35000f001c007c00f00230064008401380f2004e3e9885480230044505400f8016003e0dc800f9416003e718800f805e003e73080c2801b06e4006c00b001b01dc006c009001b197407b400796c2001e47d8007804a001e40d80078006001e66380079bde001e0dc80078016001e07780078322001e0008007800e0036650800d993e0036362800d85120036142800d86920036614800d97e200360d5800d888e0036612800d9932003657e800d835e003664a800d8f7e00360c7800d830e0036004800d825a0036504800d9afe0036264800d8242003607b800d93ea003632a800d801a003e080800f8032003e643800f8342003e0e9800f991e003e1c0800f827a003e0ef800f8f72003e088800f921a003e204800f880e003e009800f81c6003e0ab800f818e3782003c8fb000f0094003c81b000f000c003ccc7000f03bc003c191000f065c003c007001f0a14007c9fd001f1b14007c289001f0d24007cc29001f111c007cc99001f1ef4007c18f001f061c007c8fb001f03bc007c191001f0a14007c9fd001f0a24007cc29001f111c007c14f001f06ac007cc25001f2bf4007cc95001f1b0c007cc03001f033c007cbe9001f2f9c007c5fb001f17e4007c003001f331c007cdef001f06e4007c00b001f0004007c009001f18d4007c637001f04b4007c1d9001f2824007cd7f001f2434007c4c9001f03dc007c0a7001f1954007c37f001f0064007c157001f321c068400791f6001e00580078372001e0008007800e003e601800f8012003e096800f9412003e264800f8242003e050800f807e003e4fa800f8e16003e380800f801a003e080800f9282003e0e9800f80ea003e007801586aa00562ae801581f2005650380158c1200562ec801583ce194a007c1b9001f27f4007c19d001f0e04007c111001f0cec007c587001f158c007c4e1140d001e0018007998e001e07780078322001e06c80079852001e223800797e2001e6058007984a001e57e8007992a001e3db80078302001e01280079036001e0cb80079932001e3de8007831e001e0c380078016001e0dc80079bde001e0008007800e003e50a800f9416003e0078015940e00563b38015818a00562f9801593fa00563628015869200560aa80158e1e00562028015992200563d980158faa005609980158aba005605f8015825a0056504801581fe005626480158242005607b801593ea005602980158202005650289a0801f001c007ca15001f000c007cdef001f06e4007c00b001f0004007c179001f0024007c323001f1144007c629001f0cb4007c0df001f1034007c121001f03dc007c47b001f0334007c9f5001f1954007c101001f0064007c1cb001f321c007c075001f255c007c587025d001e0018007998e001e07780078322001e06c80079852001e223800797e2001e6058007984a001e57e8007992a001e3db80078302001e01280079932001e3de8007831e001e00580078372001e0008007801e001e00380159412005650580158992197a007ca0b001f002c007c1b9001f281c007c845001f03bc007c191001f2fc4007cc0b001f000c007cdef001f0004007c0bb001f0264007ca09001f05a4007c1c9001f1324007c52f001f0484007c05f001f1fb4007c31f001f02e4007c9f5001f058c007c587001f0404007c0350eb1002e0f1800b8016003e505800f9026003e4fd800f9806003e077800f8322003e019800f809e003e61a800f8052003e0f6800f942a003e730800f803e003e076800f81d6003e4fe800f850a003e44b800f97e2003e605800f813e0162005c1e3001722b45054009802a0026004800b8016003e504800f8136003e441867a8017078c005c00b001f0024007c019001f27f4007c1b9001f0004007c52f001f0cb4007c121001f27d4007c00f002f282c00bc65f002f281c00bc035002f06f400bc263002f100c00bc101036d003e02189fa801b0714083400980160026004800d802a0036000800d822a00362e3800d8ba600364fd800d941600364fa800d802e0036006800f9412003e007801b838a006e0dd884c801f0024007c00b001f38c4007ca0b001f16fc007c5d5001f1cf4007ce61001f00ac007c667001f0054007c5c7001f27ec007c017001f30d4007cc1d001f03bc007c191001f300c007c739001f30a4007c447001f0434007cc99001f000c007ccc7001f206c007c1af001f0034007ca09001f006c007c071001f00b4007c453001f04dc007c095001f1fe4007c32d001f0284007c087001f2854007c7cb001f2174007cdef001f0c7c007c325001f0294007c179001f) (ReplayFast.packedGroup 4 0x3e005800f8002003e046800f8242003e08e800f804e003e04b800f85b6003e225800f80a2003e091800f822604fa004c005001327d4004c00b00130004004c12d001300240904005800e0016007800594160016008800593f600160278005800a004e00580138202004e0e980138002004e2248013806a004e09680138242004e09580139412004e029801384c6004e0418013803a004e0fb801390aa004e03180138216004e3e980138916004e23b82c68023001c456400f800e003e019800f800e003e505800f915a003e002800f990e003e61a800f91f6003e012800f992e003e014800f942a003e422800f9bde003e718800f9416003e0f6800f82ba003e005800f81de003e0c8800f93f6003e601800f8006003e01a800f8202003e39c800f998e003e1a3800f83a6003e614800f835e003e223800f9926003e3df800f831e003e0c3800f9cc2003e061800f8022003e4fe800f8342003a008c007002300a4008ca150023282c008c95500231d14008c8a1002302bc008c52b002326644c9400f998e003e601800f93f6003e61a800f93fa003e650800f850a003e08c800f8f6e003e5f8800f867e003e0c0800f9816003e1d8800f877604ca002c007000b0004002c021000b003c002c029000b07b4002ca0b000b2854002ca09000b))) (q (ReplayFast.packedGroup 3 0x27d4008c07f0235003e003800f8002003e005800f8372003e048800f9412003e26480dc801b002c006c007001b06e4006c80f06f1002e00381e280130014004c9ff0013000c004c9fb001313542ae4007800a001e4ff80078006001e4fd8007941622b2002c005000f281c003c00b000f0004003c145000f282c003c1f70a5d001600280078016001e0008007800e00264fa8009935e0de2003c005000f002c003c001000f001c004c9af06f1001e0468007801a001e0088a0a800b001c002c005001327d4004ca0b00130024007c029001f00cc0074011800e00464fa801180520046019800f800e003e0ac800f942a) (q (ReplayFast.packedGroup 1 0x14001c9ff0007000c003c9fb000f001c004c1b900130024005ca0700170244005c00b001b2824006c043001b0034007c5f3001f071c007c00f0023) (ReplayFast.packedGroup 0 0x9f70003284c000c0010007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x11000020201000000110020010010000000010001000000001120000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000020201000000110020010010000000010001000000001120000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x11000020201000000110020010010000000010001000000001120000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 53, 56, 60, 96, 112, 148, 160, 173, 184, 188, 216, 225, 233, 252, 256] 0x11000020201000000110020010010000000010001000000001120000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j2.mp hpred)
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 108 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 43 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 116 ≠ false
    have hv : Q7.OrbitH7.ext p d 116 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j7.mp hpred)
