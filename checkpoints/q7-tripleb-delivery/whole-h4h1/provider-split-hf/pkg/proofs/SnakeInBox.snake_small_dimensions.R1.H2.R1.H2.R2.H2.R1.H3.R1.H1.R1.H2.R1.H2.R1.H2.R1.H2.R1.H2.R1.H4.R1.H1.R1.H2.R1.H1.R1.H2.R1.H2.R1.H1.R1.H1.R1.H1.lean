import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e639c718a3)) (.fork (leaf 0xda1ac3282d) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbbd702de)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023e47a8b9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x12c828)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x142854))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd9dac248)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xda19426845)) (.fork (leaf 0x1ba2844e81d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1338b6)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61d439833) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcad8e240)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1005f93f0)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1458da))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x128820)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x17e2ec578ab)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1368bc)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde19c2782f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc357f2fc)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x4e01c)) (.fork (leaf 0x1a626c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfb5ef25c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023c4768d1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x145683504))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xdf5b736c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x2b5))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110e1a432)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3ac718ab)) (.fork (leaf 0xea1cc32855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd259d338)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xee15c1b817)) (.fork (leaf 0x1722844c889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x106605262)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11de34270)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1b42682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbfd782ee)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16224446889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12d8aa)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021e43a869) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x14227c4b88f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xea19422825) (leaf 0x10e615266)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239464869)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xced96242)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x19222424809)) (.fork (leaf 0x114197) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff260)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3545a875)) (.fork (leaf 0x15224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe7dc8250)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0x1d239c728e3)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1378be)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021c434851) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc758723e)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x6d05a)) (.fork (leaf 0x1aa2744c895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12f8ae)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43d875) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12789e)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14227c4e89b)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x113e2043e)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x108175) (leaf 0x141852))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd5da4346)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xee19c1b827)) (.fork (leaf 0x1762744d88b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10960b414)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10e18d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xeedd63aa)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6d66234)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x121e3c272)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea39471865)) (.fork (leaf 0xe21b42682d) (leaf 0x13b846))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbdd742e6)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x110a1f)) (.fork (leaf 0x12223c46889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xf4de2258)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc2b837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdbdb024a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10d613266)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61ec39833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x121892)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1025fd260)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe65c5388)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac678cb)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x117e2826c)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021c43786d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11f80e)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x5b036)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfc5f13e0)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe05b9370)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3545a895)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x111e1c436)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd45a1246)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xda19416825)) (.fork (leaf 0x13e2744d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0x132834)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2744688b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xed5d3254)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb4d62234)) (leaf 0x1111a5)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11fe38270)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11e80c)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x5)) (.fork (leaf 0x340580a012223846010) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf8dea25a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e434839) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12681c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1cc32863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10fe18268)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1181e9)) (.fork (leaf 0xf21d439865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xd0d9a244)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xde13c1780f)) (.fork (leaf 0x1722644b889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1922a444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe95cb252)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xb0d5a2b2)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11be3026e)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61d439863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120810)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44a815) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xff5f725e)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43a83d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da394568a5)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x114e22442)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21dc39837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xd7da8248)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x17626c4581b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10a60d418)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1141f7)) (.fork (leaf 0x19e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf0dda256)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xb8d6a236)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13a844)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1da1b43584d) (leaf 0x126645274))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbcd722e2)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xf3de0258)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee1cc33837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12589a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xbe15c27847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10ce12266)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd613425843) (leaf 0xcbd9031e)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x12620c09803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1308b0)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14622c41803) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be35c678c7)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11762726c)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc4581300)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5702e)) (.fork (leaf 0x16a2644a893) (leaf 0x14c868))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfbdf025c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1ec3585b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x104151) (leaf 0xdfdb836e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11161b434)) (leaf 0x1ee35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac658ab)) (.fork (leaf 0xf21d432855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x123816)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd619431823) (leaf 0x107607262)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12a8a4)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x11a804)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11ee36270)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da39452865)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc0d7a2f2)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1a228448889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf7de825a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021e43a839) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdd5b324a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x20238440861)) (.fork (leaf 0x17e2844f88f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x134838)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa213425845) (leaf 0x122814)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba1340e80d)) (.fork (leaf 0x13225c4a889) (leaf 0x150870))) (.fork (.fork (leaf 0x10218428821) (leaf 0x103e00260)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1111f5)) (.fork (leaf 0x15226444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x129822)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac738e3)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee39c63867)) (.fork (leaf 0xf61dc3a873) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc7d8830e)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x79072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfedf625e)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021f43d83d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x1171b9))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17e2ec4f89b)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x114621440)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21dc39867) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x124818)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1622b41882d)) (.fork (leaf 0x17627c4d893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x109e0c416)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1101f7)) (.fork (leaf 0x11218d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12b8a6)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb7d68236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x122e3e272)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3a4728c5)) (.fork (leaf 0xda1942682d) (leaf 0x128649276))) (.fork (.fork (leaf 0x107145) (leaf 0x11d88a)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023f4768dd)) (.fork (leaf 0x1a224447889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xf5de4258)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xba16c2684b)) (.fork (leaf 0x14227c4d897) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1e23a472869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcdd94242)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1322240c809)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x102dfe260)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe6dc638a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3cc6a8d3)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x118e2a26c)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d239c53867)) (.fork (leaf 0x1021c437851) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc658523e)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x6604c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfcdf23e2)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10317b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe0dba372)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1be35c4f897)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x11361f26a)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d632c5586b)) (.fork (leaf 0x102175) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd55a3246)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e2744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x108e0a264)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d5254)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xb5d64234)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x1398c2)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 10 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc2d7e23c)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7)) (.fork (leaf 0x1a625449883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12e8ac)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x114a27)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdedb624c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x2023c440871)) (.fork (leaf 0x1be27c4d88f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x110619430)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1d439865) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd1d9c244)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xba1540e815)) (.fork (leaf 0x1422644a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105e04262)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13623445883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea5cd252)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x138840)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc9d8c240)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x640a813024043084)) (.fork (leaf 0x16e27c4c897) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xffdf825e)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c5b8a7)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x115623444)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd8daa248)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e895) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10ae0e41a)) (leaf 0x10d1d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15e27c4788b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf1ddc256)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xb9d6c236)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124e42274)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e63ac718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbc5712e0)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023e4748b9)) (.fork (leaf 0x19e27c4780f) (leaf 0x14a864))) (.fork (.fork (leaf 0x109159) (leaf 0x12c8a8)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xee1cc33857) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12581a)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xea1942a845)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10c611266)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61ec3b873) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcb58f240)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x11620c05803)) (.fork (leaf 0x16e27c4b893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x130830)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x12622c41803) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1288a0)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3946a8c5)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x116e2626c)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 4 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 19 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc3d802fe)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x4f01e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfb5ef3dc)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023c4768b1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x102151) (leaf 0xdfdb824c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11161b268)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ea1d439865) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd2d9e33a)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b22844c889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106e06262)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19626c45883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12a824)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xb355f2bc)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11e635270)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da39462865)) (.fork (leaf 0x1da1b42682d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc05792f0)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1a224446889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf75e725a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43a859) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdcdb2362)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2844f897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239454869)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcf597242)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0b40e80d)) (.fork (leaf 0x115197) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x19224444809) (leaf 0x14685c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe7dc838e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac728e3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11a62d26e)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de39c53867)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc758730c)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x72064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfe5f525e)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021f43d86d) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe25bd24e)) (leaf 0x1141b9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17a2ec4e89b)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11462126a)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x10a175) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1762744d81b) (leaf 0x153876))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x109e0c264)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x10f18d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12b826)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x11b806)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12263d272)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca38c52865)) (.fork (leaf 0xfa1b43282d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x103145) (leaf 0x11d80a)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14224447889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xf55e3258)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee19c2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdbdb035e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xa213c2684b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10d613424)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61cc31833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xcd593242)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4b817) (leaf 0x14f86e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1025fd3f8)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe6dc6250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1b235c6a8d3)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11862926c)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021c437869) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11f88e)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5d03a)) (.fork (leaf 0x1aa2744a893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfcdf225c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e638c69873)) (.fork (leaf 0x102a03) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe0dba24c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13583a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d638c5586b)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x15a29416825)) (.fork (leaf 0x17627c4e89b) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1328b4)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeddd4254)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xb5563234)) (leaf 0x1131a5)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x139842)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11e88c)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x85)) (.fork (leaf 0x12e25449883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf95eb25a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021e42c839) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12689c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xee1cc33863)) (.fork (leaf 0x1be27c4d897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110619268)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3b4758ab)) (.fork (leaf 0xf21d439855) (leaf 0x140850))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd159b244)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x420740c815)) (.fork (leaf 0x1b22644b889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x11e23445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe9dcc252)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xb155b2b4)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11c63126e)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61d439833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x120890)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2644b893) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xff5f73ec)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe3dc024e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3945a8a5)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11562326a)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd85a9248)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744d895) (leaf 0x154878))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10ae0e264)) (leaf 0x3a43c86d0d61a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf15db256)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x13a8c4)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 25 7 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21b43282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xbd5732e4)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x10ea1b)) (.fork (leaf 0x11318f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf45e1258)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1181ed)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14167b284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdb5af24a)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10ce12422)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121812)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x14620c11803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x101dfc260)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18622c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe65c5250)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de39c678c7)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11762744c)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x108a0f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc4d82302)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x5a034)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfbdf03de)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61cc3585b) (leaf 0x146685286))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe05b924c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bb))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1d432855) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x123896)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1422741081d)) (.fork (leaf 0x13e2744d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10760740c)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13a2444688b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xecdd2254)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xb4561234)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11f637270)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21bc2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc157b2f4)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a22c448889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf85e925a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e434859) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdd5b3364)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd219c32863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1161e9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x122894)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda1341680d)) (.fork (leaf 0x1422644b889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19226444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1298a2)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11b62f26e)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc8589310)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744a815) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfedf63ea)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021f43a86d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe2dbe37a)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17a2d4568a5)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x114e2226a)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21dc39857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x124898)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1622bc1882f)) (.fork (leaf 0x17627c4d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xea19431825) (leaf 0x10a60d264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x112a23)) (.fork (leaf 0x11718d) (leaf 0x149862))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf05d9256)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb8569236)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12363f272)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1da1b43284d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x109145) (leaf 0xbf57723a)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023f4768bd)) (.fork (leaf 0x14224446889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12d82a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x106a0b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdc5b1360)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227c4d88f) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda19422825) (leaf 0x10de14426)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1f23a472869)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xce595242)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x15222414809)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x102dfe3fa)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3945a875)) (.fork (leaf 0x13224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe75c738c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1ee3cc6b8d3)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13783e)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021c436851) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc6d8623e)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x6a054)) (.fork (leaf 0x16a2744c895) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12f82e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x104a07) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12781e)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee35c5b897)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x113e2026a)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x103175) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd5da4246)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xde19c17827)) (.fork (leaf 0x1762744d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10960b264)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee5d53a8)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xb6565234)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12163b272)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc357f23c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x87)) (.fork (leaf 0x1a625c49883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfadee25c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdf5b724c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023e440879)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b3))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x110e1a268)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfa1d439855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd1d9c336)) (leaf 0x3603c0600b115c2b054030))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x13a2540e815)) (.fork (leaf 0x1722644a889) (leaf 0x151872))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105e04406)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19623445883) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeadce252)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb255d2b8)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1388c0)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(low h 88 [87, 86, 84, 96, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61d439863) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xca58d240)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xffdf83ee)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac568ab)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13683c)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfe1dc39857) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd95ab248)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x1422744681d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x133836)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023e47b8b9)) (.fork (leaf 0x19e27c4788b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf25dd256)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xba56d236)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x125643274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf5c69342719af609c46be4377924616944d885a686cb238c4a0417d82fa24921b1cb9503862e5a1b0c92b0d8107f60fe892e86b30f1c4c483c886af09c424e424188a224d211dc241047608ca1aac539125d0d4e4928115083205ca03cc079118224ba1a8c11507810d3e49a88c1115d0d3649285f90ca105de0bb8924867b1d4c4e3875686771ffc4008234866f1eac19b433992620cb418a41fd83fa1e4c19bc7af047101e603c866c866b24a4244808f03610cce244844c865f1c2c41f881a86531db43b8823483fb24bc3c781fd0f250a36143828d046d0c9e6ce8dac854f0a9c5fb4325854e2fd2191c2a717e50c861538bf0863f0a9c5f7428385062c32186c28316150c261418b0886070a0c583430185062c1208cc11915fd0bfe08c8afc85fb046457d42fb82322be217cc11915ed0a4e1498ae085ef0a4c56f42ed85262b72173c29315b50b961498ad885c7002c56842e1856229fa16fc2b114f90b761588a7a85b70ac453c42c7853a2972154c2a914990b161548a4a85570aac51f42b5855628f2145ca2f056a0a2c51042c3856a287215ec91b0bc90aee48d84ec8573246c275420992320822080c919020101fe48c807e85670cbc4984207840e1c3449942ad8b8617144a042a797d600045f6417382e62492151c803100a08d2048c54b012224a2149cad5049a2b5a08ccaf315ea045e08b85ff023224a208bc11712490a26571896b15c90a0e580825b16050a062b9892a84f32b0c5608a9912ce2a6a005c00b155e2afa005c2b905060ac454082af14e60ab453182a914a60a9c140828905260a8c13c800b1b5636a44f1400b801627c213cc27913fd0a8e1518a0885270a4c50b42898512289a140c281146d0a9e1538a4485070ac4157829d05520aac54a8a97150a29fc5378a7114ce297c5268a3f05660a2c1418a1f1442286c507813d14190ace51782b314550ae615882af053a2aac5568a9915360adc5488a7f14e2297452a895f14ad0ade54d8a991506259454242b5856a282c11f8a0c856b0a0c50742b38b32248a158ca7504b229da157c29d055a298214ec2af05620a741458283146228cc5158a1f1442286c507813514190ac61558a40855f0aa452742ad855a0aac1538a42855b0aa452842ab9472000c51d42a9948e091452442a785020a7451a428185120a04512428985260a2450a429385460a4c50342a385460a9c6d48da713c10a9e00589ee854709e44fe429d85020a2c511428185120a04509428985260a24502429385260a746d38da513bd0a7600589ec852709e44fd428b85020a0c508428185120a04501428985120a2c6d28da313b90a2e00589ea851309e44fc42838502280414182891b42367c4ec42898016279a141c27913e90a0614082831b4636844ed4283801627a2140c9f704f324744f9400b92322792004c0091346002a13bc0091342002a138c009133e002a135c009133a002a12ec009132a002a003c00912fa002a002c00512a2001a12dc005129e001a12cc005129a001a001c0051296001a000c0011292000a126c001128e000a122c001128a000a11fc0011286000a11cc91f123624f211bc91d123224ea11ac91b123e24e2119c919123a24da118c915001508be487800a845b2434005422b9206002a114c8ff0015089e47d800a844b228c00542139142002a106c89f00150816397800684071cb400342018e56001a0fec729000d07ee393800683ef1c9400341f58e46001a0f7c701000507b637f800283d71bf400141e78df6000a0f2c6f90005078e37b800283c3186400341db8c2e001a0ecc615000d07463098006839f184400341c58c1e001a0e0c60d000d06fe305800683531744001419f8b9a000a0c7c563000d06362b080068317157c003417f8ab6001a0b8c559000d05862ab800682bb1484001415b8a3e000a0abc51d0005052628d8002828f145c00341458a22001a0a1c50d000d05062858006827b1374001413589b6000a099c00709b20012098c00709ae0012093c00709aa0012092c00709a60012091c00709a20012090c007099e001208fc003099a000208ec0030996000208dc00309920002079c003098e0002078c003098a000206cc0030986000206bc4bf0011032e25e80088193126c00440c389320022060c497001102fe2498008817b10c400440bb86aa002205cc353001102ce1a8800881630d3c00440af846e0012053c235000902961198004814708c400240a1845e001204fc22d0009027611580048137089c0024099844a001204bc1ef000102560f68000812707ac000408383ca0022040c1e1001101f6093800480f70494002407782460012038c121000901be08f800480db0474002406b82360012034c0f30001019e078800080c7029400240618146001202fc0a10009017604f800480b7027400240598136001202bc0990009015604b800480a70254002405181260012027c071000101360368000809701ac000403b80ce0002019c063000900be0308004805b017c002402b80ba0012014c0590009009e02a8004804b00bc000402380560002010c0290001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801300050036000800f0005) (ReplayFast.packedGroup 6 0x97e3ec892281a31a4c34b86990d2a124438a823909f61d4c23d8492819f24b4490803f01a2033c12f895b08d5105e3e18416890f000439b84871259113649a8483089911966558cad08ca133a07ac24d06be03e407a443b925e081c0fc843b0f2101ce122808f00e507c600081f906ba07c2004c009122d0e0e00483828aab19640c98ac3158217042dd84d701be248216bc2d513120b5a2a9c05d00a20b4a2a8c05300c20b4a2a7c9270cea26a4339412984b60f54085818101fa04a2228c4511269153632989248a97113449a445588aa24d22a3c68d1251150633889268a7f19bc493453b8d1624a229cc0010e0514de40d893289770014398427784ee12ea069c0d312410c6e18d893086330c644984317862e24c2298c6bf125514be35e892a8a5709642b245298f2224ba293c00103e114963c9892e8a33000c28c439b873624ca291c24d01e914861228072819b0334490451f819e248228ec0d11241035606a892084c309844964031847e00c2219c25f12590e8e1d1893287330e64499439f873e24ca1cec39d126509ae135843282eb05d449240658006019228dc117123e18020f4c24d0ba506d60da8928836f06dc49441b3836624a2003c00703d106e60dc892884d309a4496426784ce24b2131c2631259145e40f89328a2b20844994513916624d2288c009122d143e360892a8a1b19b4493450b902e24ca284c8b11269141e4578934889f113c49a45058b56248a281c2450a4513f62d2892289f316b449144f58b4e248a279c6c3125513062d4892285db1aec49542dd80121302155c2ed05ba2b2c566827909e60b74565827915822b0c56685bb15622ad454f82ab15060a0454244f392422abc55a8a9f055613c65418a85015b02b449842dd955e0b72277c92b0d7913b649a88e708c513ae2458115051113a65a186571689139e3dd87c1128113960178236897b12f451642dd85ba2ae21edc3db1ae1138e1ed8d6e895b12b452c449d893a29a2019c92d007a00cc13144e1848e092c44a886e89bf249c29989270d2e19c226ec88b10ee084c3aa436590f621fc1b2428f98b60a3c62e44db972a1a6c5cb44d999561ec4656409f925a098404f826289af19740ca823909ab001411b44d397a20a745e744d197462e945ca8b97171225ec5c044cf8f7a2502266c689125110d621a82d0862724c418989630635132e37286ba899304541e444c7925a0996134895504c91316494848b011a06c2261c503124512fe440848088c3249c49a88b10cee19c20bdc17b12490b8e18b898d06250b7e44a82c7886221ba15bc7ad0f522502158c48b03610abe48384f0853b24ac3748922852724942fe8406851310842304283847e139208cc9270cea26ec33840b58bb619b2005c289097e0a0c08c82a915e20a4c16f82c700160a7415782b115a22b4c15b82e3150a2a0c5618ac114aa295c05a857b12410b8e52e8a7105c62a145618a670b1a248a171ca7f14da29f45498aa7155e2aea163c2c7151a0b8c13c8aa285bf0b8c13c82df154e2af40058ad2897f2c4458d4289965a2cac25f8289163912fe1548aed05fe0c3417bcb1116310aa617b84bf05ba2af415482df155112fe56782dd155e2ae216ec2a9154a2a8c15b82ab85162a22154c28b058e2a3a145c2dd097e130c15482ab097a0a2a261c4ad14b512fe24e8a6a897b248c5148503145512e65ee800717bd12de60b8005183112d64968c25184e092c49844b39246337c3ec8ce0887f24b46a084131a850f6e1ed8d6d087e35aa1edc3db126912c66c682771b1d0b866ca80091b2d0b7e1638a9305c212741578a6e858f0b7c25884ad058d12c624e8a6c895b29544938a5706a912ae6058223181106c60d8892889531784336449d94ca0244533449b98aa31a46358c5b18ba313c4c98c46893308e412c8236892f036c11b44958002090c24344938ece2502248c74f0eb213ec23d82390ebe250223dc75d08f5121e0fc81f0890321d44e4887088fb19cc493447b8ec608e223cc45b08e507ee499820503f6206a239c73706fd11c649388c10cdd11be69283dd1a4d11b649381c5037e19ba0a3c9250ca607040a38238831f24cc40e89c3103d05fe491817f031e169a0e0c925080e0704329446b853e0a5411b4469924a1bac2fb840688cf023411b4465995632b43e1892e88c724d445689cd116506ee0dd8928887f118c21f893288a7114c49a446184420f0222fc7f10fe608d222dc931065a24b221fc8cf124d058649185a902c210f62da8238887722f449944398d9a1b44490803f01a110de08981b088631ccc39a8234885f0f4c1ea823682c3248c2d481610b4910b6146826288571e3c4974429903224ca20ecd251086349a20dc7bf0f8a08e220bc7bf0f7a1f1411c865b1281103e207892c880f1944492440192660f5407e839e87ff08641e983f9879625bc1e243e1925204340e381b287bf2e540e68b9687b735ac6b688c3125d05e64b6817887b31ff43fd823487af2d245ae43bf934a16ba1dec797125d0d9646d8364877324940be896f02ed0ed66aa826b1aad0ec66928d271092212c11c40918122248a1d6cc7d19250ea6675825d19d90e966bb83a4874f1a3c494427184e236021d2c2711afd0e8641e883b12810e1e34a868e8707237c373891686ff0c5449843799a4a)) (q (ReplayFast.packedGroup 6 0x3474696865a879f0f441e7468d972a1a9c5cb433d84be0cf427d89228cd716d42f185b7199616e4192866a8ce71a4c33945f592521a542fa468b86aa14d428f40df95862b0406f868981ca08da33bc1e9046919d610f83f883b7076c23e426b883e0b720c8c19104d519ce34c89408ce3328c65c407580ea1482337cbf9040e2fea336c0490c3119ae2e48cff0cb619a668686679a3a34b2332c71f111e1d62330cd4b0846353232dc4bd096609c42bd82f7074a0c321e7c3cf127d195e34b82388ca724c418b898f06fd19465b98b888a0714b4281453b8d2e14ea326c3cf082a0f22325c9230fa6248c2a4850109f9192649485f30d2a151a323c8d1125d062e286818b08f919163b487651281189e19e86268c4318844944641815202ac1194207840e24ba31fc929011a06cc31dc05f00b6035231cc88b10f621da1bec37d0726115231bc92d080600fc1304635836a25b40db4633815202ac30345f58bea151a318c8930a21084e1518282841b083410988728c5f053c4b4815481d3027c300814e81cf03a4073893e8c5b1c1c387853886bf0d7c1ae823286eb201c1ba89348c5704ac2914629912a21ba313c115091613ac3ab87530446108c1e0462584c626041334387925217d41c342018a2e080421446238bbe14fa310c53d0d2e187e1d389bd0a75187641f8841047106ee14e853082f324a40dc8961037505de492817902ed186e0ee81df127d186601a80ab025a00c230bc21f0a4d185603480670a95184e0cc81970465184614e82ec8c1f1b7436385308c1b075c298460b83f208cc07c8369032e182608785228c0f0dcc1b882328c07052c4b9814c8c0306040c282368bff24a408481c7036917f649a88bd0fde141a2f5c5750a0517a63fa87f70469179638c8538840f081c49645e39976327c6408c8a8bbb24ac365850e8bb3190428745d39a0e346a2e8cd071a2d0c8e67d8cd7064516166588cc28af3321c6504573990e326a2b4cc6118e90b6e16d8c4a8acf30dc62544b9986e314225ac4b9096915965cd8bae8ac72e6c5da456189ae2e122afcb6f170915765b78b8a899f133c5ae42e585ca2cea2adcb211675134e1728b34896f2c8459a44ab895615cc66244ab895615a465944ab8956159c64e44ab8956159464444ab863e158c63b431f85fa134c63142fd85b612dc62642db89560b6c17e831f180112ae2558c3885b7156416d8561178d15662ab855f1761155e27b855d173913de26b855b170d135e26b855916e1135e267855716bd133e18084cf16950c061728301166d0be62bc84cb12450b9617c82e51645126614f87610ed60a5424c44b18cb2064c26b44af92561b942bb86ba891f1fb412685f90bb6174a21fc6ef09ed109e44e860887b7242447a434b920e1982107c34b041d03be1a580ee8207109c0814085891e0212152c4af05490a2e145858485870a2c55a82c309622b2217cc28b05f210fc55b43b5876a0f6a2bec3b50af912f625e857c8b9f348c69945cd9a4634c22e4cd211a61170e6808d128b73340468845b7999e12722dacca9197d16c66538cbe8b5f32a465e45ad994e32f22d5cc7d192916a663f8c928b4f315c63645a598b231b22d1cc5718dd168662c8c6e8b370c8462142a797760a9a2cbcbbd054d164e5c98ba68b232e445d3458d97262ea22c5cb6516f516265b38b7c8017002c5ab458780162d522c2cab505f10a2e2c2828b151516165438aa085c33614170430d9b060b8217fcd851b110bde6c18d8885530aa459f42c585522cf2005c2a900162d02155c2c516490aa62c282f7061a0bfc15582a915dd16161628b288b070b1459342e19b0e0b82138cd7904e10f6e6b483da8afb359c1ed44e39aca138a2bdcd6309c50ed669f83b4897b34f41da44b39a7212f2256cd370959127666e849c864b336c19243a999b20ea42598ce487530ea46784573995e15a664c8567990a1596639856398be134e62484b7895630d2190cc0706410c2660283088607300c18144b597fe0bf2255c31f096a12dc5fe84ab181912de25b8c1a896b12d461442a7979a0a9a17dcbcb05f50b9e5e482e689732f1416d431f8ac20c7c25c8bc309a62f4a25cc4b917c115865d6855f973215765c1855b96da15665ad8557968e133e599830185ca2c7a17ccac705850b9625884cf06020be45738ac505c9133e5888b1289632acc21fca8715390ad650d82b4864f286415a42e1864e0b842588d9285c30b846cd4327864e10fc2588d90887f0b846cc43b5876a354c21f8d48876b0ed46ae44bd897a354421f8d46897b0ed46ad44ad895a353c21f8d44895b0ed46ac449d893a12cc674449d875233d2192c3250966339a192c3a919e50c8e19184b319c50c8e1d48cee86430c8419184ab18290c8e25b8c22864312d4618430986120c842558c12864312dc6104309896a30ba181c303061212ac6084309896e307a181c4b518590bf617e83030956303a181c4b718390bf625a8c2a854f0a9c17e84d317b50bf625c8be885f70c9417d84d317b10bee25c8be685cf0c8c17384d317ad0b9e25c8be485b70c8416d84d317a90b6e25c8be2858b0b1418482ab15d60bf2162cb11162d0b0e161830305f60b9c57442c396222c5215ac2db093a12b416282b5058612f2249c5e3124d12463fb85db03d111ee66a82b319a5) (q (ReplayFast.packedGroup 6 0xb161628b5089570aa45a943a98e72170a191c7391a1d0c861d48cb119910ad6191866f056a19842554309861219bc1908c448e7f0c2462046d9861230fa1d4c3a90e7d0c9666683248847226c21141d7924e1b640eb89208bbf048c2ef4539823a14e23c2c76f0f091b4636686d089e724ac37284f28f8324c41a2823d06310cf61a2833c8c1f183c49545eb8a5a17aa264c48509910cbe197893284cb0994496478f8ec211ac3b586bc88df3494693846f0f1d12561ae821f09291eee04d80a707851896312892c8413081c104407f8e0e01fa2adc5830ab51ee646085088f6f332c192434f926a20141a747b58a02101a2efc5df12651ece20882768ddb24d43b788c10dd91e563b787948bbf18742ef85368f63176c0f4479585461e16460878486cf0d9c1b4823285031e5449940ad815a0a0449045b78b6e16e23d7c301099e0f5c3578b2e8f5b32d43d5c73f198e0ea23d4c84d1a4d18d631a89288f4f1b8436247a5803a006c06f89210ada248a20ec9331a06342468f85cf097a09c437a83a50af6107425947a38dc2248a29cc45f0e1214e23d0cc5d18b60a6449646ff98b6264c62e45858b0a0c8a37dcd0b1a3e1bfc2e78d03097a174c1388d2f09661bea3cfc7fd10dd1e660aa895702a51e5e49582ed1366143a323c647124d1a961ea810d0d491c8639089208f2b178444084288497092c49640dd879e0374071842e8f27029411b479192522dfc26d866997122e7a1efc7390cd10d8e1ef8363127d1a761e0809d079113465d284d116fe2e2234cc69d0d3208e23c7c3e3127d1e365ca86a7172d00ae015802f019900ce04f8033046d1e2e65c8d2d1996347419287898e7234323c3c4190781124e49984930a151e1647488b481f703e407d85368f0709744a044cd8dc213323bcc77912651e063788003046d1dfe46088b48ef314dc4dc85148eef000c17782368ed300fc0a6476782220f023b1c0710789099605080a504c91c7638e85388ebf1d5c0c5475d8fd2239445a46d192421b4401c851c8eb703fc0a847578d961b440a740ff81fe124c4994753988e319c6198566881324b401f840904c116ce28f80590a3906565a18b450326065411b443d8b6610f2036c14d00da053a37bc0af046d1ba668a85c9097a09c468e8d2d096615ec1d286f48d832abc13c46bd84b608e232dc92f0dd214a2193c65b064e1af232dc933064e347c2e7841d0cb513ce2b584f288f70c9c23d86f718d631ec63286c0855719845988925163a1abc1558b39169919ae193847b0dee19aa1e8c32707a11d36193865a8b6f11ec2db43238dee11ec19144ad864e12b21d4c47b0751160e3308582896b19bc25a43038cde0c0a2abc661056a155c5da43098cde0c222cdc66f0b350b1633082c48e97198415542e5856a198417242a98cc20aa217ec6610cde0ad417e42db856a198433782da8ac3198415a856089ef198415a84f6863f0ad4330866f063e31d2269c2b50cc2134a2acc661056a15623a3c2b50cc2155c5d744cf8cc20ad426743018cc20ad418042798cc20ad413c44d78cc20ad426b8b8a8b17002c2c545898016162225ec32709790ed619383b48afb0c9c2be44b3864e12ca2e1c6f70b8516e637b85b8864b11ec192449d88f6334424e473f8dee33f239cc6f719fd15be2b7857104691cde2b7857105451cc608985228e5f08cc396c21f05a11cae49584af0dca08d42ba82ec8997132c4954729822a06e2393c4d116d22dca392c87b10fe2502353c6ab0d4e08e2391c6e50d891c8606a895301a51c6e3b9877504691c5e38680a1046d1c3e62d849918b91c3617482f1127d1c1e1aa89268e0b090c124823285c70b8c498456d958616ec56044f195062a14278856d12411c0e494848b022a06ca20ecd2d1a5e107468a8d188e0334943788d268dff0c9c68f86bb0b9e15f425986fd84e21bee2bd83a50de91be64988247065a0c522c3c933117a1c24214400b8cc2161c00586af165d002e162800a8def33dc1ba8cf88cc32b8c3308ae301fe2b92330c93309262b92193cd4d0cc2188a15ac92d064e010c15a447b88f624b237acd8b05c11bce2748b1c8de3214c42882388ddf239c3fc88b4827b08841a282d8826b04f409a84fc828314140a084fc8ddb24d447485088a7724a429e853a8dd3269c1de4161924608e427d81608daf248c2d9853d0a091b5620c83fc8da7238c0044623912a24922dfc9270d2a188a1bbc9270d2a177c23e41fb926613ec27f8239046a176c0fd41d9912a14043a7408b8a1a07642a04037924613ec0454031806e00c2045c9230a920dda03ac08b00e916f62df85bd12811b261a283128d870f041e4821900f608da360cc790cd73244651866a831b121422b4089811201d20b8c171031a13d235fc8c10a810b0616082bf07f11af668f85cf0cb61aee1bc8d2c8d731c1429c46b782160f541ac469d972a1a745cb46b589d20b0e59884b68517249c29f89b70a8109e6145827905851ace61d8c4e8d6334944298d268053034c014851e8d5f2d0c0c48b448d5b32ac17a8cac8d5308dc30080390c5d1a961e2898707911a8e5a1865d16891a8624684830a111a7e5b58b728d332e5434f8b96883732ac20d8cac8013224c0044693843e0f02211c42312491a463a989c50ea91a3e5a1865916890f4668a83790b92) (ReplayFast.packedGroup 6 0x242e1eb8b7517111bde16c88230ded086e10d82d08a4f328c2da85e30b6e1edc2e487891a3a34b423bc4b30df9099e133892c84d3086c29340c188ee030416c426784d2255c13345598ab212d2333c6670e990c5618a893087e70fa449083f30c6e24c2484cd251162349a483cc8d193e19bc640445988b21bd43e8890583a6053a481c5fb0f610a0e3ea823509fe0a0a480c5d50be207a2304c1970c111bbe46086ee91a7234c49948ff8d96249a47ec7d5099523ee11a85458a8a17aa472c7f911ca1dfa47bc5670ad123d63b0885891db24b4196826091d724d4460850691bb10c446144a9924e2334254469b972a1a6c5cb48d598b6191462e47118e221ae245cc3a3073e191c45c48d384b2187241fc535016b233405a43e987d224aa2f2c5f710390fa61f489270d9a13cc49143e987d224921fac7090bc90fbe34d823687431f5c3e783a087d30fa41f783f307ea0fc436a475d8d5a08dc177ccab05de32b236bc76f0eb9058636b81608eef32ac65686ad0eee106a32ec9330e1620fa0fbc1f710b1196632c865d04710cf63b5833c91132e545cf42db85b615a242cc755134a1d62405c761047111d649a845908ea11522bdc57b07491bd622c845d127d0f7e638888907bd0f4644486f4864f2224191832707a2202a3d7cb5910b21eba37dc8890df50ad6638885916b20ad220ec88908391ba644486e891a32224193447b98e2222423d466b911219aa467c88907a11d36444874c8ad331c42b4455790b22d642ab45ab98e216aa1d6cc7107590b9642c82e485fb21645ac82fc85b721645ac82da8ac321645ac856089ef21645ac84f6863f21646388b59063d134e42c84d28ab321645ac85588e8f21645ac8746899f21645ac84ce86032164180427990b209e21ebcb5907ad135e5ac885909ad162e5ac858a80172d640058b6516f909c64448270874b22241d248cb98e231e2464cb5916c5231e5ac8b60918b31c463d450592461b8421e83bf0a09230e3e984ff0e9d0e6e08c839a917724d422c847708a90ebe1d183af08a9113e49a845512f2113a0fec08b03f9195e34a8656873715042a78647073522e607f850c916f1f4c0ec4637925a0cb431b48b396b231c442c82fd0ad2223418f46fd911215f437e48b187ca096437847399112340c2bc8cbb0f6e1e2439c841c892703fc29b89d3092522be2f6814e8ed324b42f688810ed122b645f8926914b122c3c3454d924a140444a854c8ac7158c17348a3822e101a450c03f113913b63fc84ec90e317b4438489f926a22fc283489d81f210340a6417980de05e23c9c0af00fa08da291c061005e1e4a1a4c28d0c490b761a482dc820f24a408a817881ef041c07b8522913724b42068432911b1bfc62348899ae612346ba458996b22d8c2c444d1971e13420f0c9350ff2144a0edc1e103b51a6e34d81cb1251220e056892308f215ac490460981f21822393c92917022e34393487d926a1224425486d9242097c189484b926a212c2a5402d805a08da435c7891a3920fe499883f0a2921a62b388678aca12d2432c06b00fa05e2430cb95038e2e5a42fc1cb16d22e5c5b9866890bb24c418c8991062d216e42c8923155e15b418046c18d82216654180ad1509215e5ba8b891019215636c8c5290a708cc426c08f05a1212e4cc84528ecf181c11087668cab0bbc3df86549093316c2358c5c908f31a424d8c5b18ba204461d87610f1a21161738b9f1765210e62d88418f1e317203bc077046d20e607f814c906712e414744ab822603d2173c4ab05cd0ad625582b4896b12ac25a42fb89560bea2cbc4ab0b2d0a9e25582a685fb12ac17e42db89560b6a18fc4ab063d1af6245808d05a5195635e82368bdb104c49642118422149a0e8c5ed03d2074432a404d809a013c0d843cd822a0f32411c2d900ae0b422d4c483091a144a1efcc3b18aa126c2d08c7b0b52323c2d68ca30b6e32e42e487b707be1d32410c56b0d9a1b1240fc9250a02101a40ec7f30f611bd66458ca50b6a16dc2e484bd04e21bd41d2857b096634b468e87890f6e206e65c85e31033136464b469f9746134426d869e902f1fcc25f43e587ca0f9c11b46a78d4e249a409c68d124d070649285010dca0702408cc5b0ed63172406cba116d2157a405cd031a111e061f387808c97192c3758922880b1014496475d917a1d721cdc0ff07352026493852d0a19201e0e187070a7d051e39e81468f030f943c0480183ae14323c3c1150f0d1ffe211888f0fb11d8e08687628fef17ec0f447f588460fa443a47e587f224923f1c4210fb112ae5e081d7177d0aa625582a90fc22ce2154c2a916a11f865a18b45166225dc59746778bd219da3efc927118214d407f86cd0a191f762e085c704711f6e3f789328fb312141a847d58aea15dc11a47d1830e060c49f47cd801e0034303848502260f123e5c289084208844cb83c28f9332e43db87888f8f2c742ad8b4d169e1abc59784b68a4b1494159c2b31259144647685108527249428082928f871b842b585048e731eac337ccb5196e136464b8572852724943758292851f319414787528b271b84176458d8b2616345ca8b97171a2e044bd8b7e8cc324cc45f84288b87086c1a282d08b7315d42bb82a289e302b4297449d92462abc2788278875312741d44303893a16e2173c2e70605)))) (q (q (ReplayFast.packedGroup 6 0x240a249c49312651fd62f687f4857b03fc15e410181fe04023c9c907125d1426031879289571e2420e43a389560e8c39844b58a1212d21ccc3991265232e46188fa899b17ec266460995862b0430480de8f471e8c29844cd92521524266485f83ae14ba05ac0b5124d20ce0cb81990e091dae42c86e10aca1dac2fa482f825a1f7e09582328e8f1d1c25a41b7925212240db47c7975624323aac1b100aa06e2362c6df05d91a865cf85628aaf217c42b42e78aae0b9a333c71f11b918fe2e486668b130f5c2ae450996d21d1a1d2c7891a12347468c8d2d1a5212cc1d244738fce24ca0a9c15312a60542155c2ab118d10263e388c68663143c4da852e851f319c4654231843e08ca0f3c56b0dc20efa089c23d0d91032e49689311256249c0f3892d126224ac4938423019624cc47a840d051e256c125886f1246249c2c48929125a24cc206895b04960cb401f843304da100424a84830846044c118896f08ce19043828473033218fc19a4231924a070428086e50932101c3aa81a90811079e49a88eb069e23043508231124624b43f78933081a24844ad824b065a00fc219826d06ea100424a84230b72079c19884730a5d118621c850e866313c432081d7066108c649a892711d61fbc1ba8933081a230428487f90d420d3c29a86cd0e6e1f7c1cd850d01160af411485e707b61b14230823111e5079e49281c10a0223f424c81e70ea918fe14e850e8b1324b4499840d12b6092c196803f04da1004211896d1246140e496840d0866120c37088210a0611cc2874503924a0bcc0e08501093210243aa4473925a103421981d7087216cc067802f10b208dc41783fe8813079c47e428f9256248408942678ad6132a089c9270d9a248c2b5852e819724c42418c33125a24ac58e874b055216244648b6916ee163449384231a6a25a4196803f12fe25f45c08b8d12a2250c12587350e6624f41ba87ef0fce1fcc22f840904ce103420886171ac23454681811308e60c64065883306822eac4918363054e23f43ea8ba30b3624942978bb712de184421c82fb0c7e00bc36c843d051d044e056896b0c82140c14e81130122065c0d8497d925625a4496803f084625f24bfc92b12d224b401f8423125225f64a889430e661fcc38a892292d3248c493892b12421b342b5852e92cb24d415188ea873b0f3c1ce48f586ea0d6c47548b396d2249c2b488b318b6317440887610f19217e3468b9e8dd7249459886af116500c638280308dd316b465186e88cd719ec23845c180961c12148c291052e08da179c9250dd60bca1cec6f50739145e1eb800510be0652271c3d70cd62d12215cb43168a1a3c0c9870e84b72b0c560825b01bd0e961da84ad04e2138c17f83a505c10e8e07f8516873b24cc1d1896907390c7e619892d0ad20c7c62d8c5d15862b043d285c10f1d102e323842a866304ac45042778816117419881d504ed20ce366856f0a5d1c563ea85928d47150c2f545f58c4217d411c468d89b62e02335cb1d12c9182600287dc82ab18bc0aa80ff0851159638a88f487df2e545cb81c7838e0fba24eca9912422c744918aaf0ada1eba233c12b0c110a3e15588c716e62e245d5892d065a30cc133840904f6311c62985a1108e23142d5828f093a1d4a147cc330abe20345d982e71876313c660892d0cd6119c065849f1196319414787a1096a0d8c2b2466b925a325c660866b119620cc25a8565172a2e5c34681c7121e320226acb81173e2034351878c83972e545cb878d0396071c26a497b8096147a4a1c87512862542482c183120924ee2b589228ecb10c44a8465998b61d9462e439f8ec20a5425a8659123a15921ccc39f13320e62405cc5b18ba204440546a38d460f5a419cc33106624b23a9cb1d124a2cc4357893a8dff232c37f875292ef313c4a2496d8f4625ae05682ec903f02b417642f38bee207a175ccab195a081617582f3127d07de10281f692cf038406e496587ae1ebc4b0c55516851ba665c85b70f6e1e24374495f92620cb4319831492bb2edc17d443d9a4a0f9469343bf8d9a14c20b0c161087a0efa4adc92d007e23b24acc45f10e91cb6241872d046525565a688c684db09b4130495190e6274c437494f88be21d24a6c5ed081a1f6c43a494b8e0a185a4a4c7770b09251e6818c97194616d42db89331916178c64f87b71a060f443c48d251a4e1ac420e83e70eee1eb249ec24b1279251663288ca84b7096c3ee426d84da10ca156c2ad0c39250e12585ed127b23b44984939973e24e249dc4b707ad1b2636489308497092c4984939989e2ecc1738c3a9083232c4248c6487bf314c2d083ad1866325c61d83df189e32ac656847b0f8a316c62985a1075a30cc4968c9718760f7c62786ad108211ea487cc970e1e1ddc63485ad118a16dc64785c91946243a49bc3d716e9247e37287b4923b0f5c2af406b80d606d232accab195a1ab432a44ed89da24d248dc4e3074921a643485689233159425a8567108615a232ac7c50ca917e649284310bf2101a48bc2230ea1228e45181b4922b157c433491398ca232c64544ef8d9a13ba32ccb43168a065412c86589223325c5c6869f176e0bec36c8b89173e16946298bb318d20b9c4628c3b0b56313c23d490f8f161d32293c6df0f2d119e64b8c910a4d085616c82d5042a119a486cbb305cd) (ReplayFast.packedGroup 6 0x24a43708483084624c43f3892d12b600fc196824b048610cc2b08877076e249c07383bf0a62075c1d787050c82012c48043af825618543b4439d807e0cb428e439b8c3e24a20f2c2c7100224cc01b88cf084624ac4948923082a107c1ad892d007e24f44988561075e0cb4499835b0dc2249c332849503ca0cb401f893308ba0d6c056856b05c60c541a0839d08b2074c09581fc83cb079429883bf0c82075c18a81fd8b8224020f2c03f025622740eb853081cf159449486e10c4202b4171825f067a08e42cb83870faa16640f24037919e34d4400892b058e1abc5bf8929163a1d2c154800b0196231421084d91266311c1ad892716d2100426d8b770b222e345d18cc1125a30cc2cd839b084624ac46780cb058e108440088c5124e24c44ad824b125a00fc1968433124607f4619892909b62dfc58e874b05522da45bb8b8d17461abc55782790ab625545b9879105f61b6400585910b36311c62985a10a8a239c64083ad1ac224cc13b8cc106b6136420f84151a6a11d434680e7006e2a6c3d7855f0ac630ec627849b118e1a446458581051d0e6e490839b0d9a14d436086951172156c38783b312aa169c5b9879105f61b646298c690b56177c49389210d9a1e1439b852e8bbf358464088c70d22322c4a28c4f18762eac4864581910e159a0fec92911e21c7c3b5403792461f4c2a486e1124e1b3429a80370bbe16040fe48e792461b843c287951006201409a439b8736249a467c419058d221e5d58516900324d4493892b1252200420c82c690031bb40658773125224d421189230dc2240c1768805110621ba3a6c93511ce0782136cd15051e232465185b50bc616dc3db83270f121eac68e87930b9e09b42b44561915621ba234ca9b15821eba215cc690b550fa643384db124d0e9e49a835b090609021cfc9270ac20e7a04dc3f101361bb4065439f89b6219a136cc5b18ba2044136874c863f18bc3ad8800858f24a41d38423119e0b1c49884a71256249436f82ed02ba248c492846905e607bc16f42c792560b1c4968927124a248c08984f312410b1e1d382c71252108c443892a858f0e9c4678925125224ac36f8423163a2cbc49389311982248c557829305e6153413c84b707d234d41638d61120e2a6c1708bab186624a449384db16fe2c743a582a916d22ddc5c68ba3165e2ce413c84b70d7e2dcc3c882fb0db2002c2c8859b188e314c2d0855f0ac630ec24d85ab189e325c4928517073e159c4648ca30b6a178c3db83a9064e1eac3c9831f12c210aa483c92509e50fa61f48637124115be2b783be910f1db4325443f887e221a467c935074e1dcc4948423124611a6492850108d2240a45bc32d0f8107960f2874e858f1dd445582c68f93106c65a43f396e61e421d3c929124a0fcc4958527074e24821f9c92907e61bb449347198e3222da348cd05126616bc65285b70d21145e5bf851712510fce1f980ca89c71b3c28742e192462abc271427184e20b821d3c3a7118a24cc206892c874f24c41d3892a8d231f2446743a7924a231449983f306b6249c4ad892d047a032c1d384010496108c196803f08661264348850112450e6e29a86cd07350e9e49486df074d192e49289230a02192c23487d48d1b191c46083ae85cf158c34682e68be71cfc62943a7925217cc34a83a6907320e40f448c587e623122a7c6570a9d22262ae85568e3b1c2438e4637925a091c31b484d8eb614321cfcc33125a25141478c5b18ba0e7c2b346498912213226ac4d511110e9e1d389af0c9122ce3c8890c87772b0c3ee8ac0826b248c2a487d3026a0a0a1dbc3bb076e152a41fc9270d9a20fa05dc0bb127d0fd63f883f489e71b34279450384f212da186cc69118d0bde6858d191a5e12cc1da82f70a060c32215cc33125a2c742b4842b1165240601f832d0a3d23160658423118a24b401f892b101a249c2a2892291df248c3ee865709f613d2073cac301ce2b02462c9210846032c491892b124e1b3429a8545016a1d923f2c7f30bae17bc0f446658906152a2e8c945051e20442b3878d10cd145e4938b6909b6245204dc3f10135140e48d84ad1a5234ac1bc8d030ba10e761ce8932880f329465c41ed924a1b9445b85010e32101c0d487c2819f23bc318409b924e24b428b8921007e24ac21180cb12620cb40f689230a8a1f4c406893306b6103444d840112b624f4188886f013624844968933081a256c188803f127a0d6c200832d0a05026e49484850662075c21c85b3019e00bc21782370d22199404d85010fc920364a889430e6a117a136cd2d053e24220f6c92d065a00fc211842104da24942f6840d0fea21cc49981ed0fe61f0c49145179256249c3668331124513565c0892909aa145c40647679a4a1e0469344778646107468e83791a5a173c23b400f801e00343b345978ffa2402184c59706110a9e15383088b37165c2cd42ff854e166a138c27105fd0bde13882f68b5723142d548c9918a3242463c8c5191d0b1616288c885530aa446442fb97720bea35fcb4f118d116622e845886ab249c29083550d7e24ba0b0c161124517e644785f892071c5449548fd8e2a24aa3e1c8fd1255044e089893084cf099c49543bf877e24aa1fac76d07e9177e3e189228a73049c2ef446781e614e20f3c1e712550da61b4846684ef127c13b48dd8fda)) (q (ReplayFast.packedGroup 6 0x8f449645ef82ba1e5c0eb8921007e053a2f4c15d0f2e075c2ef45d792620fb44c883fb0bae0c1418789230dc205743cb81d70bbe058c49345df924224b401f85b301d1175e49885d712da2174196892c8baf24843cb86e11245170637b842f0fb616a22cbc6f707f10dbe3608583167225545ba84d70aae249a1b6c36f06da19022c0c945128d15be10f836d11491596201892c8ac712cc37e453b924a05ec34e860085cf13dc173453597021d1a28bc62f00da00b2239c4731261142e0c2804702ed137e206892c899b249c45f853e88ef345423b4241890a0902255c935117a12aa158c929022a0ac2255c5e90a0d12a619d87f688ff0cb432087c087af023c1d2431d868a0c72161cb8110ae0f5c26582c288eb042411b44738c820dfa22ec52d09510b760ef82dc88b31fac38e43cd89160f32208c4f9136a13d21e6c22107990266051809887bb0f8c1ee893e813302641e144018f7224d219ac64106310a363cb8920850b0de46944167846e0a34023828482cb24a40cc816502ce0cd218ec641065a0c7209cc32911f504de09c813687e31b2c28743df8d5e25521dfc6db0a1d0ede3d48d248767038c03243af991a340c3c98c9f0f5632ec3db830309550ab641d883d05590b7623f82dc874b24a4242811503610b1e49484850e5109b65b981fd8cd224320fbc55b12aa1ad435f41eb89120902007c483001d079664b87930bc61eac19283a4826f04dc11941638d9605720b0cb6916e62224493415d8a5e26d42874037806e249a0abcc470b4e168c62d8c5d1022314c3b086d90d32026e5cf82fa806f026c01b89291262055c49081e71245055e49681eb076e10343fa89330fe6240c4914037858e108401b40e78bda10342398876806f00dc21183f101ce25420a0c94b0465039e49380e7125224840f3892281cf30cc5bf8b1d0e960aa40058929058e039c4968933081a249c26d859116d22ddc5c68ba30b363414211809b006e0fc42b08d611a6a311c3578bab0d8225742ad8cc10db225546298b730b422e243c88847121a16ac61d8c4f06b6120c2008379028200dc494842301360fc43cf886f03de240c49141419a2a0ffc06f8157125224ac557814082af145c2b3828f11920f44640414184f22c743a987af0a4e2a6a073c9290846026c49a803707e21dcc4378923100a240a04dc0371252026c49340378282200401b80e702ae1dc44958431125a0934206893302ba24c412584790c8218cc30b415d907e24820adc92911e213320abc8c51266103449640e7919e00dc495814102ae056c49984230bda21dc3b889290eda039a0adc037081a24b20abc037118a24cc206892c82830b1c21088cf02ba30cc5bf8b1d0e960aa40058929124e136c2c88b6916ee2e345d1859b084624ac40080370bda032c0f58735125a103449981631a0610444988c471a6a0b1c3578aaf04f2107c2ad895516e62e243c882fb0db2314c2d081f7186624a449384db16fe2c743a582a916d22ddc5c68ba30d5e2abc13c855b12aa2dcc3c882fb0db2002c2c8859b18a616845c489230dc224cc4668d0303d6220c125811b048a056c0ab85bf03ca24cc46689290fce0e6c32e865702c221b40a041e59a2a07942b7892083ef117c11a87b1107e23742f789211a2a11e405481e589063584619892d11063304498824b08f20c4c4af80ab0f462eac1a086170466075c423812b0c2a1e642d58183030211bc640890e82c71dd44ac415d884624ac46780cb006e24b42068933198217b443b87f30fce255c61988010ac20dd424184550c8e249c0f78d611a6a0b1c4948923155e1b843ea81630a5a14d43bd82830efa0abc0ae81230571058e4678423006e17b44958877125a103449987f3019607bc49187d512521b845578cc10fce30cc400856106ea120c22a86471ac234d416385bf02bb24a449384db16fe2c743a582a916d22ddc5c68ba30d5e09e42ad895516e61e4417d86d9001616442cd8c4718a616845c48d031266325c2118bab077e14c448688471536075c61d85ab189e09b42b385170ea61ebc0b7816315862b043cc87dd01fe1c2c0fb850a829b17bc2eb8676806f249c01b892b124224ec494892112461b841df4037858e108401b41358ad60efa073c7f308be248c3708134806f24c41db8927058e108c4958801119e00dc0f2892301ce34543578b1d155e09e42ad895512521b8420f841502ba07f4211892b119e24a41638801006e079424189230dc2158449689310766105420f86af163a2abc13c855b12aa039c68a815d075e0dd40f787f3029a152a1d7c877198234d41df83ae876f092c4ad415d919a24a426d8931125a15841d982e30682097c5bf8b1d0e960aa45bc8b8d0d3e002c2c68c330b36358437084831982311c69a815d0ad615dc22f8877075e075c0e981d506ee137c5d58b6908de24fc4058b73076e340c488876d0f3621640fd874e876f0d6c45d43af925a00fc196843312b624a45bf8b1d0e960aa45bc8b8d0d3e002c2c68c330b36358462383af120216cc28e8705005e2da40258c81087a2dcc42587911a060bec36c83b70f361e7442c853b0f1d0ede1ef8bab12190ece24180ad0c660ecc0eb87a283fb075c298414d926200fc19683150ade14c40eb814d03f90ece054803f029a1c1430b8640829b04ac30a814c81cf) (q (ReplayFast.packedGroup 6 0xcb414646a7815a0bb2346c24b0631196e09986a68b4b108c20c8950838b071428d45a1926a1dbc20044d58d1a05ca24ec20f041110de4948485086d05660b781591662127225bc7ef090112765a187b488d3249459784e90f690e4e0a6895c871b0e341c988ec877b247c49240cf8ce60ef40674109821224a2170c7430e75094649a83710899027649284c90fb2027401340b78b4216944468c52801b249c55782790812196c24e875312462c74006892904da204c43084f30c121ea2006caaf04f22c74204865b0ea624ac006849d016e094454d82e1096e2cbc49186e50a1e207c36281d7126224cc496803f0e3a0cb4206804b0c061c1407e872084a3248c3728134816f2abc13c84090cb61d4c58e8469016e129c49840b7955e09e4204865b093a1d4c58e893104a202dc491892b0dca04d205bca9b0f5e1e94498812f125a1be41968403007e02dc0744469965e12dc1708a9b09e6248a1f9cb690299086e10d82328527226414942538d8212da009c49f094624fa006c00d00260fca128c25104a60fca1c0c3810712054a136cb8116d22eac13640c589aa243205bcb1d018a02dc23443f38f8e184c1f947b5967225523d4ca9b0f5d1dc649887050ecb0cb423946e39756257232dc161175624321dec6e30ce50ace1de82b30cb51c8628e809f0ee1064e301814b03261532362c92b0d8a179444a85750ec91b4631a88a285bb128c16e45178a3a16cc28b43058da20c1439047a392561b84298400f8842003a3cecb810969028e5c68ba280c7028c104405580aa018c16a4179912a05e227cc88110e9130649184c109f202441e54779891a1224289433381fe180a03bc3331269009e4948115004e0b1c1d2805500ed00f601e8185029d145624987790a2a17b4301419f92661fcc0cf85368287050c3ac479b848624b23ccc37507d621c23cbc42310dd1e462f6820304c106e65b482e6836306c40dc80550c01042e0858934812f10c439d4025812e0094119469b90c2182223ec89110dd05e63da8924821304240bc445d924e1b2c22e44778f6e1eac1d48476852b0a5449641bf837e11f2258cb4516862e545cb869b0d5612c223ec1c508f90f5e1eb8928827705d409d81728f1f24840eb803f0a3d1df662785d1928a174462e472f96d2157424bc6c10ea50d4e34d8496826f249408a84190ade023409b835286cf122c397426986ce08cc0fc826886a32254492821f06a11dee49589230d96057224bc4db0f1a24a40018861046d0fc6299852a805b01ec01640bb92561b841f840a7805e029c24b80ba80bf24ac47f815c80a7014c02f81b28ee316cc272862487e7249c5b483f2817702f405d410b8fde1dc203bc077021608da255c9350ee612aa3b8c8bf0a0d080649985e11102080232dc5290cb61c1c28f46a5890a0d6c352476b8d6a1c3a39dc7f9111e21ba39bc7f9111e21ba2e8c9450ba21d8462d43f58e660fd21a6c9250a0222641a64383912e1f5c1c1472981fa06040a9465f926a1c6c47541278262049c1dd8922858b0b145a182a90e962c744ba8b44831324940c4865e881f123447942c39266103c44242b99242010415c42bb9242010415d41ed83da24aa0fbc1f70585133e37082ec85cf0b9c493431d847a0c721b7c4cf06dd12a607884a88b2f133c2cb447f88fe24c20f5c1eb1269051e39d81468a9f153c4934667815a1e8a06cc0d90ccd142e2858924879b10841e6416382c624aa1cec39d124113ce279892a81cf100c073471d92022482332c6651269138e271892a8dfb1b8441046c58d8a24aa293c52712551b6e201894c8cdb1dbc4724507926a144c4e7850688231044491424f849e19b20aec15d125515163b8854483ef07dc20446b5803e006c0ca469f92561b340ae4593807e180a1e5c29d0dc206c21a8c423111e122c1a8402983ae1b34014421189160ffa0bdc7ef113d01de0bd802700ed07ce0f9821080b70f2c4b883c680a3016c02881b280af018c02b81b281bb24ac056859281b71a5447740d781ba259c06d842e8103035c04080dc8ccf223c3334135826a24aa34cc92b0d9a0572348c06300ae06f2013c17b004e05ca346c97302e9080e01f892c83e3087c0f841f583ea080c3a842178c0e085c3f1445d88ba249a32ec647117e113a2f7c2230e3e0b4a2f4c2bf1955175e253893086a70d4c0bd80270d85174e387856903cb325c2f187b71a2a34143c48d1d1266173c1bc81e48aaf155c493459786de2432142c91b0ba60a1425645058b6e0c1e2e481e4860b1c1c28642d98c021d5a132c181030a180410c859683b7062c0ed82388483090449a405d80ba014416a406180c2014c16a414d96e61c9c5c7869e827f075c2974005924624cc3f785d712621b8440f80050432120425f85ed125a197449685ed027e17ba002c9330fde27342d485d70d1a24cc49887ef139a16a4370881f0bae120425f85ed000a0c1418585e8800b24b400289330ee61dd4498876f05b20b4405080a5012209941258307086600fc0218921050615ac0a6850484cb1b84132879712411a3637087ef0ede120425f85ed125a1a3449886e1103e0c1418585e88d1b208c32e466988620a0a32ec6010bdd0536078814c827f05743cb81d7027d187e1a28221104504fe4908769125a04fc19685b280b3240402c839c8c2b) (ReplayFast.packedGroup 6 0xf041fc84150186004c49684a901060e72015c02b08b612a4490402b889224c4198824d125a110c18c84a9125a24a422483a5011a041c0eb84831242190401f85930cea087c13180c1017a21942e082970056201c00940099256025c241847d115624c4056856b136a24842fc804b0892111c2eb84810bda01e449589310ad62484004832d125900263b780970906012c223800907fe24ac45585d7090217b4498849f094611242b589210bf226d4056824d08fa05e449083d501ae034c28e8039006a08dc03a82310aa505e6101860301fe07a408b83590846158412585d880f324940bc8501112a18a42fb824b08b61a34494892d007e0e742d98263013e00bc11b819300de1d8c16486d0801324ac3ba88ab0096175c24085ed12620cc4223856b124217e4056824d012e120c23e8203125a180c196839d0b2616cc0f48117001201c40b08062801322ac495856b12421dd402585d7090217b44988331126624b42c981e9022e17e4056871d0e0e080c196839d136a0a341178447012e120c45489cd0cea0fe41ac82190846169420a880d04961a34103826304be0d040cf8209005e002410589270a7e0a94363822b00f10586496824303e6139413140638c0601c4490892d065a24cc2fd810108460414406820f00c501e632282a0809724ac2b589210bf211f458e874b0552002c360840916f216344da80ad049a1dbc04b84831a2a22ac6608931192e273444182f9124a1d4c5ba84d1067a34d424085610bda108c449888b080a012c49580970ad62484455833d0902220c2b08423080a26d4056893106b609dc6198aaf00f2205449681e9131a0b8c4938117068e17c4230407988fa2c743a582a9125615ac54d86c108122de43b788ab012e0be43a98b7509a2002c2c68483124a0d6c1ff89211106325c598833d0ac2108c35b80df0d5e135c2ab82fb06120b9c39f80b71a0a063c623893104ee101469a89b5015a330461d849b0b56313c496898d05c60d1c4938b6908c2035c26483f906b224a45bf85e91902045c26d85ad118e07a42ac85b7194617542a885670ba5012e4998d030c2a21fc101879b125a30cc6238771131a166c4938b6902c2118440e85db0aba0bec08b86d9016e314c38e85b30c061a2c025803b00f2320429f846d0d8e0eb45d584650b5a243442385b71876231c6278ca319721edc3c48d1d0b9e17ec1d58d251a5a12cc1da8271123612b46948d191a121eac65a8c9f1916251432c870f0ce617fa1d5c3ab00e20b4c08080af0a4612722fdc3590d3a01c411b8101005e1276082849d086517e60eb815c8be3035c1ac418f831e249a202c0ad12620c54196892c85cf2c745b482e6867b15ac49080ad0df224b217cc8830ad6248405686290df224b20c7c9310d3e248430a86c8812f24ac23e88ab139a1dd43b9818f0e36249c33489031252025c218888f10f2175c042892d008617c4498892d048e101411f885f0df218dc196831301520be4278820704c624942c9833d025e182c07488d30a6d17c634f8920851b24c4353828c8953249c34f418f831e249a209c6070c2d063e4958775010a11f445488ab139a12a42fc85f1125a17ec209840d0db624cc2ed8491104a063a2fdc699126224b412680851242190442f803f0486180c4ad80ff040e07e40f4882d0a6d17e6496824d010a24c42fc885f065a00fc447834d0db61844301869f05da0e742d986e10a8e0c54131809f089200bc08482368bf31a6449045f1899624922a3c83308850d3649286e5069912a649486e10f4e17ec2a384a88a6b2514147870f0d6a12d2284cc970bc61edc3c48d1d0b9e1e4c18385730f56349469386b105ee0f9c4a440f5822203d223ec92312560574365892688870f5c38241b589ee06d21f4cc47189e154219dcac30b962b020dac3e90a69047e223837e81db22dc498408588fa248c49885750aee0cec2b58921136a02b42fc888f023e1e7c240824b1106116c49685ed0632112422183310682075c2c981e90952045c2f889290f6612fc101880d013e098c28f85b30a3a180c1cb802f125e22b411b832f021201bc3ee81dd036a03ac04780ed010a01fa08fc5f9124615d42bb833b023e10c44478509125d17e6491856b124202b42eb86f9125911f649185750aee0cec2b58921136a02b449285010d7624942fc847c8d77175c37c892c8a8f198c2a342859266341468486bb09660ed414282708a1315843bf8926823f047c490856b1245047e08f892280d724cc00b80fd073214240354505994616c4282411f936a15ac45389d7015a223c08f87d5069a1ee405685d70df224b23dcc48110de17b4125845b125a0cc40eb859303d220a43d988170f22080c10386030bb2124a3d9c9330bb324b401f85d90c7b1c8407e86028b27075c07f863d0b25047e056892d023e175c37c411f823e15d404b407786ea1fe403b429385262492311c7ff0c451d7e59882c500160aac5bc858d0d821d4c5ba84d112ba0c242d385ab18d2314c39f816112191a6e433874710261a6a3a7c9270eb61d7a0a1c1430e9d188649486e10c411bfe35789248aa31bfc4a2445d88ba117a147c945051e22342b3433f8a2a217a0eac33f03aa1eca23ac551019901960328474843b08743f147a9906220d43ac43fd848e129c1fe4743821a0f541e2428d8f82))))) (q (q (q (ReplayFast.packedGroup 6 0x2063ab884c80d7103418f40199256249c09b8b69018e01942428d150e0a20cc12186410112091c69a823d188e092c196806b1246249c49582430c821c1441985f900320a7437286e1124a0e9434f803b0e390066493892b018e1c141228247049620840928927018e24ac2fc8821125e230400487050486190438e803b0e0e00fc196851d00ca12144198089048e092c0ae84e305da1b1c18b85b9016221bc24088b50846224c44585ed0c06164c29f82290d0625041d285ff0b96077400c835b04ee020426440198202041410780ef01d600640178150824b24942a688950c52140443989510b72084c1128723028a1b3c161843f057101ae6b0884b08a6152c4998d030c8e0dd43cc863909c212044928b31055602f45b98c3317561cbc4ae82a710aa06bc26d88451876313c1718927048e21fc1258951112600fc12186411a6a0cb449186fd0dc217e42308cc1062e147c12f806b125e320434086730d2e0be406d8659024a251438083d0835f2eac61986af022a2da44938b1d1702248c5578503123a0a8461d8c4f05c61744173808f16d22c74281891d175624cc6198d03090a34541e5892f19020bb4645856b194a2a6c66085b50d3616dc1e887391a4e10f447b880f05f600bc62d41ad86a624620b2c1d7066505461048432818f24ac1238833018e0274499835b031a249c32386cb06c224ac38288330486190414e80730e0e00ec1458679074a24943728922818f091c24288330a960dd442584bf12650196123806512661f9c447824b10dd01de0d681af02f901ae4938707023224bc2c988cd0a7d0196495803f081a08f444787051066090c320808904960cb420980650866031c244808f02ca0dd43fc87fb0ffa01dc228830b086a0b54111815108d601ac47e892282cb091c447824b10dd054642c8922818f103401f832d00ca10cc2098705047a223c41982430c82022412589230e3e103442c846b053e03f4217839880cb1c14123888f1066090c320824b04aa105443982450ff61fe43fe837503fe00fc20680890912023c03981eb072201943e1892280cb24943008923050623f43ea864305da180c0a883cb018e059403244158496223c4374413848e223c12587e710dd10263578954880b1abc48e4335866a24c21eac92f119a14a21e0c197086d0ed62db836e875709a4393433d996a0cf21b7cd030af232ec337836e872723dc1d7436f8f6e0cf63c487ab083907f6619892d061a0be43878c4f0d6a218461d893703f9013e027897a83ef07dc4aa86bf0fc2140a182c0c116721afc2348b1d0a050bfe1178937163a13a437f40c38b16030a069c00b04d2163403c80d285fb002c134858d0e4e034a17dc305124d0b9606082e485f331ac46342e798d62322171cc6b0b550b7663488c8858b0bf42b440b78e7e02da154c73f18a90a9e36c80b6854b2e8417d42a197422432146c2c516ed09e61628b7884d70aa45bb426985522de2005c2a9001508ee3d7855c84631ebc2af422f8f5e2dd2115c6c10ab5082e360858283ef09e42ad41b986de06e20f9c0110825063e11d826882f7109416e41798d9a1e3a0bac11d095505ce0bd893481eb04ac07a40d981e203620a0c76d08b104fe091865a817b0aac59882c5017a1b043a9404d96620b14155804d17560a9c4ae8497017904de09b8163124504de58e874b05522eac3608409009a2de4153895d16d20532061c58d0185034e4ae82a681870e4c15340c184f2160a05ecb7916ea134204ec7ef097d025e08a87ca80f324a45bf84db0145014e0ff84c6809b002c5bc858c809724ac015c6e102690026004892280270934088812b06e610c42d2853a80131dcc49580090faa004c14e82ec804f1eec04c84328027002438d823f0eea10c43b98097095e240c49289290026009c309856f06a21582013c09700121c6c11f87730eea240c2578925002624a4218848307ae0e9409b856108460d443ef809c8027112c1eb8606801324ac12680090026111c1b8844b125a009c004829d05d9009e26582ed124a1b841eb877109522482010c34704d5004e45580130bda159424040138012004c2658924802700241268097090624ac01082ed12e604b414e86e10dca24a408a802b08fa2c743a582a900161dbc4988aaf04f210245bc858d186600845d582ff1256002417686e10e4e257436c80b70d5e07dc4868c3b093616ac04b8013031e311c6278929022a22ac496804b0902057411781d70dca2cc4126829d0a8e2e0437386dd025a34d42418d151982325c4e684230ac2014c0268233028219d424a81f3040e32044998d03118e21ec6518465197216d418184a912422a6c01f85930c0614540f48071039e037c3878535096a009a029c47909522482015c1750d2600aa013c8f70a1100864958931012e24b4025876f0026002423e8021084625bc2b082ed0dc20a74126848302ba075c0138929049624b423c803f065a190403c80e8804f12a44904021890624c405e81150c220bb434e86930dc21b94013853b02e604fc3098053095200841ce40bd92521b841764079843e015c35e404b825e10641fe402b82ca08ca009c00912561dbc04b88ab139a175c17684cb09020a7437089250056002449884cb124a025c49582ed0dc224a408a8449053a0e94083833103ae120c18783410592) (ReplayFast.packedGroup 6 0x34544a2847b05ba1c046518127103615643db8bab05690c9e11e8c4710aa2da4215891d0b5a1a8461d8c4f128a0b746518cb90f6e0ea419387ab196a327c64683b311ed095e62d884304ae14cc34b811885ef24840898c4709b6082c2808b31167210243578253126e2e245b4891d0d4230ec6278c97198210ac4a282e7194616d440d87b707522eac12989211262044c6238c9706d634d43578d1519822da448e886711ee05143d583231a3a173c17b85850ae63202014c8cd083619542df83770e0e00a220bc00908be2334126812b02220dcc07a8235086218ac384862d08ce03fc07d86610a9e088c2f681d707f200f4458441592621c1419c80dc88270914351800904a219941b98770856b2c746b08a9b11ee323464f8cb50f560c8c4688d0b19022da415a440b8e7a1d044a843fd8d6a18221f5ca9b04a6248448e869a86fb18441be886e87af24c41b8837300310dae20c815082fb120c1eb817c82a30dac0a843c784a624da1dac7ef0f090ece5d58866874b0fd41634399830a22c20a8c12f02a10df626184230c9e031a1b0c7b70f120c9c31f87ab0d621f2200cc01908e50d5e1b9801912bd0cf649a873686671624058428f851e322a0f1cb39081106fe5c081e2831706fc0c58238850706c426d809a836324dc141418f8152063a0bec929046620bc08781b102f907260e48356863f2da40a642a5928a32e464587b7193e0cf2141cb8117120a0c152430587de219a17dcc3b01710be6619892d189e1df44a2876b12390b1e27f81388587006419c41e3926e078a15cc9370b110a86491869e853f0fd409c429990ce30f41f440978916025a148c28709d90a3608a8421018d0a2e097873a84c324b401f832d10fa0df4206883304c10a1e00486ee81730aa405c41eb8b9207aa141cb6912390956447879e845b1b843aa422b8fda1ec20b2c24b111e21ba08cc927119a046414581650a7d08961ba83eb0bda1202109c40d1259083e37285dd163a018a104c463001222d20d6ccab195a1ab405287c50f7e06b20f7c35310d107ae3c5856283c72e2405841d985ba03ba0decbab124a1abc15589370e5e02c20dcc35b07fd06be2dd80e5124106a6619892d17022c7435784b50a6a06e461e84b882df097c3a8416d8786266c1e341599a4a213c693415188060ff20a2cc970f250496424892c820b10ac04482e281d724c4319811e81ab018c2348b1c817f2cbc18240b9861a0be4044c88d189d020e118886880a724b4143805280fb15c4366852e80e70a8c31440638456255435f87e104a5010e121883304960cb43828641048a02240328485125601cc08a892300c60dd404187d3008624ac491892700fa1b2c198407d849620cc11e82470e0a090c320808900ca24ac00c80730946127c660892300c6020c4938137048a34d4623832d01d601f43d085a70172035c21c833081731e845b48b1d0e9609ac206803f06f20dd45d58485188e0fe42648223084605640b7816d0b4a230c42c814d16e634141518c33053225743978c811ac2215405f83ad061a02e40778861020901f60758b69163a1d2c135806306ea01942428073022a19341258833047a091c38282430c82022449580190946127c5d58cc11246020c4938137048a34d4623836300fa127c251832d01ae10e4198407d8992108c0ac816f0b4a05345b98c3312ba1cbc1538855108a3414206803f06f20dd462383f90446320446183ad054630cc6b0845118761bd462781d305f2180c07780fd1081010e49987f30fe2117c2d288fd0faa0a0c27f869d09920bb402184c1053a0f2c2bf82c7007601f434480d4820b24e44a240eb881a00fc031837500ca121403981150c9a020c1258833047a1c1400c84a3093e248c122890501d6103403987290e0a20cc121864101120a4420680730e5200fc4198705048619040448923065a02fc2fc86a881d70f3c37a83f909920904111842311860a8a05fc1ff086502e630083b3046d020e031870504861904032892b00320c2c0398923065a023c16b8833022a121404783cb06ea249c24f84a3048a0bb42dc857708a2117c05f89330c9a118405c893f0c36020c0de40638496091c121864100ca24ac00c84a3093e01cc4918927065a0264031886f0846132406b84390661018e493892b048e24cc25f803f0132092c4198705048619040328073124604542428089048a0cb42d2848106621a7c2fc84c90bda018c21c4099925608f4123801910661c14121864100ca33040398923065a111c6b0808f06b624cc25f824b0c522da41558b730e5e2eac598828d029a25743578b1d022a249c2428089188e0f2c04c835b1266169204ccaaf0a0602c42f9824b0c522abc075803f022a04143dd80990865041664081370b460eb449984bf0d5e2c746818b31175634d4176856b18662a6c61d8c4f05f2049400b843d01de25142a8810510850496640892f1a06212406f8945036a322c47b8ca50b6a0ed2082c127036903be640892f1a2a0f42075c24b0f3101ce00c830b048e24ac38288330486190411e824b124a2254314895110e624cc4978923124a225412286e509960ef40e081ed0a9a16e42bb81a90c9208941d38235011e01cc111864703de078c16b870703b214a420587d7045a105a063c4d5124902c65b48927108a0a8426d8b811239)) (q (ReplayFast.packedGroup 6 0x1fbc69a8477125e05140a6807511ee1a143ce407592522dfc26d8b8900e9062e2c7859505d9055e000817281f7027449a40b9800224d449184ff01f602e43f488bf03c220dc497814d8e361ec205cc92f124224c405c80d1125902e6000893501f61dec05c89211262248c28080bd0416002c5988b3907be09a42c688bf0fde144c27f871b0bb607a434286af163a094c0d88309170224dc5c485f9049a042c64b848b198213ec6af8d350902102c4968c330bda080c62e832d054e00f4036875d03960c9c23980e9043e154c23a40fb800205ca073cc3305f502e605c8921022624b205cc0b91262248449680d18806091c37c836d0da902e610589230a022cc459c83df04d201e427f84fb0d5e24c44948b7f09b6000449a88bf1abe02740b9874d02162c7464b8253126e2e2449780758416002c2c8809b061234d466089210e361f944b6840b083624b46198c5d065a055c1938314800324b44908931000208f43644001925a24c41b5892f0416000405c8b6904d62eac35789230a022cc459c8955018605344ae807518660a9c6238855124224c40cb81f30c822abc03284ff09f633043f380e70dae0a7c26c85db11ba08ac5c081b31876313c082810705ce16bc6408d61119a30cc69a8921007e2da46458ca519721edc1d48371089e0e34197836f0f1a062c06880fa81cf3204105800101722da41358bab0d5e248c2808b3116722554061814d12ba01d461982a7075a325c4668c471a6a2484498819700ca07cc32084fb198225e444787e709f2003461d82fb189e328c2da80e70e7a31744a28c8b1036327c3db83a9040224840cb80650896082401f84950c2e20ac10385150bf108066b0826106e2340c3c48617083a081c3d585390f91039e44787e710dd03463658b1c817324bc4968cc1125224c403a82871ac2237426d8b7f188e1abc54d820b124204dc01f832d124614041d28b31192e2eac557836b09062ce405c8d3516d2255449b8589123a30cc13583f3040222cc0ab8867187621543be84b9020a0b9c65185b510361edc1d480d10c66199c22a81d70d962c7407d87930f560c8c20e840d072a180a068c9a5111e24a43708511007e1f9c23c80e710ee21fc068811907361c1c2cc81790a61080613483f30dc507ee433825b046106ce5d58a9b04162ce44aa892104da06fc0c6c86110261824269407580ea24ba05cc50309a62c7456186cb0b1e1e8a03ac92d000202e449183a5103a13fc27d8075022a065c4bc8931124200fc196883303e60c4c3b283d712da1fcc2ed88cd092a19d430b82cd0d26081c0cf8429031a22c437885ed030a14cc3a7853f02d21aac0d941f3926220cc19c4075925a000449184ff125224c41b5807483b7154461984b881f72cc454d82530dd624743d28127123102e649686af0416248c2808b311672255427f84fb1262120c64b8cc1000224842618137065a0dac0898d3517562abc05c893100020dac49184ff00e902e64948b81075606640cb883307ae1b8c3b88b690c320ce432e892f190212540f98675015a340c10381171ac2063458e800d07d602dc61e83ad01720fa4651881b0b6a0c0c07d418d88ba0a0208bc207007e00243f7815d0bf20bb430784810a2a1b3c373887b0de214cc273843a820f2a6c49089450ba2316c62e891d052a1d8412d84d281f73454645881b193e0d8203ac6e1124224c4196803f12da17e41768315009e15d4121870508be20bc0338769090100a630680cc800324844978923005224a400089a5125a130c008892d126200fc3f3832d119a002404283830efe183c41588d706ae044c0c6807502561cc41d180fb0bda21fc103893d086619143d44075925a24c4042803f0fce0cb403280190c320e340f98207067d00a60008923124224b449788dd050e13fc27d803f0fce233424184130022212c11a86210e12187428a81d702b9004649883570cc900064908923002224a427f84fb125a24c401f892f119a0d5c33280090fde00a4000824d02560da43988235086203fc384862d08ce161c29b82230bda076c3e683990ead0006498892d12520d5c33287ef090a115c27f84fb06d600fc19688cd0986010c00c83390c320e3400081f30cea0d440568235040e2564307896b0c22176c29b887f10f61b9c2ca859f020e1bc427386ab07e100a62ba85eb0b3e0bb2008c92d125e248c27f80110a8a0e941da845f049a176c3f281e9022e13ec19b84ff08be0fd44d2892112620cb446684831096094418e86410ee211e418b82cd05961484383853f0d2e195c0fd870b0e261d6425d842310a20f0a008c92309fe13ec496893106d62484196892f0906104c01483d70cca027420b841500220062014c92309fe2484496892f0826117c4988113188e120c64b84db04162abc2808b311672102413484fb007e0cb466088cd026e30cc5bf80790402082c490892d125e248c2808b3116721024134807916fe13fc20989310226311c24184fb06d600fc357832d026e30cc04e8b1d04a624dc5c4828302ae215420b8415002202a403a87650052095c17b420190960944332837312be18cc3b8802916d201d45b98b890136055c42a825708560ad436585e10402153a15ac4831096340c2d685b71536082c5988b3908122dcc5c486af163a094c48e86a11876313c6b0836b1a6a) (q (ReplayFast.packedGroup 6 0x68c3008129046e00c406e82388063023c3148249046620bc0228076804701d4245811511ea193410889211262230410488eb05a20b5c1b4821f0c82008c490836909160b4410f864104ee0b5c104868303ba077c0d281a10e1a04a411b823106ce20bc02280311259008e11c862904c204b4121853b018e1a44011844906250986490836909160b4410f86410d06184c118836684b309444988211125a095e2fc813284a3087c243824986a221ba121c42310dd08e6125845b063108c61b4835503ae24b4206818484031d2c03182690e4e2eac4ae82fd170232044978d351abe23ac2fe834f100634143958b3104a624740df80b7026a0eb40738cab195a03bc3df8353053101d6494807503ce248a03ac92900ea248449180dd03e703b449641e5900a200c38a4075925201d4148892e826b24cc1bc8d051a6a079203ac92900ea248c370813483cb02dc07383ad0dd101d6497892300ea058a0f0cb89045e0ff449b41318eea1a8a03ac03d1252248c0ed8d051266311c54d820b163a018c5d580d302ba1b3c46084cf0b72082447186c711b623542d384810bda16a466080ad0aee15d40eb826900f22574498892116fe325c4968c33065a00fc2c9813110aa1a2c301847116d2320416f865f085603f434a8b73061a2cc40dc80df0eee22cc65182530b5a30ec55785b705f201d20edc4cf0b7212042f688c1041224c4056815d0d8e075c370892104060d9449687cf065a11842c9868b0b96133433f84f482ab22bc0aa41d9987a313c2a841b18d8e0efa01ec03d0541062e61d897703b100f6491803d02c5061e36584f101da24b201ec92d007905961b48064807b248c2fc803d125d036e01f888f0e761b6c49e403d9262036c491803d0256057436786c70ff2230410488df1242059401f84ff09f6223c240873b0db624f43018593040e057c499832f0a72145443d8239105214cc273814d07a905f630181090859057e490803f065a07e407e86410e4100f654d820b163a018c13480db05221c9c5c089310ff20594491815f124200fc09b832d0d5e34d464b850109f6223c39d8b310db6330439e874504a630cc036803d01d2177c04f8c5d188e06c43ae80df04b2023405685a710aa0ec45578611175606f42158c81096a039c61d85ad11ee0fa465185730f26178c2c28321064a342c1d483231a3e1bec2e682851abe000422482b082c3053c0c38921120a03a42ef808d0e1a0c3c16a415f92520a4449740db9246058c68a89311242248c2618d35163a1abc03180db1266340c45f87ef000216a42fc84810bda080c43d887f0c0624b461980ff065a04dc28084fb08162cc405e8c5d04a6076c08a815f025a04ac0ae818b17562b0c4ae82a703c205a421085a5188e092c399893d1982215404f842b125e3204104830d02ae06fc0f289330fde1204496832d040617b445f85a90892111c0be84c5021219d40b08117015a10e20f2cc3b1abe313c2c041e1924224b409b8c33054e0454598832d0d5e345454d8c9702760a740ef896b155e3304076839d0b2e311c61d85f316d2041462781b5128a0b9c47b8ca30f2616c42f184770b6e357c183849f088e010c2648d2704c60f9c1f180a682bf2484496832d029e07842d2815f049603a42ef808d061e25b402a870283c3053c496803d00da0454490832d0c0604ec14e896b0b66177c11b86c304860924185821900d2214a0edca9b163a018c35789230a022cc412989370816317405e84fb134a04dc49885f90c0603fc45f8d35192e24a45bf84db0dc225b43698b890e3a0a0c38382a716d214fc48e86970ce61a84380833b18760aa40828bab10ce330455781db058a0b7428241578d0a07a447e401f81f6007c12d40db925e24c449185f90a0213fc06d87750e360a8c24081cb02b9036e49181570a0213fc2fc893111ea08440f0812b03ca05744d284ff0bf21b844b686a3099e0a8c2cc877f0902036c49641e583ca15d42dc80ad12ca12042f6818483cb04b408a84c305da18442cf85eb054625941be824b125a07c4309817c83c3055c47a8211124617e4498813f1259072e2f688c104120934490892d065a125401f85930c82180c34581e9026203f429f81c50e4208a4213824b11f221bc449840e836708641e983c2830b2484496832d007e010c31e4157918224c44908923125225b40ab877302ba133c48185b9041212042f681311259055e498892912da248c37085f90d46057426785990b3a15dc2dc877f090224b406dc5ed11822484196803f073a04c42c9868b046a10c429f886f01b61d2435c4145822a19341ff87d90e860fe420f80cb070206140c186010e2e1af209fc49502672484196803f081a228432085168263075c2c9832d007e07a4345866a824b2e5c09f8b94803f007c00e812482430484091880a81f704c4099880a8173005400b812480eb2c7469a892916fe136c14886eb03c9000605c812f01722484000810b126203ec5d589730d5e2c7464b8935117e1fbc2898d3502ae357c54d892d186604dc01f8923155e17e46608113188e13ec27f85010902102c59880bd0bda31744ae814b0b4e2154215818b1586165c61d8c4f128a0b9c65185b500ea1d3439d8b81127a12d41cb839280eb311c54d85971876313c4a28c9712ba21541738ca30bc6018c12989371982) (ReplayFast.packedGroup 6 0xd428d4021925a0cb410185ed0bf2122c08a85a5004e18040a7815d025620bc01c8705004100964908933096e080c2fc85ed0c0624b419687ef0c220094218824d09221a141588703009e01bc0808103033a066a012c611124224b419682030bda17e424581150b4a009c01284cf025a04ac158804f0e0a08cc0188790804b169449082030bda180c0a7804100d218042d980a90c82009401040418c5224842458115049214ec2d9896d0c82019c1584035884e23e42074031812a1a4a010c0950f21000e49789231262248401189330fde01d4245817300420244047808d0bd617e40ae84b7125a17b4101832d0c06000c0568179006a01fc0438103007210c411c824d05921d8c0804003926224cc496832d096e080c2f685f90fde230424586110996004c021879101d2081c096882f0a2a181c33a811700060f92010c031125e248c4988023126605cc03a89211182122c2fc815d096e1b1c49685ed0406164c1968041125a0cb424585750bd6052430883c105621c0c021844908820464131809f03aa070c0e681c7052e0a6c010893e80830104056857708721a2c08c80570496220c131809f089200bc0e3863480af24bc3f78209045212dc314886f1126103c39288f9084e071433b84670e12088c15987bd05a501066408b1d1536018c03a892f124624c44908023126605cc5d5874b00620bf4134872712ba30cc15383ad096e080c2fc8c47125a0cb443d815d0d9e1b1c5c088c10fde082468186af1a2a34d464b861105da132c1e082b10dce2cc40218449001a2da423282530f22039c61d891d0b5a081c5578ca30d361df428a8cb9044e0c0c46a88f71982142201cc48b022a1694124869d105e0b6201ac32d06e6026408f4031925e248c0118933007a076a011c92300461b340ae4023925e248c49880751242008c048808f011a015c3b987750bf200c41ba8805042219a430080410c5e20bc24a892c806324842458115090217b4018835d06be20bc01a87290c061aa41bd81b3127a1e5a018c06b04a220ba011c921125e248c49880750916045401887750bf2008c11f812d054612042f6809b0141008e4918921125e00c43b985f9004624c403a848b022a00e41ba822506be026c04580a08073248c49780310eea008c03a803d014a097c05988050fde16e42188627041a00e2059c923125e00c43b985f9004624c403a825100d6022c41740a5925e00c43b980091abe330458e874b00c609a4011872717022abc49183790d5e320403a848b1a2a311c69a82d10446087c05288050fde34145b48bab0e560bf44ae8b3104a60fac0de8c3d07d202dc2f980e7020a0f42052c923124224bc2fc80091abe330458e874b00c609a401187271262320403a848b022a00f464b84810bda02940ae812b0d8e1b3c5d5864105fa257403b862909ba21bc59884231126094c1e48465037a04d41018044814b084409f892c80af01d4245811511ea17ac108860100ae20144018669008217e4317882f0d2619d410980cb0712180a02bc93100ea23ac1b48057046620bc01a862f0bf1028609f892c813708640d982d308460294050886f0496131a01cc92f0ee600246af8cc1163a1d2c03182690e4e320464b8bab0c1e057439582ed05fa25743678b310dce094c23280388117057424089210bf224c4496832d007e013c158861102d6072c3ea406b842204fc49640458716180a01cc1bd026900c60118921125e248c49888c100ea23d41088039100a1fbc2dc8031008a08fc0968035054617ac0a4808b06820d1c24581150c9a084413b8145057e026c035892c81171004045813f12590116491802300ea24bc47a8211192e01145b483790d5e2c746608200808b248c4988023007216e403a86110562184c24a892c8063248c011803900ea24bc49888c1006208fc02282a28063248c01180750916045449788f50c9a08444988c9700620de43578b1d16d23304100408b83ae18342a0808b0a1a1b9c11482bd081e0f6c2f3403980ea24bc47a893111d600e41a38341016604b412c40b39262248402b8277022a184c15881dd04b20f3c0b48358807324bc49888eb00ea122c08a88f50c9a0844018812d0bf200e204dc60103061f441e786f50391015e24a892c808b04b416b892f11ea08442458115023604742ba85eb02921cac01c81d70a8206ec1f08057046e099402283b8807304fc496403192420da424582d1043e190416b8277125e230439686130562148431a81dd03be1c1c06482050a5224fc1188525040e02cc0e380391135008e4908923125e230403a80230bf203fc018808f035603d40f2820909021a142f680dd025100c649189210dc225ac03a848b05a2088c03b81e5124624bc01187730012357c66084db163a1d2c005806304d216343578075007a18a426e8b31017a094c49b8b690b12026c184803082530d7c128823281ff2484011877300ea00f412f81e50dc217e4460820909021a1c34285ed09fa1f540f480ff0c0600fc49640dd847e04b401a88390e3501de22d868c806324bc05e84db0136230410488e30dc2320464b88fd0362138c0ab81bd0bb6119409a40238dc224c44608075007a23d40f2820911d61a1c011825f09fa094412c812d105e023c05683690d06184c1188232804701d44758369124223d41088023011a)))) (q (q (ReplayFast.packedGroup 6 0x24cc4978c81163a1abc001892300761d2c005806304d216345d5895d061234546818c471ac234d464b80b701ce0eb465185b11982251c2db8023128a313c6198c3a8047340c49980b902422424011401f803e12d201dc74b00c609a439384d10d8a2cc41e34039837e2abc2814037925a00dc4918698806f248401b8931000624d4012836900ca1034491801d0c8206142fc4037924600dc58e874b155e07dc1348bab000600945b480c316e624d418f895d091206e43578d611a6a325c4978c810072320458e8aaf03ee000c012893116d22dcc491803700562e045c4874b04d22eac0618935063e257424a848906b604543268379081a0da43578c471ac234d464b832d04ee00fc0218cc100320cd4251834104ce0d8c59888450a0602dc073891d075a328c43385b103b2322c2f180ef193e11dc6828cb519560bac16081d3008900e654c885b066602dc07383ad194616c4660802b170215b45d58c47192e099c598874703b2322c2f18c9f08ee19bc65a8cab195a1ab43e287bf10860d4c16d4037800624d4012836912621254490804304ee0cb458e874b155e07dc1348bab16d2030c5b9831f12ba248c244835b022a19341bc8d15188e358469a8c97125e32046608019066a128c1a08363006e24c40018935004a0da44908043092a0cb419a83410032128c320803f124612241ad81150c9a06e420686e10bf2118409f86030b6604b407e82370c26038401c403797022e2442280b701ce0eb465185b1006e1edc1d485c90ac634b468e87891a0a00c40eb815c80731bd41204025804a1b2c0ae8922804b0094494802b124500964968931125200e44998923004a092c370892100ce0cc42068921007e0cb4001893503ae05e421c860301fa03e43908705009e00ec1ad844d074e0c2c1c8804105ad00964918025111e24a412a805680cf02b4054860d0079015e43787fb1205014e12a86290ff61f0a020c523086500e66608931163a1d2c54d806304d201e45d5895d01a632044978003004a24a426d8b7f188e358469a8c970fce23744668c33054e21541d6803904961ccc218824512462abc31086e10faa150c3d1839b070e075c5b4866310162dcc18688b3194630ec2d88037189e1edc4a283a9191600f4197836f0776020a01ec921007e0cb4206801d013e20bc0994039804a223c4a840259252009405d8922804b0094494802b124500de54d8921192e32e42f18cab195a0bbc3df81fb03b100d66928d27076e1d9c42786970a6614f427385bd0a5500964968931125224844b68003126a120c196803f004a24cc0dc840d092a248c37085f908c216cc09f8603105e03f4027823710960e9c071802f01c2128c1c283910dea064401b892e804b04dc4988b1d1536000c3578d6112462abc2fc80310e96018c13480791252136c5bf8d3517561b144ae8cc116620092018c921007e0cb449a84830372103424a813f0c0620bc1ca804f074d00966818c81125e018c1298937171234546238c97108a02dc07383ad1946251c2d881d90b6e0e7c5618ac10f4a06bc2e3843d004719540f5401d807e10340fc88ec800724bc49180030d9a0572001c0031242061c03a8003003a24c449080230ff223043bc8035003a01d4001892312620d144908025015a021403b833c804b1fe446082090ef2008c46b88df111e00f4496803f004a00c4048848110be0b8436d80db10fe21ec3018411040e16f41568492806b00944994031925a00fc1968345111e0b4413982630db50096496803f065a093c1a284df0c4a256c029827b04e607e4411816710a604ac3944023800624c411e892c803b00740018075022a10842758923126207cc4b180ad0c22132c1128615018e080c13e8262803b2484366892302b9000e00181631245000e00186cd02ba248a001c003111e1fe401e8921003a24cc45f892d007e008c14586db0902036c125845b04c621fc103892302ba17e4363851507420094104892e804b237c46b8645104e1d42011c92100060074496888f00ea00f401186db0e6a116c399824b0ff224cc45f892f041224b401f848b127a098c1038539006a06040198499011a0094018822a806b1fe449988bf0412054c3ab875b092620244148676806320a40cf40258e6a24bc44784310e3614b429482f50bde05bc16a402380061cda00ec92f0006137c4908931003a04ac145824b125a256c01f89230bf2057c301401d924224c426f8023003a0094125895b125a07e409989230bf1009603a8023011a000c498833d06d2021400e829109be24844968065065a00fc4ad81f9026619040eb863b037606dc0cc84490ee1008e26f89210e5224c4011824b12b624b40ff86a9124617e2011c0030e6d008609388428007000c49181628007000c34f8922800724bc460802312661fbc10480751242248c498800300121dd42fc84b70bda080c0108921004624cc4978003096e080c49185f90bda24c4496832d026e30cc0048d5f19822c743a5806304d223043f782091a0632046238075007a34d40568577136a16cc230868b029a04643428b6917021c9c5b98bab1712257442a82a7075a0094125868d04c6027c12f802f02e20fbc21e8843108a062a012c2290c5221bc0e2889300690086012808f011a0084218893d0922081c26782ed0a2a132c3738227039e) (q (ReplayFast.packedGroup 6 0x24bc001802900161cd4491854508be10c42ed81e9119a00fc2fc810b006227244068207102e25642f68603072e14540e78137186624c45d58a9b0416003c13480370e4e25741538c4710aa340c0ae86c704960cb4131809f163a21ec43f824d19822e045578115090a13643578d3500020ce405686330c8225ac26580930dce3204598851b078a1d8c1d682530c0a213c06f84990e1e07f4157834b128212d40d485af0576062447b8c8b0b6e32941b78d610022045a013c2b70565004e4a285d101f6096c01d40118b8a1462005c0030052042c4978031124624c401b8951001602ac056863305da188c14e80268017004449780030052248c2d2810b006200fc498832d022a1214466800b013a111c25b85f909921a742f6839d0d1616cc301802d00e2020411b812b0099002e6b08931000600a40858b690022128c24f892f07ea00c4491854518661abc54d8bab155e003459880371702082c59c895516e62e240248c3b188e09a4393895d10aa313c0838039026e0a9c0828951112634d4660800b053a077417685770faa117c01a824d0a1e17e424086c70d9e17b400981851a0603ba005c931000600a40858011125e00c44918545001a00dc4a8832d022a1214005804306320b3416582b1088a188a026c02f0086098a013c2cf043e184c1584011800600a4085892f0062248c2a28931001a00dc4a88115090a0044056863305da0a7400583510c810046014892f0006248c2d2810b006200fc498832d022a12144668011013a12dc2fc85ed0d1616cc0138601010204ac1614011800624bc0858031124624c4008803780060fd42a28931119a00944b688fd0bf2117c2ed81e90cfa080c496832d0d1614fa01ac45d097d00c6496892f000600a41fa892912462abc49886e112d60cb42fc803f0b661a2c1ce81370fa60ed46b084db16fe311c54d820b119a34543578d3516d209ac05180370a020b1c2058b31102e176c3f981e9016a0bb462e8b1d0a7e19ec36386cf1756163c2d382530c6200d44ae8cc1158606f4018839f0be6320468181d90856039c1e8403787ea15143e985490dc2233427e80370aee1f542e5845f0bb602d4240853f0d9e21ec0674011865a24a418a883300210126422818d0161011e1d685ae808b074c1ce404186e2087201bc9230a921042014c931125a000c1b5810a804724d447485a080270edc0ac878308dd002e49481970eaa004a002c047051a0a7417640038006058c49140039262000c496824700160cb4011803f0806248c002848b02ba000c25084a5025e075c3668160800b00140b18922800b0014001800b125a008e0978028800b24c4002892e802b11fc0888288800b00544918929026223044968003048e079c2eb8023025e0fdc01281e512ca16a400281f107fe095a014c0d11261008e00a8929052224ba00ac935000624b420c81511261003e10782aa80172484491856b0d9a14ba001c00300be248a001c003126a00dc244800b124624c41a2800f000624d4498800b068a248c01b8489125a008c046805d00c2170c00a824f01da00fc196847f0c2602b40878041079600ac0144015800624d40058931068a24b411e804f006e05ec0118489002a006c10a82e905e21f4404685c31046248c49086cd0ad600ac02081990a62184c41786e5009209fc0bb400f89d6003c2108221022a04f430f83710c920114429816d105e248402480af0c02099c0bb4023800624d40058931068a24b411e8923006e1224029824f01da00fc19680ad0152132c02689330fce015402b8053125a000c49a800b01da02b449184cb006e04ac011405784360bb414e815d03ae12042f6826302fa180c13d827d034e04ea02ac92d001603b40568923099d0136498824f06d20132029c92312421b340ae404f92620cac24f831a804724c41a28489032e1084110837300460f3428586f6809b24c40c780ec808b0d1412788528083023402a863480770c04202403985ba02241734037924624a401589210dc2002c49680ed015a0bb2012c0f101e623f2005c00b00be248a005c92f1866311c5d58b1d0e96002c4918267055600ac1d5895d10aa01341538b8116621abc64b8025155e30ec2818c4f020a2da401b891d0b621df41738ca2806f002c01b89231982340c2db8c471866000c5d58267166200ac15580251876313c58e8aaf0a061d2c1d5895d10aa2e043578d611a6a325c5b4891d0efa0b9c65185e3075e1edc3c4841d0f5600e465a8c9f1916320201ccc33125a311c6558cad05de06b43df8c5b03dd00963578b1d0071002e49780371266002c491803b16620094640403b80a6132c24785750861009655789211a6a000c6b08bab163a1abc01b8a9b126624b46198923007625746608b6900c6094c49b8137054e0eb46818c47192e0ccc61d80e7189e328c2d885b7004a2b0c56087a5024e03942e388430caa0a92012cd030b6e311c64b84f7036a1df464585e3075e327c3db88f70f12316c20e81ad0f59008e1b980f6801b22544a8400b925a2abc01b8933163a1abc54d8003126a009449889211246018c5d58489065a00fc005800d0022128c24f80231662140444a86c50dca132c4a881bf0aea15dc12583010862117c4a781d10bda17e4304860302c205ac0844023963a018c3578253126e2da4199400b806e) (ReplayFast.packedGroup 6 0x9bc0e9803a803724b42068721009a064a00cc92b12460004012892d001215dc2ba80ad1a2a24940108931065a330449789331a06117c27080ed125615dc2ba845f163a24b401f80010ad62a6c01c89250dca02b409b8c33165e2eac623889503820b7c24085e50bda11842fc8037013e098c2d9895d032a00bc00d82a7190210f417d86b3002a007c64b84d9003100960028922801324ac49185770aea15ac00089250dca02b42428021125a24c4196892f118200242dc81630a1e13840eb8439063203ac01f85b304be1f0444a850100e61b6c4ad809f04c6081c01782b3046e07d40bf803d028e245a00cc047080e004e2db87b70b9221ac00c8035002500864958001124a00842658922804324ac0008925126224b4123832d125e02b41bf83ed07f6129c49a88c1007e256c1038923000a16e427985f902aa01b40194013802609c200dc92b00022cbc58e8aaf0a0602fc4928bab003500763598c970049006e5c08040802f005c00d86b5087a06fc00e802b0f6d000e6198c47165e00e401b895d10aa2e04494892d00620c340108002809f24b402c892d065a00fc11e83488093249444a89230e32192a00fcaaf12462e04489801f051d00ce2d98032807b04343b183c500f6052a012c02b0246325c640892f0ce2009401e8654802b320417d802b008a0052015cc8105f61acc640892f0ce20094015841a800700e4597892509a6000a020c0410189000e00186f312150106020868f1215010655781f703c2248a01dc3cf00b500c64ae80e7008200ea016c03104f100a60248278804f0ae405840238ff60b7a008c0111032009a00ec86b0052008c01a801c802b16dc3db886b0052005401a802c809b24b407c838f02bd00c610580310071012605f80c103c500566968014806b34b401a40199a6a0062011cd350045009e1718026808b0eb4013401185c616ba005c01105fe002c01c40439242248c495856b09de249a020c8611089000e0018b8880230ccc27484b1163a004201ecc9f0172244a01dcc4712ba2154073830d108a049438740398416035201bc2790e4d007600e82708023004442240359a6a12ca018c6af0f6900b600982708057327c090891280171abc00540298f121732013cca30b6100966518cba8047357c25e401d9abe15ea00ccd61097900566b0857c802735842bd4005800a24aa007c00f12550046001823a800f03cc0ba400380c608ba000c003000e24d4000866d125d000600880011266025c0038935124624bc00185a10ede0d3c475801d0172082c0088001126623d42468803003234d42dc802317021abc62383791abe33046828bab02c60054265875f163a09a43938b3118662574129885500262da461d891d0efa00e4077401d800224cc1058011124624bc003893500061dbc1a788eb11ea16842468803003216e447088d900462e043578c471abe33045d58163002a132c307815d163a09a43938b310d9e094c5b4895d11aa004c48e875f1902039c623893306f2341469a80ef03b2084418240198006151421888630f0e088c46540138b72132c0b181bc8023000c00389290dda24ba003c931124600440098005125a00044998165081a001c1b486990bf20612009c92d126200642518001126600441b4827706b612144918003065a1254021864106320b2c1a083f900261b342b5852e80330004499801106d224b4498832d092a006200acb1d00c50046491892f1262000449980031252004400e80a90cce00ac0eb86cb002a0c4401e892c802b0054089892c803b000c497892300220054076892c802b24a4478815b0dc2151406c87d3111e1c7c21883d9065204e40a187110be90046496800112660de41ad8d1512621abc49189290dc2136c5bf8003125e15146608d05026e00fc206836b1a6a120c0dc8495002a311c05d800f004a2eac1058b1d04d21e545b480791ac22dcc4ae88b3016e2abc64080e7075a0f440ec88670022037c07e85f90325004e06b8045079d004601d891d1536140c2938b308003000434c892280170b944aa40058d960572000c00b0496000c014810b1262001400087e7111e1cd4496803f0022001c491892f119a151414f880d0bb607a4103882d0a6d00460148001125a00fc0058735111e000c0858931000a1f9c25f892f119a248c2a2829f101a256412685db03d217e410385ed030a20b428a400b800200a44478950800f24b41b4801d0c81001600080031252237449789230a8a10c4494800300021b8446e81410faa0bb2000c003000224bc1fa89230a8a01f441f8234800324b400080071246002c0018931049e042c0208613022a121405480ad0c66190410b882f0996001407b823705da0a74116400b81da0002003c92912da03b4000c92d125e00c4491803717022abc00180290a8a042c4988bab022a121410588cd1a6a0cb409b803f1866002c12589c90e6a10c46608959101a117c12688170bb617b443f887b040e17e40ae800f04c6180c36382690e4e0e5c4ae8d030a2a0a9c000849f0946004405686330c8225ac30880930dce0f143b1884f07c62504053825d019a0f743e8870700a2001c3c086ab0a7d004601f832d04c6027c58e8c33188e2a6c466839d0b6600bc6408b6907de10f41d68b731712211461d80e7189e004c0778d610ede082447080268003))) (q (ReplayFast.packedGroup 4 0x1c5b48651108a320435982fb0056004400940078c52200c395400592560004492800312521b7c4968931000a24ac0008925000624a42f280070012248a002c9331246012c002840d12b624b401f832d12da17e400d4009801a1ccc3e14007800624a44958001124a17944968931065a248c497893112560004492896d0f860dfc2538006800700844958001124a000c491834d12561b9417687c30aea008a001c92b0002249400a892d12620cb405687c1125602b40058b1d125a00fc4978009126a23040108d1500022494498832d198204dc6198b2f1756311c44a86db12461b942b585750aee0ef40e0800f0b7217e42308a9b00e6118c28384e10b66094c49e8685192e027c131801b032a00dc0178d03190206fc557895d046e000c00e82a7002e011418140158996248a005c16312450026004892b000224942658922801324ac491856b015a24b4498832d007e00641ad8277001208f432986a506321894251804f0686007a004cc33125624b409b8bab00022cbc491856b153600b4004803900320c7c4ae82a716d20de40128b1d04a624943728d15004233044988c47112a07042a680310496138400681ed1a0a325c00a8027155e2d0c2aa800a806324ac0008925125a103401f856b0dca02b4498832d12b617e400d401f84ea) (q (ReplayFast.packedGroup 2 0x10c001892b000224b40028929124a1b7c498832d103e1f02002c003125224ac00080050526248a002cc471256000c49484db16fe24b409b8c3300022cbc4928bab1a2a00141258895125e24c4660824712462abc02482f3038202fc0148c9700f225741538855000e24ac000800d1249001e4998d0506f2) (ReplayFast.packedGroup 0 0x124e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080004009000000404000000000000000080009400000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080004009000000404000000000000000080009400000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080004009000000404000000000000000080009400000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 82, 84, 87, 103, 170, 178, 204, 207, 218, 235, 250] 0x400080004009000000404000000000000000080009400000410200040000000 hsat ?_ (by rfl)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j10.mp hpred)
