import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3346584d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d432855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622bc48831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1be2844f897) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de37c678cb)) (.fork (leaf 0x1021c437851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762cc5583b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea35462855)) (.fork (leaf 0x14624c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x72064)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728a9)) (.fork (leaf 0x15629c51883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xbf57723a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1622b45588d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13625c49883) (leaf 0x133836))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x102a03) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb6565234)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22644a889) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1962ac45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x19222424809)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x10f1a5) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc6d8623e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1762bc568ab) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a224446889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722dc4c839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e22c456831) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e25c4781f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb255d2b8)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61dc39853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x17e2dc578a7)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3646b897)) (.fork (leaf 0x1922a444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239c64869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc357f23c)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de37c688cf)) (.fork (leaf 0xde1ac2782f) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2b45282d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021fc3785f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x85)) (.fork (leaf 0x1e62dc59893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c48821) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619431843) (leaf 0xba56d236)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de39c678c7)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15e2444788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xca58d240)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da374688cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x122894))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1d22c454889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646a899)) (.fork (leaf 0x16224447889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45b839) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822c456891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1be27c4d897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61d439863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23a473869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13d84a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xc157b2f4)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1de344678cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2c45688d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a626c49883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62f45d89b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e636c69893)) (.fork (leaf 0x1021f43683d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x104147) (leaf 0x2023e460881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844f899) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb8569236)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ce394718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba354668c5)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e29c4b837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e2bc548a7) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc8589310)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1da1b435865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762b45588b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x101153) (leaf 0xba15426845)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e43b869) (leaf 0x12b826))) (.fork (.fork (leaf 0x102145) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c718c7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb4561234)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2ec568ab)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15623c45883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x18620c21803)) (.fork (leaf 0x1722dc59897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc4d82302)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c4784f)) (.fork (leaf 0x10616f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3646a895)) (.fork (leaf 0x20220430841) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x4f01e)) (.fork (leaf 0x10f1b3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1101a1) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xbd5732e4)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc2a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce38c51863)) (.fork (leaf 0x14227c4d897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda19416825)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c6786f)) (.fork (leaf 0x15229c52889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x121812)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a23346288d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d22a452889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x12223c46889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb615429843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c4568a9) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea39462865)) (.fork (leaf 0x1be2844f81f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be33c6584f)) (.fork (leaf 0xee1d439863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622bc5588f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x79072)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c629c51883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a625c49883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635c69853)) (.fork (leaf 0x1021f43a86d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x2023f478881)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c718a7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11b806)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b22844c889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc5b8b3)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2444688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2dc53897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3946686d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758730c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346284d)) (.fork (leaf 0xda1ac3284d) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15e2b45582b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1a228448889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0x104177) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x110a1f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2bc5388f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be35c6785f)) (.fork (leaf 0x13225c4a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1ee39c5b8a7)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x13623445883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12620c09803)) (.fork (leaf 0x16a2944a835) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc3d802fe)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be3446784f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1da2f45682d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235462895)) (.fork (leaf 0x2022043f861) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x87)) (.fork (leaf 0x1e62ec59893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f821) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbc5712e0)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc32835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc56831) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a233c668cb)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646b859)) (.fork (leaf 0x15e27c4888f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xcb58f240)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b435865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224446889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1722dc54839) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc39837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e22c456891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb155b2b4)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2c45788f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13583a))) (.fork (.fork (leaf 0x104159) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15226444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2d452835) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11e88c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2c45682d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda1ac32863)) (.fork (leaf 0x1f62f45d83b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20238460881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f891) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb956b236)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ce39471863)) (.fork (leaf 0x1b627c4d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3946a8c5)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44680d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xba1540e815)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x120890)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1762bc5588b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b634c6585b)) (.fork (leaf 0x13625449883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xea1942a845)) (.fork (leaf 0x17e2f45d89b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x105145) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762d459893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a844))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb5563234)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023846f8d9)) (.fork (leaf 0x1422644a889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1722dc5a8b3)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15626c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1322240c809)) (.fork (leaf 0x17e2dc59837) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f88e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021c43786d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10213d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762cc5589b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b23544a855)) (.fork (leaf 0x14622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5d03a)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16629451883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd219431825) (leaf 0x11d80a)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c234466891)) (.fork (leaf 0xf21d432835) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c457891) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da39471865)) (.fork (leaf 0x1be2844f89b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4788b) (leaf 0x131832))) (.fork (.fork (leaf 0xc214427811) (leaf 0xea1941a825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a453889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xcd593242)) (leaf 0x1ba3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da344668c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722a452889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2bc4780f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722dc5a839) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d432835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c4568a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1be2844f88f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12689c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62ec5989b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18624c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7506a)) (.fork (leaf 0x16a2cc52835) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c72869)) (.fork (leaf 0x16629c51883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0x124818))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0x16625c49883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2ec5989b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e635c69893)) (.fork (leaf 0x104a07) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2cc51833) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c718c7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb6d66234)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1722844c889) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2cc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc758723e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b435865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63d479873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16228448889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45b839) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635469893)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb2d5e2ba)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de37c6788f)) (.fork (leaf 0xe618c29833) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be35c6789f)) (.fork (leaf 0x110197) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1de39c578a7)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c63897)) (.fork (leaf 0x11e23445883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2d452895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda19422825) (leaf 0xc357f2fc)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be3446788f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2b44682d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f821) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbbd702de)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1cc32855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e639471863)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2444788b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xcad8e240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1d22e454889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224447889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x720dc1a833)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d432835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822c456831) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb0d5a2b2)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e2c45788f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2d452895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11e80c)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1da2f4588ad) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x20238440861)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021f42e83d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c460881)) (.fork (leaf 0x1762dc59833) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c638a7)) (.fork (leaf 0x14227c4c821) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d439835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x17627c4d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da394668c5)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3345686d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x120810)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215429845) (leaf 0xda19426845)) (.fork (leaf 0x1f22e45a899) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762d4598a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239c718a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x17e2ec578ab)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19623c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12222408809)) (.fork (leaf 0x1722dc4b837) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11f80e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de33c658c7)) (.fork (leaf 0x10a16f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e2644b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3646a855)) (.fork (leaf 0x12622c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5b036)) (.fork (leaf 0x1722d4598a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14e29451883) (leaf 0x13c848))) (.fork (.fork (leaf 0xd219431845) (leaf 0xbdd742e6)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c48851)) (.fork (leaf 0x1ea1d439835) (leaf 0x129822))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc54831) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14227c4d88f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646b899)) (.fork (leaf 0x15e27c4788b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214427849) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b8b5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a453889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x121892)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a23346284d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722c454889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235464859)) (.fork (leaf 0x14224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45b899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1942a835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622b454831) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc31853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622bc5388f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x1722d452835) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1c62cc51883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x10616d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1da2b45582d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16626c49883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021f43685d) (leaf 0x12c828))) (.fork (.fork (leaf 0x101147) (leaf 0x2023e478881)) (.fork (leaf 0x1762dc59893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1822844f899) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb7d68236)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439865) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc5d8b3)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2444688b) (leaf 0x130830))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a3144684d)) (.fork (leaf 0xda1ac3282d) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b4558a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x20230440841)) (.fork (leaf 0x1822e45a899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635469893)) (.fork (leaf 0x106a0b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2d459893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1be27c4781f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11a804)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1622bc568ab)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be35c69897)) (.fork (leaf 0x13623c45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc4581300)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de3446784f)) (.fork (leaf 0x10416f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x10f195) (leaf 0x134838))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235462855)) (.fork (leaf 0x20220438861) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd214424809) (leaf 0x4e01c)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbcd722e2)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d439865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ba36c668cb)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0d416825)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2bc53827) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xcbd9031e)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43584d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16224446889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1f22e45b899) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622b448831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1be27c4d81f) (leaf 0x139842))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61dc39863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622bc4782f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1358ba))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19226444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2d44a835) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23a473869)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c6384f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2b45288d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2ec5989b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5)) (.fork (leaf 0x16e2cc51833) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f891) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4d88b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be35c678c7)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2444788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1541a815)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2bc538a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xc9d8c240)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762bc5582b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f636c6985b)) (.fork (leaf 0x16625449883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43a869) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10c145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10915f) (leaf 0xb5d64234)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023846f8a1)) (.fork (leaf 0x1722644a889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2ec5a8b3)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19626c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x15222414809)) (.fork (leaf 0x16e2cc53897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc658523e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62ec598ab) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3746a855)) (.fork (leaf 0x18622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6a054)) (.fork (leaf 0x16a2cc52895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c629451883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xea19431845) (leaf 0x11d88a)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234466851)) (.fork (leaf 0xf21d42a835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e22c457891) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea39471865)) (.fork (leaf 0x14227c4b88f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc5a899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a453889) (leaf 0x140850))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xcdd94242)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11be55e822303320852236c5f10cbd11ae3e688d888d323845b988de88c729bc44488d888c3183c219445f80122a344f98a6b153d11765218a63089d116e38a844488a71dac3b68ad088a321745b88860889f28e45c18a34889b2adc03d8223016d111e4ba8977050d111643688670525110655e81ad029e083a21fc30b11b229ba21ec4eb10da208221ac8e9086910ee1bf836508730c44189827e886f299c3e389cb135d0fee1fd88c9086b23b414944338be225dc2e4442d8cd22d4c331442781b2036c1484425875e25cc56043fd873223a447143fb957e231410588c8861b0c341fcc309060a09fa1b9c07101650c36161837285ef0c3c186827e85eb0bd417b829087d73cfc7a7432b8656366a1f4c32b1b310f6e1958d9687b30cac6ca42bd857a32ca1ebc2bd19610f5615e8cae87a30af465643cb857a32aa172c2e519490f261728ca2878f0b9465043c585ca327a1e0c2e519390bb61768c86877b0bb464243b985da320a1d3c2ed19010e961768c7e86670ccc61643a3866630aa1d0c33318510e7e1998c2685d70bac607430386062ffa1cec30317f90c7e18f8bf085bf0c7c5f742d797c20b5c16f8bd287370b5c5e743959562177a152cab305490a565578294871729bc3e789ac86e70ddc1b243718cd22cfc333435d88660d5e2f5866686a719b42ea863e869f16b42d78ad08673033c55c432b9b1e00046c8430184ae17d437742ed98f60ab463e42e5993217dc64d42d999122bec64542c1996a185465b42bd994e0ac4654400b9862002c196833318c60af460f8c2d187a002c6328c4318990af662a8c53182a2bcc60b400b86720d3c1998c2f065a30841958c130606301418082c105b20b9417682bd00163d347a58b948017002c5d142bd857a2ec2176c2ed17750b961728bc885b30b645ec42c185822fa2180c30117ed0d3e6188c408673310c62842d785ae2ef414e8bbe85af0b5c5e0433398460abc612432d85d60cac60842eb865a0ccc17582df05ae2f8c5f28bdd17a22f4c5e68bc101fe2efa199c31f17e50cb61818c0086570cac18f830117e90cae1818c02863f2fac0018bec86072fe41558bfa86030b041758be685830b641608bd685b30b9416c8bc685cb0bb41728bb885db0bb41808f4b1e922e4a180c00b17410bb615e8bae85d70b0416f8bd485830b641608bc485b30b9416c8bb685cb0b941758f491e8e2e42175c00b173d0b9615e8bac85bf0b0416b8bc285830b641608bb485b30b6416f8f471e8a2e3a16fc00b17390b6615e8baa85af0b045d982d705b23d0c7a08b8a85b3002c5cc42d7857a2e9a160c2c105ae3d147a18b8c85af002c5cd42c197520af65598ba480172abc5cb400980122cdc00542b980122cd400542b780122ccc00542b580122cc400542b380122cac005400780122c5c0054005800a2b8400342b1800a2b7c00342af800a2b740034003800a2b6c003400180022b6400142ad80022b5c00142ab80022b54001429d80022b4c0014293956a2ac4566429195662abc565428795622ad4564427f955e2acc563427780162ab4004427580162aac004427380162aa4004427180162a8c004426f9536002a136ca97001509ae541800a84cf2a040054265940a002a131ca03001509764b0800a84b7257c005425192ba002a123c7e5000d08a63f1800684331f84003420d8fbe001a105c7dd000d08163ed800683f31f6400341ed8fae001a0f5c7d5000d07a63d0800283cf1e7c00141e58f36000a0f1c799000507863cb800283bf1e4400541dd8c16001a0edc609000d075e303800683a7181400341cd8c06001a0e4c601000d06d62ff8006836717f400341b18bf6001a0d3c5f9000d06162e28002830316fc00141738ace001a0b6c565000d05ae2b0800682d3157400341678ab6001a0b2c559000d058e2ab800682c31554003415d8a52000a0adc52300050566290800282a7147400141318a36000a097c517000d04b628a80068257144c00341298a22001a093c50f000d049628680068247142c00341218a12001a08fc507000d047628280068233137c001411789ba000a089c4db0005044626b80028203135400140ff89a6000a07dc00709a2001207cc007099e001207bc007099a001207ac00709960012079c00709920012078c007098e0012076c003098a0002073c00309860002072c00309820002071c003097e000206bc003097a0002065c00309760002063c0090972002a061c009096e002a058c009096a002a057c4ab0011028624f80088137126c00440998746002204bc2b90009025615b800481270acc002409185620012047c2af00090236156800481170aac002408984ee0002043c27500010206139800080db09c4000406b84de0002033c26b00010196132800880c704ac00240618252001202fc0fb0001017607c800080b7026c00240598132001202bc0970009015604a8004808b02440024043811a0012020c08b000900fe0448004807b019c000403b80ca0002019c063000100b603080008053016c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xb2616482cf04fd1e2e53886a90c9d1e0e15184628edb0e0c49783668ed71f3c231476995260d8a33acce70cea33a2254c4a915811d961d6827e81a3034455c44e3853a1fb427f84e28e8f2adc06f80b486af19b41ab473f885a194c33882928e73240c4848ad08e67101c56146c78d8e2f7a270c4e11e251cc62708f1087430e8462f46bb8d76302a350c6a118311c9655f87b91276231234dc1970d351c7e0df8afd03851c6e55f83830f72233217ccdff05f2380234dc2ab06121a6a381cd370e0634e2340ce5111de394a1b5c3f906f60daa0c4c68103120a4c00282908e3335d412b8d728e2f351469b8d3916291c4e6ff886f1c011c3e2b987508e131d8c3a946eb851a0cc2372c43908c91b8e299893b0d23111434882928dc329245218ad08dbf2b04146848707bd1b7647588e715a11b6655b80bb15ca02da369ca3711122afa368c54b08f51b3e274881c84af1e0c55e82570f1a2ae2366cabd044e0842365c1af035a09fa364c54b0b310d0e2fa865e865b04fc10842ed821e17f2092c125025a206a175c34311de2afa172c29d09c50b662f686fd0de10af6449888f050d002e16c86c9057a0b941818c9705da002c61882eb1872310c625400b98860cb46268c61001631e2364c2c119810b666698cd10d920b6466146c98606324c1e483d7077b0b0465f4303877a1b241d08c6106060cb462746c998ee0e8462e8c5318aa31d46348af518cd0e861818c4318950c7e16b8c3486070b5c1758c3a85af0e8436486cb06060c7c36382d68d971aec60646c98d42306a363cbdb0a062f72362cd81000e360a361cdbb000a36f2360cdc90fde372a35fc6bf15723a041cc8e828d7f3a044ac8e828d7b1af45608ee313ce3b9235ecee308323b92270c4e11e1e293c78644e1958213821d1cf2f05723cc2199cf3700123ce2196c2eb187e0ccc350832d183d0bae1d186bd0d760baa35ec6a118391aee6038ab700fa302235ccdad0fa236ba35bc5f50ef21bd2101cd37040634e2350cc150a9e305a34ecdf91c1a383c6ff8e011be62c946f5449b8bea1de424d469b80e601a234ac5eb0cc91a463d988248d1f207c41284eb03d60a4a345c939126e2b421f6cec707da3b22343c6630ca604bc1494655957e19545be88ca8cb72b044c68b6d131d195e3288717097519564618abe8ca7197c0d886628ca31c6438d84448c9f28c45be8a388c9b293c560464b8efe1662324c39306cd191e0c6818f04fd191652589671475190e3e788e28c6b109c14880370179083e55e81a1029e0934107463388fe07d40df4631831e01a2317cac1082e0eac1ef462b876e0ed413f462788221074567462592b22ae2311cab90b3a058c2cc4621918a2afa305c98915811826471855511b1181e0f982908c0b01ec05946039d8e270c7644601920e242c14945ff8cfa2b422fec1bd15d6070220cc419158517ee561840716461002212c425080117e61498005084d1796346868915a1125e45484968bbf1fc414345dd938e2b422e6c5f1050d13867868f0f09c2294c55f45c7957a1dec35487568b8b23fc47c82928b87121c19845c18bae264a2dfc70f15a116f63e285110b7727144e58ad08b6b12fc51845af99da340a2d6cd3703ee34e22d4c60f08d9169e4a68928893317b424c45958f660a4a2c8ca6f1142163e3e6858b91c62d0c46e40d381a62ae22c2cabd0c221d6a2bec8cd157d15ee4fd83fe8af31f3c4fb84aa8acf238c5a288e08acb1e1c2a286b1099908461088abc87e70fcc56745638c2e15862e885c887ff2b0c1ff8b2d08050d76218835c8abf0ffc561455d94de111c4d8455b82c205a42cf45599dee0ad477c45579622084206acab9049a03522aac167095d154e7638ec913a2274c149450f8f9e29bc28745519572096406a454d81aa2ae229bc2930f66233229ac94908d114b63c3878b0671033e55c8af1019d14a651a8b671475149e1b38b2706c512e62fa84b88a4b388c71c45239d1a0acc747451f9e32147a290c4451045135e26b8f228a3f135c79045098a122afa28ec9bd13762b4223bc60f0be211da28ac5150b3d146e10682291035084e55e8213161a127a28acb3b0b410a3e14785148a2f29c42f689ac8a2b1ef456045138c76072431c4511935e2e244d944dd94de1372287c4bf11b1143634d85c8899729e4265450b94de11a40fc816b0525142619a8b1d066d141e30887710a0b19bc33344e78cde19cc56844e19e1a122478744df90c62cfc43044dd8f9e236226dc81d16ea206a26cc8fb15a1135e78e82b71e3d13562fa89ac89a71e1c26644d18d6a1acc14344cf888e28c2266ca71099717d437644bf914612fa264c75516ce1d6a263c1730525131635886ad050d05760ae828689871f242f7828689832af40d2849e897f228414344bd8cbe2d5c33044bb90d221ac56844b994e227dc37686b10d5a111c14387cb13590a963e982a482db05b414944b78c722d5c31b44b583020a1a259ca6514da2b42258c3e3163a0f92257c247052512ae42d8b7510b112a63dc8a4b1311129e1098abc87f70fec55f44a5888e0e2a24fc20f15791276312862b06e1126e354849994e21bb224bc8a7050d043e08785dd158112561d7838a89270a4c22287c310c107e646c81f911bd11ee53986ec88ef0ab435085cf0b9111c634186890869) (ReplayFast.packedGroup 6 0x2b043d187a90f6a1764149491f92d225ac143491d8f5a1fe248ac1490ec618543ad4911882a240a487c6f716aa1bca486c2230316086a485c9bf13820a4a29cc5390a5524260cb8195118d122623c84891465241e16180309207100458287bc8ecb0eac3b24605956e08c430248f98ee61d8426448e1805e04dc01548d3835606a413f411b82361f5a0bcc17902fa0a42466c07b0661122652784891581232e4b38425082a2b02018c031029600aa464c56b0f310e261c4893b157d231e16882d304fd23164b78971050d1c1625d87050889230e4b788a98f921fe2453c1e503d226b244fcabd0c221d8c3ac4893957a18742bb8796911f01dc05b47099c5a391a361ce2d1c811b067028e1a8d7b376c6f743c79bb637d21cfc39f078d1aee69e8d528d7334f46ac467b8782349a2e9cd111a4d16e66888d2c8313062466f4563998e337a2acc18919b114366638cd889470f2c3618d3e87970f043608d2887830f0435e8d1287830f0435d8d0487830b041e58cee858306241e08cda83130e941608cc8829b052455e814d0e1101a61558071034601a20c3c67b030e0622250cabd0c3a1dfc2b7875087d7186c4b582ad0be2174c286439b855a25c4359856284c32a542dc423f84c208fa1a6c4a306990aa625182a88533128414c423d894208f216bc2d718b20e6c35c8c6e874b0b5c1d283eb18b513862ac84e08d8f156436346bf8d7e1b1a440cec51da921f67618ed490f33b1476948779d863b4a439cea31d6921c67518eb290a739c41f448319c9e398a416ce4d1cc5209e7278e609033393473048179c4638ea40ace251c71204e6fd8e10902337f4708480f9bf6384a406cdfd1c2520261ec8de68657357c19548079ac20caa402cd351a91200e6998d48900334d46a547ff9a163472005c00b19f51cc60058cf885af1cc416b8c368e6330cc62443339e4e0cca1ebcf2506650f267938f2a877b3c9479543038606338a1cec30319c1002e181800b19c90c7e1ce8cca86071cc41de83d707920c7c1818c948e630e746674719873a3332199cf290665135e78d84d689c33c2c27046c79e121382362cf050e61156677085588d7f3b7c2ac46a19db61a821f4ce7f07d10f6e73e83da8a4739ec29186bf1d0d148e2918e9287b336ac1ec43d59b520f521e8cda707a10f1e6d183c6865735c419543c59ade0f121d3cd6d074d0e7e6b4839e8d873494360cd0f0d7b340435dcceb0797335c1e0c2c119890e96636839a85831ae416083cb0782323463583a485830b0465c46b998ae0fae6198c4485bf2f3416f43a397960b7a199c3eb06660e8c79a433386663cf21f5c3eb0d720e8c79946b986663cea2acc5591dea1af477545598ab23bfa350c6a11de61af477446a18ab23bf21f4c3e90d7e3a2a1f4c5231d2d0f6e1ed86bf1d110f6e2918e9487b30f641ed86b91b710f6e3618dc687b31b046ea43d587aa0f6435c8db687b31b0c6e243d58d82374a1e8c3d107aa1ae46da43d58d86370a1e8c6c11ba10f1e1e383d10d7236ca1e8c6c31b810f1e3608dce86570cac1e387191afd0f1e3628d8c878b0fa41e287191af90f163628d8a874f0f6c1d387191af50e9e3628d88873f0f641cf87191af10e7e3628d86873b0e741ea831f19220f1a1cec2c119790e6e1cd83d1078a0e9c647439b858232ea16fc39f0d421aec1ce82df07361b1a1d7c3af12da2b02369ceed13f23bba2ffc8eb11ce17fc21a464388ea122c24386d28923124432146318556021431840fd855a051408d80fc8ffb088408681c08f4b00043fa87cb0f491fee55e813f0d991c6e1bd871a8a5f0dec55f8a4b0e3514ae155852f0a551a5633686948c4b0aac037806887331fec1cc86248ff724341b4456185560214034451b957a2a4c38744ad834209340a7821a88c30ab42b04433855618c2180c24d0601106e156843287730ab42304229841a08a41dc851a842b2af41088b0304290ae61be82b9083612b21f1cac1011e02541f140cf819e034a2adc55b157112c62588ac088ef25dc23b44c989922af204ec2af01391e56003879486630cc455f47f980021e923f3c2b5140d1f964c58ac08fc70adc54247e1800a1f9a3efc2b9095902de05b8ab68eaf1d5c55e47538ea62af22b4c2af0ad11f764658abe8fb7231c55f445f9296117a13cc00104f11f664648abe8a33000c28c42b3856625921efc3df15811f5e15680fc865f0cbc55f4335866a2afa19bc337157d1836158860c8fab0aac03440bb81762ada059c0b3156d02d605a8ab6817302e455b402b853a00aa1f3c3e715810f761ee8ac08fa70f8c56043e187c22b021f2c3e51581110e15a8442880f101c561440188022b0a202c4051585100e2018ac28b930ab42e44269800e09a23dec40915851ec64c68ac08f53263c56047a393222b023d0c2b915311e7e0048a9e8eb31d6455e479d930e2b02066c0cd15711e6e10a8abc842f085c55e459f8b3e2ae23ccc2ab0a55168e2d18ab88b33166455c45a18b422ae22cdc59b15711d6e3ad8abc8b3b167455c47558eaa2af23cbc75115791a8e15686a30b9217ba1dccb7710410e8656089e3149e182a18fc3b9074231c46398c6918ce310c55b80e118a631646238c31063d0e861d08c43188e30c418f479383161e46126821a8f1b39442e28e52859f2af43a98b5b0ead))) (q (q (ReplayFast.packedGroup 6 0x2b5a2b8c57109f624f2577c57109f60b923d3c7a70f831f043fc4aed98d203846334205840a26d2572c37b06dd2b7e0a98101050d2b662b68571050d29964978a6495af013c0174ad3841607ac4714aad843207b4471402f805e00aa2cfc59f023e166252ec7cf1371296e55e81491417094c10949e593ca25ee20c8ac08cd31f2c14346618cda17ac3304205840a26b2233c46708c9142e55e8227027e129a1fdcac3027e105c200435d8cda17a43344351888a282c14942e98cda17a41b84285888a29720b4c967146902b653880ee80670a14561816906c600cc1b482cb015a2ae428089530af10a1655e816915860d8c01982230422053c46386250a9e13320e0ca5b104905a655e8223157a2b4c4ed837b157e0dfc1c4839315720e041c8838d15860b2c019835109261fec4bd895504221e6c0a7861502a20fec5288a4b155a2b04245827f15b205a40008ac30cda0d743de8419081a2b3c0fa82ed038218f41e984e904f21e0c2a38ade82d310d455f839315722b0c165895505ce0ba428087bd04f2106414281690d210fee56180330422185456989db07120dec55f839315720d44249895507f62b0c10886150926140456b43fb95b210d41fd857d0f660a4c2a0850a95c329bc555416982d21f7256fc3b9050d2b7643689ea95b7152c37c4ad98ce213d42164ad78cda10b256ac4e911892b4e55e803306a2088c4aa8abd0f36093455c85010af101a6042806886a719b42ea835316721902556c48b0c4a01bc0e381be944310345674493957a092c510435186a20e4c3268ab886a300cc5698ac3157a0d441b2822306a225545398a7d157a08443cd814f0c2a231c5568b3f09250d465398955157a0dfc1bd8351157e28542f4866d04460dc430a821089272554312806f0a9e03240d9859b1572124c2d880b695a72af41118214959b19b41494a1d91b22874471816705252b2e5398ac98a962362563cec1110227ec55aced11d6e3aea54dc07b153505a60b481610b352ab655a8a7314fa2ab2562cd370e1a34e255dc4810fbd0b5e62182d6956b194c2808ab9049a29cc54e4ab389da02ca558c44513552abe6ef8df2805302dc01480b282ff339c0bf8ce8955b252c50e84f905252aae21a858b08d21f1c2a082929553151c1434aa791da150446f4aa59d563aea551c71105250a5e55f87bb155e0a5a530c3430bea2982550c06f0e3d2a7e6868d14953b17a437a81d70ccd2a6e08681ba953311d42324a979a6e1c4469c46019ca218047294a9582ce05843ec4a91821a0f920d9c6f303661bb20b5c57d02d61882545c7ab0ff100ce55e803303162b0c16583630726193455c4a658f76262a427c84f13e2242636e88e2806700cc1bf836505862b0a019ca6510da2af427c8ac310ba27e40198909151506860d081a304fd2a360ca819704fd00ce56184f910da25544a9836313262ae455f89eb080e081c0a788c7006613ac33880d101c21462545c36306a20d9242ec85d16de217a4f5c4eb13d626aa532cabd03162b0c55e8a73151629cc5618abd14ca17a42a486f5032a065c0ee88c706c625543e789f70af226e427f8446951706540cb88c706c60d944aa837b142a2afa542c1b303ba1442541cd9d051e367a540ce75071239da53fcd9d0f76367a53ec54311be05cc3794a6d91c6059c46c421f8456087c5674a6b8b961722532ca6508f5299e539854b0da229960d986f294c304843334a558df6295252ec2930d221ecc52dcb39104525b62a7844281df1bf44b640eb81d603bc1484a578b920a1a221ca571571060e0c1844294af094c0664a558e022b42529ce491cb9293e2a48286945f2b0c165897e94472af41298a218292127a1a8c38906a21a3a470c05111c10a8e1518278943b1f0c471821910c502b60568abc942b285421a88de898309342604a1b888a0a4c3e18862942b2d142a18996941b0dec1b24a0b8f6a2082093c639024e18fa503c9e3087928165a5863a94073abc75f8ece94030e4c1b149ff85d60a424fdc6bf0d42135c36283bd0a3e0f5a096c123025a166a173c2e705de0d8a4f9c6ff052502b6126820f0f36231c056856093bf093455c42c7859a0b1c36549db86d22c841b249cb8c1e184c14349c39a2a34aa481c90315851a3e43680f101e6137c27c885d13fe1ef44f5868e9357207c5b48820934f14c43cc499f8a0215e20b6cab90a96237c0fc816d0b3d266637f85430de5265e21a82930f86238a4c9c37b06d1264630581d30f45263e2f486fd0de926360ee81b50de9168e2d18b430b39262e40e81291049262655f83fb086a14cc29b4987886a0a4c3d987dc93072b0c09f85fb9586105c2fd497f92fe2b0a4c0c5470f3125fe0a484310abd25ee55e821f04821e6a326c5f50a9629e4376447d88fa0f92245c48b0c9924ae560890b125525e655f8a5f0e4925ce3b1858492df27e420141a9835606a4463496d8bda1bd23aec6110eb91c2e35a8947127a1342382c4450e161c1230fc61f027e1e5a3abc79716b21d5a4b2c9f70685258e30e861b050d258630f840092bf04ec13f495d95822b4428e89db0f61256e4f886730cc525663b987850a39253e311859d025a242a4a6c24b0435252e42c885d03da1a1a4a3c6190c2e0a1a49ec4e905c91816017860488c3185c2304935852611143e288629257) (ReplayFast.packedGroup 6 0x18fa5f2c94917c725541b34be180f606ea5efc43505261f1c4714b65957a088c1084b158f0e0d0a588cac11496242c58b8b930bae2c42402cd3703fe34e2400c805100234dc69c8d2f162a348253fc92f112224a24acc2230332086a2d4c9f70b51253e5198b651475220e6298c3105ad21c66ff88831c010fa655c8959129d0a3e1f4828e87a30fa443843a7874e0f421cec39d19e921ce1818cf6851f0a3c43944a3851e3ac21ecc4a31caa39aa1eac3d514fe0f646f44bcb87aa37923ddc3d51bc5128e25187ba87b739bc1ed4237846e2ada2ecc0f30bb12ef655e8223151a1e6a58bcb1715812536111814912990ed61da8bca96bb22245de48cd957e121c4664b3584a62d722b8c6130ae1108e118842292e71fa459a48f992e62af2461c8a111850b1647c8abc80630b14018491195860b0c488440993f21022226cab706f6113209bc04d026d15b644e856c87e713a41f949d187ee27423ecc7d9157d1d5e3ab8abc8ac70e8c2b1488f911e2ada5eecab9010603425edc257049a2bea5ecca6f14752f5e4aa894506d12f565288a3697a729cc51b4bd18d3e28ca5e7c62b04f12f364448a6f02d12f2e1d78a6f089d2f2620a8400978f39b41ed45d98bb22b025e2c88b0a8e11a24a5c77912952f0e12b849e9783222453988de8bb3242c2ec87e4977f19c433245e38bc629aa5deca51076528f611181be87671a6451e43b187620ecc13f4ae987260dba573cab901a22b9c06945238a4621c209bc137005d0d261a48681157d010e55c80d115d2153201fc03f008606fa36ccab700ea1b6214ac14705292eee72c805b8f7639a4251405580aa016c0df4045808a015c0df4acd8ce22b325dcc1db05250d2672883491ca52c966ff8b251c012ede55e86110ef21d622efc7f30bbd1c462a187110de71bcc5a886f0976b2ae412680d095c72b8c55b4bb39a421c0c6958d409763121c03d81c4874b2adc62183a494071a840bec28f1405057e01a817d02bd181e0f8860688cb0c1c23c84648c0b2adc1bd8605156d2ebe56085d70c152eb633685e90ccd05b62cf81b302d92eae2a486b108f5226644c889d050d28862098a208e2f351c38b8d211a552ea60c586328a2b145455c464594de19125d3c02b04fd2e965628a9705250fce30984e287db3b1c76483ed07e52e2e0d986f3098e23725a7c447169d27461fa829113a22e2a5d1c28f1d5d2e862bb8575050d2ab655684de973f153c46c4b9d957a15dc5c84b9b821e1e725ccc94511b12e5e3548a3d94e628f25c8c0e301962e4455e4b538ef61bb25a6cb4d158126c64db8b5313612e5602480ce97272b04525896716992a5655f8a950a5501f603e8ab69127224c55e4b918ec6251c3a94b8f8d3e294451e4b4d8fca2d343d14037806e02d25c6c10703752e2e001829296fb153c24d4b7b8f9a1fe25bbc9450af12dd60818b71846206ea48ec7f112390bfe17f8ace859f2af434f8763059d2db611b81ba96d3153c0694b5f870a0cc25aecabd04ae1aa43ab4b5b93ee0e2a44fc89f15792d5e12b86f491271de44494b5592ce2d3e5378a3c913f1de444f407980f20cd2020c339008203325a5c577092d057608c81e702b92d263898e0896870dec18589da931720944c58219052515b62b6898080c306ec03081be958f14042ce4a8381ba037c56746df9582105436f44cf94e2133a1d2c2d7074a2bb46294a8187f228324fdc56f0c3213f449e466993ee11b433484aa90a711e419846d38da62b1a38cc6d313f5148e540885289472a0429143a387461c621cfca7f073d0f4653f83d085bf0e8c16f84a31ab10f5653f83d4901329fc404439d87460e7218fc3a3063d062616f83a303110c0e1d183028cf70e8c16f867a87970e8c16f83ca8ab30b7c1d1855885830e8c16f82c0874b0e8c16f83a485af0e8c16f82d687830e8c16f83c11a591ffe00587fe8d7f1b4c35f44e18da61382363c6d30d8d1a8636986a090e72a0c4394871950621c21edca8107b50fa65408e7307d11eee5418e9e851f2a0c75041478f760a3c55f41438286051c13f4b3f829e054413f41138d4a1a9c3bc85f5114e0a1c4b1811306852cde4fc855e95c702e457180b6966b1f2c54547d98fb62da43ec4b33912a225c1434b3194e205a65258168965f02441484b2b8c822d3431d4b29958610c40a5855e964f14044fb8858964734dc1008d3896432afc03d8487065d2c7e3548a7314612c765398b198a86237210acabd044608523a8ca710bea1bd20e1c10f0bb6070a2e3cabd0d522af42e3877b16b21d4258bc96712161ea23dfc2930f7e1822589cabd0292092c10b4b118f6e0a4a587cabd049a1e6a586c2df07460b0433a85ae960b1fdc581c94512512bae03d807d0c4102d655b80b515d602e2277c4ef09ca0b92211c10d08452a6e2438a9a884700e4211815e8eab2af43aa87590ade134217cc2f91be6375c6ef48818da63b0455a88810d8e1a84579c4d70d8a147c5794aff88ea06642fe4afb8dde2d743764af98fd21fb414346af8d4a1abc55e822304292bc603d8ab68e6325544a2852680170e8c3988af919aa2bd4578800a95f30e740054af582fe330a541cac31d320ebc74d43a39912043c64542df85be13b41d14a7f94fe2a0c55f4a8195022ada579cf2d06652bc618f8302930f261c55f413d827a)) (q (ReplayFast.packedGroup 6 0x382464e453b8a9e312a295c53b0a5533e61a7890a99ef06740cf827e95ef337c76441bd837a2bdc0df4cf58b5e345a43fc5af0ba521c66ff8e0110e221fc5684cef9bc237ca676c5d3073d33ae7048c9d1c6132965258ca499cb327c0028ba4991f345c6908bb31a56323a671ce45177533866ab83a695e716bc68b8d2a95332f1c43b8ba31d7e3b3c3508af287630ec454c4cdf87ea0fdc1484a0b94162af23f0c43514360a4c2228b6f0f661f8266dc77905d133663dc8a4b02d5335e33685d70c7900c6026803099a715ac29c465184920ce222dc65108b533462f689d3135d1e4e11187928087109c0214ccf8a720a1a3e9c7d3158133361c087de99970e0456746c18d7a1b02664c7ab16f5331e07884350a8214d2662c9550ed9330647687d897a329445e84cbf884e033a65ecb510cc532ee3c0879e99732af43548bb6996f043c3204cb5836a26da531ca63147532ce28085a88b9317bc2e443e787ce2b02658c7c70b1532be2ea8640963323b458c4ca799aa329a656c19b0d5208441108abc994f15646534cab910a2852454c7af115132a62a3892280b301641484c1f9112307a653c6750b5d255e4ab879e994b1ee4310495f95821edc4af4ca389ea0a4a650c7af1185327e69b82011a71123608f812b0cc50abe157829288cf12342334c879392273c5684b3d90be2cf44314045928a0112618c7d104f12c3643a829294f71f3c53d424384862b3a53dc9530d8b152c53c89228a3f1b1428f417d990e29ec0be46d394f61b4a440ca7b11011aae3558c3116191b0664386c085bf30c435582de902f321c40b4525990e14920c4cc31031119ee61886ab0cf50f2e61886ab079515666188558858330c416042d798620b5a2d7c6ab0b5d0f063558c3107811ffe35587fe80171aac0058d0b1a3d135e53d84d68a3f29ec28f4c9d990e387a64dc6ab1a1132663558d06992f321c71046578f9e26da22dc65708b612ea64ac39306c526ce2f589c1136527ce37e89f2992704143eb47d3821a11d41ef40a187be02843e94af394f61b1c5794c918b5a3482647cd431a1a174a4bec97d191b292c03d8abe991707f456746b98d720e9a644c10718712c965928dea94f73c5453d8f16990f38546438e15111a385a643cabf0616385a642cd310e2d080610081ff0521046e082811a8d5733f40cd8cfe883f2b0c20f89028337066c55e86aa99070dfc1b24afd98da2ae21f3c3e715fa1f4a640c6070e3d31fe3e28c7498fb1dfc3aa4c7b87e61342501ce5d140531e65d18ebe98ef1fd43fb828692bf2b044df87a28d7705044af439f8d760e7a63ac4ff10bd31ce56089bf169931c63e2885e98df093409f82270435064e0c98b67092526c63e389b1048e162a636c39306cd31ae6188ab918aa2bb41604b7f91ba2dfc46d4c6995860ea44884c67862a0d8a632c54f0199318e08380fc874b30c41d24c339a2e34ac6194c618a02254c4324c5f8f7637da501cbc714052a465608417152131761bd836898b72afc1b38363127622942be4c5995860ea44c145718fe615c262bc41f08052dce03e807b0fb526ce4d98b73136931460a2814b0871313e1c6837506cd31360a0813b087119363c3864c9897140c0694c49874e35046ab4c4780b63aaa10bc18b042d21ce08283de874f21cc1d3439f90e60e7a1e2c8730789201e4398806865721cc195440b8eca10542054c45809a00aa620c417080930fe53885f304092056528888914691c66165843107fd05f66ef8df90d3a203471088151c6a206472485231cba21dc5e3817d0e3130f6549889b14612a7e6a287170e062a7a5abc4a70aae2d5a61dc4450d2213ac4d54c39890e06ea4bec48b149a06ea20cc41912fa0f7c1d7c3af15852efe27c8bbe986f29e42a48922985717ac33b8666970b30bc5c28c2a986b1f0c47485668ca714043bf865290f737fc43d8e00986716b46a04bb9824e2ee431f4c2f917222d43ce4c2d8fee13fc42c4c2b917222d43054c29935a2e144d74c27802e004421c4c2591da058446f4c238f0e17d437c4c219d8e3b244e989d0983f292c5aa4c1d84ae2eaa60dc64116732ce431f4c1981ea03e44c34c178ec21d9c568482b89f219c4331468790561a1a60ac1ef05d9304e03a80bc9823153c231488391061432607c43517be150c234406380c60f9a606c5470b31302e1028acc97f7035c072860f0ba217bc5fd41ef83ea07bc5674c098a7a14aa603c5d50dfa19b4306446f84ae1de423746d9956e036436c4c058be61722601c8b90f3130064528a3097ff1ecc48087dc97fb2ae41c9804f0056029419c48739aca08dc6b1430390e60c0c5848cdc86070c0c67a4b0999ce33a45848cd493a33b1c4e88ec897f7231452b4bf9860e28322edcac10bb61ee43ce8b850c152fde110813f0f252fd62458a4b066916c62d585b1052501960dd806503792fce03d8231161706ec56bcb0b03710cde1b7838106ea2b3a046c08b011a0cda1b9cab706e609fa3f2c14115ad1ea656087e516d61ea25bcc56b0ade0a1a491c8d916f2236a04ec9230fde0d92022c95506c500fe0228055007e02725f8c14904352fbe7248ebf1cba2f1c5d14bed957a089c2abcabd0aae129a260c4c115792fae55e8221151a084258ac50116292fa6450846a91e71a0472c44d991e613625f3c66d0bae) (ReplayFast.packedGroup 6 0xea41548c510abd0aa61d486a9038a24bc54982cb028e10c44bf855f0f7a31a430a89e50e1e2ae41c98ae50fd62094162806701160a5c14d82a905490b6e3458ac0858b014c1c9886f05e50ace0a4825312b108b64f18a4b125e2a4c5aa86b50d66177c40e8d6909d20e9a0e2c2cb0862071422a8c510abd07161658889028e10c41b1895507262ae434682cb06c60e4c55c89551112051c0c882b3144e287c5478a8914262a9c0e283a908922b045a689db13b2242c4de89e305b624ec38d896b09d60d3c2548aeb10361b7408782ed16da04bc1f441c58566284c5448a8f143e289c1658363071a0e4444484310f7a0b140c8814708ea119c209840d07a628840f7822d038a2bac49d89da858b253421882cb0f7a0e4c56089e5095217444448ab912aa2a9c0a3855f0c2a276458882c505b91a3653986a90a961dec0d98aa703f20a4c275812d13b60b6c49d881b13c6279456083a90f790fa63b981f70f290b165e2856b058a1b72159c2cb06c60e4c55c83e9129a06441c6839108620acc1c98889157225545378aa7028e292c4b38c1f13c61ad435982dd16210ace56084751b0d04ae34685e5025604bc36e82b29b0f157c3de8615082610341e981ef0bfa2e3e34f87630ea50b7616584310f7a0b7457c8adc96232f7c2e0c90b0b810fa60c882cb06c60e4c55c89551112051c1d783a908922b045258b9314de2d544f189db171e2a9c2548b1105b624ec38d810f09d62bac473881b16da06ec091812f0f4208c41f4873d16552f764ba8972971328dc5c48a3290f72ae406c8bdc8ea71d4c5a3875890eb259c3c5480f9bd6204c4078dff1c0221ec6fb88750f762e946c2cd41078934fe53c8d3e9ab31eec6ac4d838ede1bd25f8ca8d17e131ae55b8c4318d5360655e82270d9a066c5ab4cc185a633026bfce0d102d1f4e3dc87d29afb1ee440e4d7b8bea2984102c6ed040a1bd2417c7eb105e2092360cdeb0e261b026bcca710bea13343a88a61040b05941024187952e2c8c0c34d7786fe0d921c7c375071e0da23a3c3750e8d35d62a588de8cff10d433f86dc9adb095c1094ccd8d5228d24dac699102908164da8205131a0a4a632c2d1075610024a7c8c5129d120e3b68d6c8793120c666433387920cca57dc8df16de23720bac17518ca2bea6b9c54f15cd33061688cc09ae3153c0664b97888a2e5a6b7c4ff088d2d163bc8693168925e63f7840092d7297c4bc871b0daa25aa660cabd0d961b324cfc953133d2c9e3e78953164d30363bf861b12c62de460642e380720b8a299c533198135b60b5898b0af9169e2b985a69a1739641ed49d993b226ec3d14217957a092c10b4bed8efe342a5d9cabd027e2fb22b0cbcb1bed06ae0d58560972f13e442f4b458bd21bf45d94a57888a286c27c885c923f258c52b468b9526292c3f587b911862e5c4b8868a8def2d1437b491d923e24741434d6b8bd21bd26b4c96919910d0e4b1828709fe1de41a14d678aee15d45d0891f0f5e2dea32bc69313e61b5a1ebca6f0cad0ef61de83d69aa717d46a94d658bd626ba3adcabd0d261de43ad4d6395261fdc3fa83a6826739745e38132891b12341494bb38dee2d144c746799766338233bc6770cf22b426b0ccfd19c1357e5b78b189abb0aec5744d5b85ae14326accdf71aaf383464c4d5588f201ec0df4d5394f21f3c6144cfd9a1a34542dc8cfc99e7392c72e411d90ba04744d5468b9742352a159c68b056533661e38713189532962ba8d4a96832d043ee4c8b9a6e34e41018c8a830f061c6734c9789ea198a5fec2cd17f92ffe55e819916c92fee55f893717fd201e07686ad17f50f5640383d486570cac1ea4809900e202226bc32b10110f2626b83c8877b135c1de4817992e205a64dcc971c6d326664b8e34873b0e7464d43038606326a1e2cd5d0789323e6798c9898b7149c62d484f93fa21544274c6f925e255449d83689867329455f470f8e1e2af260cccd9157d22a644388a8970b069463749fb81f630624b5cb8515811c6638c8ac28bb303dc2ec494d8316253211dc2370475178e30785e28d4b1fb44fd44618d4a25ac2f98460872b043c1ca4a039866323a099cba31cb204ca1f8ce4914050fbe1f783f1084d25e61bd89789aa30c1c62e4d4b925e2c0a328cab9150619445674d4984ae01026a3c6a70a921de42654b959572036c5ca4c2b8ee230aa2cec4f50b3934fe2f98b529a7b01bc2b04d3b891611d43928ac0990f321c7644b538a962d4a56dca790be62b6a69ace5d1c7a3922699c2a104f134b621383389a5302140664d2780e618c2692c549134d348e15d837f18d92bde57b8ec6997727247644a998a46397454c4afb94f21de457d4a7594ea32ea68fcd410d71347671e8e44874f134460f42df85be0e9a10bcabd0442085a689c37b07f2276a4abc86d09f22192163c1db135d06b60d682c708720d8a3c7c78f12ad34462d785b8998f03dc6634d0f8bfe10b2685c4fb0cbd34262a385149a0f29e42a5878715f717d457d4c9d9c163272682c2570eb1311e2138ae685c70dfc1714133988e1b4a08dc1330235340e27c8518937f26fc3e289b69a030964066470f8ef61c3a251c4a31d7d087610e821a961b37fc700887b16192d265a48c9c99ff37cc6254cfd991e16b46a04cfb9ab60f12678ccf11931061e0c38ce89897)))) (q (q (ReplayFast.packedGroup 6 0x134a0c1c77f099104961d782cb06c625542cf8ab911122b045258a3513b60dfc1c1852f11aa278c3dc8baf086a13ac092881b0246060a2b6c1a70c79134e594802d046e134c20586471541134e15186c4895329444c4448387762a4c1658431079e2b04488837d06c60e441c6859f15722d9c5478a890ad615bc39484470b3e2ae421887bd082610342af8139165211241b18955111200b453781e5146a205424581ef090600041518b7911c6179c15244838816191c31282ed0a9e049c5f48aab0bce2de21e7c3bb16ce2f321e1cc170c810eee1dd8a92854b23ac15243bb94f62ae41c982cb07760ea41db8ac1069e0d9c628843913c631141e18ab687770b2c1dd83110626102a1e1c4ed15722b0469183830f72136a1dfca7916310eee53d859f15710df64f287bc8633119c5104317886a32c414942a794be0a9a17ac2cb00a210ea16ec37f05960d9210fc21f04350b563a18d3f16f100b6165802c854f2b044f185da85031a7c5288b88807f181c01f829083eb29bc32741c59302254c3e78547117223920c9c18d18c5060e2d08b470b3502be13f864718c5019e525894e80cb2b044f185d112e212a2025c6a917a500b655b8067015e07144448a6f005a023c14c8ac105120a0403283af075a0efc1e1864f03360aa42fe86070096060c55c8031084e09fc04285508307222414b4065815e0714033802d011e2444560402d94de10c45498193179a0dfc0288ac105122c6c48882dd075e0efc1dd83c3102a313c1b389db072200f40168065055217f40dd81f303ea181c11a82f503062b3a045c93901150a7e2b98949053d0a96473843509d624c214fc5df14fd0a6634f8bd4852f1a945ee84d0847b13a4289423b9bbe1a746fc8c99101a392440b8831153107a62a38446830b2b5c5b6408f91121912033c067156d022e5448a470f41019e05781c5111210c40458a93030a2ae40298067075e2f4411d83bf078629bc61e819b0bfa07c41c9808e80cf2ae449781c51112051c2188a1f03d229bc11e8053125e111c155839300cd08f661e86b30d6a13442ef8b7a811702bc0e28889086229ec55c805304b2167c1c9808b019a01ac1918297010a08f211dc889028e08b456041e98fe61b3a0c2ca930ae6252453f87f30fe213444a4888914de193c51b84470ada22e45e240af838a02bc53986a911122a4c51b8a4b158230f41d78431030a2c6c3de4185956e10c40e28a730d5202bc61e83af143e24bc0c288891526051c0f481c5015e06141c98ab883d320bc58c8ab900a6022c0a3892f105e182c59a80cd0d16153c1588b7f1246245c4c5418594e61aa461e888912922d4c4d48aca815f071453986a9111202bc40a83af047607140578a730d5220541d78431111229442af87bd13ca1dec5338b53162221bc0c28ac116f22adc48881e91682120a11dc23b16622444560423b838a29cc3548889102a0ebc55b843115720e4c029808b0abe05143de89e51652051c2cf876d150201ac205803b15ce08ec213881b056213ac48a40af89a602ba11fcd05019908f6387831684772ae4218839300a6022c16287d1163211141588835084e2da449140af88622ae41c98053011607143548889015e2cc4560828112220efc1e1834f06ce0ffc40e837f05aa0df40a482db05e600b401e823c815f10c455c839300a6022c0e28a7311122b54152806d077e0f0c1a782990a4e0d9c1ff8297029204e416d829f005a00f411f81bb00ca02bc11d42a5838a22245398ab915aa10c41e78299156d08f615281bb00ca0a9c11e823a853310c455c839300a6022c444859f18da01ac191829705320c6418b806f007600f45738427015201821e7c3cf0f792b560e286a91582292c51a8ab7075e2b044f18393028e167c035876d08160aac56a84da89a71aa42a584d296c711ac5bc4b418d5222244aa839303c92c460e286a911122cc2241c14706c60c8c2414a6b82723102532c7e315a1296630a8718943f27943de4915931210d45a0486f8d261dec48a42db82960b6a033c14708621ef420589e500ce21ba099cc9b1c62203440b88271c923914291813294031d8c5b649e18d0a1b724ecc7630a2526f660b876f0eb1257676b86a09263179431d49258dde1bc45b1486f85e61fac43788248f0b09fc2a7819f833e189203ac07501751dce2bb85751239182e4428ab9124a246c53288e3124610d42a782b1188d167e1658a008a6b2b042eb89c10f6107962a58a7911b21dec0d98d3f03ca303a28ec39106cd0796275812d0b3e26ac0f28b78807f01d401f44ef85960dfc1b7819f00de1f542a788850a6a239c47488eb198e35744aa82ab158215cc4ae87730f0a182c2e885d705261474498892916f61cd4277495d9582167c4858b4d149513be277828692632b042e88c768a3b2b0449888ad0a39182e560895d13c22b044ae8a590c15147628e8b4c92d702443034907937626f467c481d8272315a38dc23701651c3e14c83188d93158c33a8cf08d1b1dec364468b9572022c696408f957232fc045c08b011e0bca154c1f10551179e2f38a6a889318542af440b88622ca416d855e87d332ec76343d39572052c0a28d2904fd07160e28ab6869f0e4c1b142dd8502102c16dc14504fd0aa608585fc82db152c3bd816c80a3014448341c59112071416d82cb0862) (q (ReplayFast.packedGroup 6 0xf542e98ba110ea3a9c53886a907263c0471e86810f9e190c75b800900b615244a384151bae399476b8ab900a6167c29380811c4e102c11d806f007600f476381cf079a2db2004c9e500a2105420684131bae377c34e802d024a21d4753878b12ee25d45d08e651bf2203440b8e3d0d0220642918eb71112012c2188ab90f9e28bc6a68a6b1dae29c478082c5001208fc4cd8e271d9208ea0f4c4310f79016e444804b14e2118c46e88b3115a20d442281c0801300b4444812500961a0471e808b1bae1aa455c839300a63c0421882f3058a08fc7138c991c9239745e38ba311023aac02d8e591c8a38c466c839f03d20024058825f089203341e7854f0e3a11ea11fc8bb118222fc0e0883f108a159a0f4cc8b05f607a20fac1f50ade1acc599829683eb15ac2b7802d024a079622381f4829b041c2fe402d8d5200b455b406380c60f7a032c447180900b6028843107fe0194092802d029a24842ba8149173a29445a741cf888608fa054c5d50cad00b6028843107fe079455c805108ea0e4c029806507520494016814b028a314457480a9039e246c1d48ab9029622146288ae914e60a8416d8cf70c4a153c3e78922839f25143f58a7e81532ae412c80cf0322033405180a9039e1b92150c91b08ea2ae41c98053000209e41518ba1054223642f9854f019a2b9c12b80a30152109c37a81ff821607fc0dc41e5824a01942b989490fd629fa032c051086201941ff412d8f9e118a032c12505aa2ae40a480650b8e2ae42b7856b088d019609282d5157205242e380510752049455b802d05aa2ae4628888906c625540a2814b0ade15ac5378b4f05fe01944598b79024a2adc62889db0706052c0a2843b05aa2ae45a3843100a20ea450f802d14b20b743b1888908ea0d8c4aa823714de07942f38aab03220aa400184eb007e206c096854f033e0bf20e7c1cf037d0bfe23488e30a9e0a8c0cf82da85fb34cc16d42f583f227ca16ec14905aa1d4c55c42d598a2167a15cc439069d092656087b718e508b624282b880a32b040288125011d080e292881883a31aa460f4051956e014455c81d1006208b40098017040508b61bf843915d10196000878508d501460e8805115821ee403283af076e18ac21c82f509dd0196560812500ca032c07383a680cb04941168065053d08b60e8822d03a20c4416e422d85ea004c2054203876e102a0e8c1d1156d07f63f2827e83d334dc69c8203193e07f417e82fe83a307444428ac10f7208b20e8cac1024a0744047408b8ece022a0e8cac113c61ee40e883b703d20e4c2cf876d18a210e462284ed09b507a653d8ab883a310c40e8859f18a2157a0e8cac1157204944448297183d0616477858a82fb2b042eb89c10cb5049e566866a824b2adc1dd8125114a3b5c5498e6516ce0b2c09383af011229ec55c8053072631b42938c4f06fe0e047138dd71d6e2f345608719029204e416d8e3d1a9a330c01d80cd04b2092412f83ed05a904ce11b8184824f0eec09288a515262d9c165843108920df451787bd1652157c6a68139028a0fe45e68a6f1582244420684131bae04cc09381330f9e254c35281e908c5049e55c8053072631b43e7876d189e049c12c80cf019a0f4c05480a30a9e020423188dd058a211447681c1103e30ec45a84e9088e1e6439b81d903a217b437c86fd0e3d049e661831f0606002c62a82d70d92346c40084d715722bb45078b67179a3a9c5608a6f0d02389c71e8ed7152639945478a891e02348458c8d2f153e33ec3dd812718aa0b5c364831f0606346c6908d2f153e33ec3dd800b1002135c55c8aed1dae2a4c7328f010ec6310c68686ab19fa174c6708ddf0d3a37e464c880d1c9214944188e5d0a462f1c5d186d31d56016c72c8e451c6233641cf8ac51646274475b817c824f310c3558a0319c2377c34e8df9193220347248525106239742918bc717461b4c755805b1cb239147188cd9086634341a982a513121f6436a812682670eec1658b29024a10c42af814516ce2f3456089111bae1ef4209840d1d4e29bc09c8cc3063e0c0c005868107f2389c71e8a2f1a9a0df422488a51dae2a4c7328a8f15123c0440a8a351a1a290468c880109ae29ec55c8c5500a60e4c57687cf05ae1db462786c91a2a34c438b8cfb0f7604cc21882cb15721f3c1c9805314de229412c80cd07a6153c04088dd08c60b144598845104904ce6908b1902661d8462188710d56204467e85d30a4a338440c8ddf0a461a7464c8e491cba2f1c5d186d31d56016c72c8e451c6233641cf8ac51916097c61d80cd108a3042099ccc318aa0b5c3648d151a4234ac18f83031a3234c438b8cfb0f762ae4576800b1002135c3408e3d079e310c6a086ab19c204cc219cd2119da0f3e55c8ac519160a9412f8d7111b904ce6ef8cd90d3a37e409942d5863e0c0c0058c5505ae1b2468d880109ae2ae457686811e02348453989b51a5e28d454f8a4b19f63a9c3dd817d19c233f462186aa830719c431e416d915a22cc0e04125956e0eec5498b67059622242cf8363157225540c181250e320eac16d8a6f00de05b403782d50866153c3b542d594de0b542a58be882db05b4219854f0ed5060e5178a930b3e2ae421882cb09060f3c560891106fa0d8c1c8838d12aa22245b381e5086211240c184310f7a104c206876303de) (ReplayFast.packedGroup 6 0x2a0a115c22b0fbd22163c680030721129e12b8779094d1e464f289f9080d12b621a87c3110a164a0d1c791095a068c4638a8094cb266422248999132171a52fc4470589296653c8d7a8bcf01ec2f3407786f601da09bc2d3026d28ce1618c82945f0b4c1fc4a2382220a1a3edc27f0eca324a272cabf0f7225ea197c28b05d60cba059c7db00fa02ca172c4e509e60b92501caf915151ede3db829288af066c22b491394de2f645b08a3085df0bc417780cc9017066c24f42a9875e259c4c18ac081ff03fc49383f281ff03fc44d894510162b0c3fb80e301ae24a456c8111022e2adc55c89f7128a2af43e7886510b221b443382a9075e28bc34a869d05250aa61658abd14de226c4898a2312fe0aa422b49138d2a1a74149480b92260fca22bc4571461138e27f857881ff15dc50184e31526226c2bb8b050fee1f3c4a2880b01fe27dc4324a218596266a50fc283015d280e07180cb12c527fe0cd869f1311279e30c893c93bf150c4768a731112357c5e049cf985226bc4e783e48c73251c31c49b58ef216123e9c1470fa5165655f857d079e16524cdc3070805262e28089f708d901de55b842700ee0a424c4c23115351bbe0b981670ddd25ee55f80f101ee10d444487da8ffb11d40cc87fc92e30ea45608432929f255417784aa9263140c28089df01990e761ce8ce706060c7c6618b0719d116de55c8ab701c216da18ccb2d063105d60bb817482571a24095446b81ae11aa495c8851acd247e4458ca4923b0e4c4aa87cf0955019606b806487770b6c1dd491780122b0a48ac0f3172d102e2058ac29053303455c468790521a1a487c7eb0fde0d8a3e8c9450fa10e0613883808b8f25a42e3453f8ec614fa479cb8f157907a644281e88d1b1a3455c48ef91163492299c533157d23966328ac291c327d453a48d588f234ea20dc88719910c3e51c8b81146506ae18781aa8543186c20d423984720a8237bc6f70de90b7612b82dc811727a40454193875a064a166c2cd11c11d4e3a98abc915b22545ee488f831e34f21ccc2f307310e461c88e508b6b038c0768a6f0b69220627680b290eb122c5268c8d16e921ce561855f16021ef2116cac112ce29344954225844a08b2267c4c5099d0f6e1ed8e591cb61a0471486c290e3259c5ec486f95a60a4a41fca79159120d647983da90630ac43c6481b90362afa417cacd06e1207653788e2903711e40c88abf00f60cc419a8061012200fa3f9cc7d15791fc655b802900b51f964638bf88fa325541b443919ca60d244ff436d87220db23dbc5d7162d192e55c84fb0ade192a3d2cabf051a23320d0c1a10f211e8612b850a8f0b2adc2268223151a031410d41ed83d607b4410447f81b2223a1a2c2cb192901e655f847f068a01e23c0c54311b51d0e1118bf08e2f2afc23c830706611c3e53c854312451c2e42e80ff1355169655f828d15e22d7a2ccc59901c21692383c1c3090e0e8236ac61117cd1b4e549889b0d9f012c5c38b1e8d931a7c362ca4d14691b0656184150752240a35ccbcf04fd06ae03881aa8d3b251453787cf113629b2345ca71199912be5d784af0f45196e52a8693121d19162e883b88c87122c23c8a388c5f279c4bd462b93ca1002305c615080117f6111847903322f822f3c19908f201822edc8f511fa2b422e3c7ad16f516be4fb8c608b43259c560441b8d66106a2cdc5d11239164e4a285668b032e7c2a6453f846e2bc40dd44ef8a06216224bc5770aea111c14384970f4901de03b8ae283fb0b240fe44d39582105c241c873158111ee3b887810db911ae2f8891e88c72b04086862e85430e1c15044498fd630ea21dcd151a622a7a219c9f71aa510865618139082e3192208c61106a5100e1bd8ae887db1dec53343cf82c2059c3ec43cd8822100a1e5cc871d8d021655c80851a010f261d783a914690f0e0378040877709fc4638c44874f2ae462a8aed0ab10e0e2b58756815f1d9405743818e0e1c1217fc9550a9e160455c80e115cd0bf66eb86c085f7139c30882fb182e2ce217dc61109ce0f0a179c383156d0b7e4a48d7485bb153c2c980cc85ab1aa451842c594de30f2154c19b04290a9e561842f0eca1cca150c42115750a5e538853f0df1097e43589f110bd08fe3708a6484772af4111818b161d08d63fa8ba083eb0e941d18cdd19e214342d78cfd1a1a0f2c16f8c910d7104b659f8792824b13ac5954081854e2b02016c9e31af90026165802d001204944448280801318440408125005a002455c8b350726014c066854f14de22243e788dd025a22245ee8857108a24f438581e518062e220f4c7eb1a9502065378889052e00b40048125010107163528286810322245c481c50d4a079202dc2a9007d0146209823507910026016812500120ebc3c54041821a2dc201ec10b0371002601e8ab7024a00b40fa8ab900a600244448a6f07260964066854f0f9e118c46e8051082a315420b891b1cca023c7538681008238f4576894d172a353457b8eb71dae1aa46eb8d0d05ae0e8c1818d1919861b2468a8d310e2e33ec3dd87ff100220247808a371176310c71386ab1ac208ea01ec4310f7900260f4802d024a1e2c5178d4d1a1a07d462a82d707460c0c68c8d211a5e10c40288a6b19861b2454f8cfb12ee25d46218ab9156e2bb43558cfd19c22f2c20a87ff1002))) (q (q (ReplayFast.packedGroup 6 0x27241fb83f515a2109c283816f02e20ce214ac39908ea00b40828abf075227dc20b87cf09a60f940a381c116320a520cec7cf14de07f446c815903a204a404c8ac315f20672016c02d15be30ca14accd1088908b61bf82c306cd07f609488a51136228444484bf16f22afc08889f71572247462e41e78fde0d8c6268400833b079c1d482cb0bf6067443941e78f9e23640ac89f710b204bc08885eb088e0e2a0ebc13b189a2ca20e8c099158604a41d4811714de2a4c2b985750aee25145d08235092e2ae4223800103a2066c34f89890f562afa0e8cb4f082e1aec56481470f9e122c4c28483176207f40cfc5eb025f048c50e412992ee27dc2f8838a81332b0404c8a2b0c8a026451487290e922b043e78ac3022e29bc0e8829b11b229b40ac81290fde231c16582950b8e0a1c080811108a221b44338445045a075c28941298f9e29bc04c8a29053623640ac8a6d103a074454987290e6e1d245478a8914262b044b3811717f22afc4af81e706fe0d940cf8c2713ee0abc45487af13221e8c3df89bb05ce04a4343812f083e2caa173c4f910b6102c68741e79582079c3dc8af9050e26440808ab0855f2de41438ab9023204445a988588537074404c8a931452284c5608ac312aa354455f829506ce0bcc1bf81e70f721c9456f84da852b284c5608967157e257c3e78a6f0fde0b0c16587b91322106c4fb811c83a3278c560419d989a0b9a04dc9f710560d5c14940998132278c56040999582074404c889b0aee15d456087cf0b360a843b94099957e2b0403d89671586045c5fc87e506f60c1c3f782c305a20edc1b487d108f2067438b833508ca051c0488099013610f429a82950b8a0a6c5cb834d14320d2c63982ae88372224149843512f6058446e434f9ac624aa0ebc07b08f2075a17bc33912aa16020ebc19d16e9067e22a8364822f2f4c18981170fde0d8c4aa82f7157e1dac2a7819e822f106c2b78ab902222f4c1a78ac305862f4c189841b0ade2ae42cf87cf05ee2afc4b881110202045c4448015001a29bc0378cf7033e18c45c7854f07321f444a8894115f62c6447587d30d52040408b8a6f05b212642f6871d0e6e1bc40e881cd03ae1c34560864108ea06f23e9c445086a217c41189eb13da051c3dc87d3116a23540458c1707be179465b434f86260d8c1a789550af1106e155844705ee2afc537841b050e1f3c4fb85f113592f4e17b8abf111229bc408854f0626067a17bcbd3128a1f3c5e9889b001a004c17b8a6f11b2153c0cf4bd3801a004c17b8bd30a9e067a5e9cbd3157206ac24d4bd3801a004c5408b6115852f463b7865a979f01ec5ba45898b12161c42c4bc9888a07025d8cac913590d0e4fb8342975f22b41434b9f81260f7a2c7c8870b1d2dae4448a730a511476165851c949b03d407887790bea049a4b9c41702721cca2ecc10b0c0e2ec2116cac1149a259c116829316d617624b4cab909f61dfc2d141e792d222a40f38972973b17b453541238246216252bc7eb14ad1d1e11b8747156d0476436811c879f0f3c57d4b9b80f630e2598c69911122cc235ecc4b193a2c9435e4b9986fe2ba23d2cabf070a1e92368c7870bde1b4213bc99b157d09d645186ce84e709dc13a827304e219bc60b8794972f1f3c40e4b8f973e1f52364ca6f0d91170e3f782cb170101ce55f80730b8518de31b863c969b2b042e88b4d0f5a0a1a5c0c44508a227dc27c89348fbf0e046c184ba86f3349c4634233890a08cc1bc87de96ff1d942fd4b719a122ae25b6c07b0c652da653984c514612d863f782cb164d2d7e4158b51177d192611b87630f3513de16586488533222414c43cd89ee06d430440bd88520f3201ac07b01b600d405e4b59951a1892212c139084a105c4b38ac08e87094c3a14b5386fe0aec6364b418d6a232259cc0d918252cd666a86750eed2cb621d8cfa962b1e4c69044ef8a060bc425540cd95722cb427780cc9063329c2e9439190620e4256ac7cf13ee30b2563cad51ca120463e78b98901b0dec1b24705901a20445928df683b32b1c55c41d583aa076406645bf93ee2c52286c3a50a190e064358869070216fc3824b2d80a60e4c06641ad872606b2594c8c706c51dde66e8cf08ebb1ddc282457d8ef21d72059cabf0afa24ec0594a1f957e287c4664599956e166405b4b1f85962b0a58dc241049e2b3a58bc369071e332a588cabd0efe16124ebcd2f1a8927564ea89d715a12c3e2f48c06960f37ac3898cfe824f184409347b18f622b02582c90b137128e63548a38920f122c64683308f63043c5cd8b870f61167655c890b120e1672091c12310c52c0614989f30a861be244cc2870bbe226256cc6b30589168e2d18ab895ab176c7294ad3891611d45c44ac993f2101a562c76315e232224c0c8a313012aee223891284fb09f469949e188e227823cecbc91585194e4f1879c891b194c24649058c2a157a2e4c9cb0b9118de5ac863684c7216413188608d1b2ae44a9868c82d705ac2be890505251bb637a81650dd92aae1bd8ab295432a345b24a9f8eca2442448c48b090e11d455f889117112a6e33884f10cc92a6607a80f1159a13ac31d48f18f8e23c44714a8b89ea19c42164a7591122d0c55f45af92a61f3c53688d9088a151c57c85ae93a7274c6b2404f8a06013c5bb4a6b94f21f3c4d743ef87de) (ReplayFast.packedGroup 6 0x3b4501437581da11aa1a7c7eb123d02ae4bb80aa869b25cc56140bd817a2b0a1a5c2bb17310ce611b8ac48657292c483431988fe2ada177c0fb09590b9e44d8a7480cb1ab403242bd81e2245215bc88b18110abe4fc84ee8537151435388c8852b0ebc22b42778d2e23ba139c6230919097e3f5892f057a169a11acab918aa2bb41e041fd8fd62c0a0ebc149119506d640081b483a333ec19541b5965a0caa0cec2d70745064655f83f90f4905c6690870313ad05be2a58a791845058e34980e50c2e173c032415d95261d8c349857d08ee2d2c54986a914e22e8400389751461054e3e7881c8253122c23a8528823b186c3bf898a82330c246934117956e0e2405b411593f21292088c2cb18d9037606e8494820327dc5df4007800e2ada06ec1b507ad02ae2f88b5a814f27b44e483d6814312ec56889ed10c502664aa8ae6812717c41cd4025984a1f72003c9f702522b0c04c83a90f9e045c537815d000e10544f2809301ba040416d8719014204444aa891b1aa22afc456811515860264003841514de045c3e783a90252057404980dd1572040416d87190142044448d89551aa22afc04588ad1282254420689e5082606742fb861102322ca446383bb04fe112c22c855f06ce1db401284ed014e02ac14e842f06ea136c57380cf0672134432887b30a9e095c15b8b8b15f6179415281530c79045608a84151572057438c8111123625546a88abf011625044a889e5075223b421a88eb088a047427585e50fde2be448788430abe14640708163009a05c408c8438822b23740ac8af9022a0a6a0b1c0cf183a0ce20a9c10f1401044646c8111025d046620a89e507520a6c08a890f08b2041c3eb411595ba1c2c21a828702b22372088c15915f10406537811715861f3c04c83a90252057404980dd1572000400b8c2717422ca44aa81d1123903762b5895316f22be446c80010b120b2c20540a1800e27940ce87cf14de18442f5866d014219ac2808ab90cda18442f58a6f022e2b0c3e78099033a001c4f28093014219ac2808503025205741d481010e4611d408881d3131a18f412c8193032213b417b8747077603740088c270dca123c18c41118f9e26ba080c5eb0c7e074c1598a5d144e28b43ac40a18cda184438e863f03a626ba049c00713ca1f3c0ce8a6f0c22024c1ab85eb0cda1c7431f81d3135d024e3088ac30132001c20a89e50f9e04a40ae819d14de16bc55c809312aa246c4a88d51157e22b404580a10fde2be4421876d02a605644fd8afb11da0a9438e873e81432afc0458add086a23740ac8287020226ac22283cf02ca058c520802d0975024e46c8a6d02b2111457c886312ae0b2c4cb8276805b1dc4139400795861f3c094815d01320ea4537811905ce08d408c802d15861f3c094815d01320ea408b8a6f115a075c0fe890305a60b4446382db080e0a9c003810708ea0f946684007885600245d08b79157225544a8808b02ba0ea414d885f0a0604441438159020e2bec21a811d13ba1b7400380a1028e0704637844b08b20f943eb8093022a05bc15741fd825222b45d08ac301321f3c0ae811903ae25546a8894112a2022c537861103fa0b2c14a88dd02b20a1c088825f0d2a217422283cf1482139c5688771085907f63088129046a22b456180990f9e057408c81d712aa25044a8808b14de1db40fe88ad01960d0a0fec28702a6056457d88ed03fa0bbc56684e70f6623a452088ce85df21ac4ee87e7138e30ea173cabf06f60c1c3e888d914da056417387cf11b2056448182cb10b204bc08884a5088e32d2173c95705ce184434a85eb02221292173ca1b0b5e0b2c4cd8ab8855f109c17b40a187be02842258b16853711144ef42958c221f3c47688e903fa2b3448a886b13ba1f9c4e3843483af0ea43e78a6f11b20564143894702222164165891703ae1ef211acac303ce0b0c08c87cf0252057404c83a912061ef44b081d7157e11cc18385a483fb23a423d809a83cf255448d822c83af1f3c537881d11b229b4474854f02b2026c12b8b470e5e1cdc177885902220a1c2238b4f11662dea08ccac30f9e04a40ae819d01320ea43f7823517f22afc08c87ef14de2be4045890312c205642878afb12a2210c47688e90e7e1a5438e847b13ba0a92016cac30f9e04a40ae8099075200b43f781e703ae1ef2016c7cf02520574537802d15861f3c094815d01320ea4537847306f60c1c14a80991586075c1bf82c303ce07f455f830700f61baa14ac7d10f7a2364165815910b2171c511402d957e07f4016415d914a226c53a888902ba12fc55f811106f61f4442c41fd92ce04a43e78ac314de0d3c454822d12aa23640ac82ae83cf04a4561809907521f3c5378235045a2fe4360896112aa2afc40e8a6d11d2026c3978737183d075e09487cf0ee6075c3f7811915f22fe40a98159157e30cc662850e83af04a43e7877314de171c016837b060e35443e8894f03a323640888159050d00b62e389e312ce2afc3dc8a4b087a00b40eb89e3157e1ee421e85c7115e2b7c1e781d083af1f6427285c1086907462e08350805b00b455f419d82522b0c04c83a90f9e045c537841703fa07444fb819d12aa254c4a8894103ce075c6a88abf045a22b4045840111ca101c16988c7020a0a5455c84170752112c22c87db0bee30a44d789cf07ca)) (q (ReplayFast.packedGroup 6 0x10cc5608693111229e452883c91222208c6798bc71d4e074444f8525104e148c76b8e4517763aac4008ab50d4222a428f84e080ff2ae42a98c2110da13cc03f80d901322182454c7630d26001c1fa44e1877a1384228ceb710f9051656187cf028a052c1bd8a81061a0fe43f787d10e1e22245288567117a22c445b80a91791047e561814502962afc1bd8a8107f20da44aa88a8815b1f3c34988fd11ea02843b780ad0dee171422885e5023e1d7a457ceab100122a634987791049227e6f587131025227618f82d70816321462181fa87e3147c41183f090f31f24565460d9bae1832416c8230f1b20645298523178e21dc63c86bf0e3b3b3c1de86a10a3d1a163c686850e390f6672c83d890072e8c43c480197463b023d2ce4b1cbd1cf6724882c8dd7392472f43f787ee200a363c3f71001002e00588008d7f3c0435f45f79e021b1a28fcf010a3d176603e879884d729c4135427184e22f422dac73d0b69172600d85d88aeb239c2ba441d80262a021fac9b5157902a63b180a887bf1e9455f43c187521baa1c5c3c1157d0dd607280ed0b910be6073838a85df03941ba4135826a2af2125c5f7157909160fd83f484671074119422f81ea0bba032c0e500c9087e17c87ba83f70e941ef4069861201a20bdc88f143d03a60bd822f048a03a40fd4143834a092c0a1821e808f2ae406d804705ed222e2ea81b118351c5653c87148aa32ae42a88ae70a0624720c4c18919e12196292882690b725544a28d508d0b1e34341868490a7254c25545fb928a17ea41fca73053120ae3f787eb06c91bde53c86f714c9209653c86f71332170a163c693058d18366ef8b071c6112362a488d8890311c430644079a421c0c24643b785ae310c1ef4387881a10ac203422b882612041c3822a852f27cc14b40fd876e03f2411cdd71bd61c4c6ac4449925e112240bcc43074d1ffe3be84ba8fc72be43f147e98bd6049a3f3c9e7050d01de010801f003201dc55b47e3888a31c414947bb9bd615843dd47dd9bc237cc5a447db9a721c3469b47d781f203ec58647d3957e10d43d246c992ce1b223ddc7131aad1ebe4628b6a8e2b1bdc16e82d88c1b1c5430647ad87120d923d4c19f149e143a277ca790a9213ba3afc75f0ede1bec3ca46578a621e9447486568f4b14c444587d8815303cc07d80a88f4729bc40a426980122b0a0fdc1fb04d11e7e4b384bf0d911dce16585268ee334442d647478d7a38c22d2ccdd0b491bde53c80ee8b6b1d242da8946858f295437b41b183620b1a39cc9f90862218a397ca510d3e22245378bcd0a522b041d789108e4b0464057459b888e058c2cd470185ba248a29ace291aad1196625846484d71f3c0508a430e0214d42dd826b0f020a4a254cabf111212a2128c7cd04a22fa2342c6850f190be62b082f88c7f377c31f472399ea3442342c685158d18fe22a863e8e3b175460d471796660a0232dc4470f1515364a889410cb5020e55c808301b21532139c7e904e51b964a8879e88d7054430a846b0dca2af43bc849688d7054455e8a9285f3355c17c846a8e0b27bc33345ad8b5a3122378cd0d0b8d04964f18be7159a049414946e582a22af45498cb902a22af401386e50e461bc455f8a9303d11bc655b8af106f61c6a372c027156e1bc40a88abd053a1b92378cabf15e20dec38d4075956e036403a46eb875e0b12372ca93069e297a360c0cf16fa034a35dca8b062d0f0603d8852801f2b0c009800f02760f02254c4a9157d1aae3b181328d4f05c4686843a887b377c21e415f8462043420b813902bd194e3298ac08d2f01f408b45b98b722afa33fc61119b510463b18410835f06bc59f455585e60d9a07ec00f11a603f21e3c953107d094612888dc83c737841e341e184ae1e6a0cfc0e301da1a5c55b81e303c21f2c4ba89f7057a067c2aa89550cfd1a5e25f87cb12ea1fa43fc419f93ee29bc5ad8945033d135653884d48cff039c6a8838b157d15564fb881d09ba2d6c1eb85eb0aa919de55e869f11f119464fb8c7484e71eb446141d99572140413981d88c8b0b0c6bb46418cea356c43f43c382520f0a31fcd5708d62c946f9463d95720e4c5ca46319c4e22fc7144623909220dc41243a5874a33c46478b090a1917ee4aa83668bef1a4c44f45d3928a04ba2e7c07b1555171e6888c49083e17062d684ac8b730dec46645a7866a00a459745a599e22bd416b459b897e244a10bc93f125a24a209ac135042d16262438bf28b0326744d086668aef112414283cf16bd15d647586770cfd158e30e8bec8433082c10c88208abf1ce456645358fc623ec47b829289df227440844e5928a295a256cd2110fd12664fb87cf10c9125e55e80070d521e5a246cd2b1b090b5e16b8cf1191e2c246ad447f833a2cd2239c67519e906d63ff81b483a30fdc205880102e207420c4c19d031111ae7078c9888cb383c64d44599c1e205a22bcbcb0e0911565e58df888971eec382443d8f7637e21e2cd430789107e6a18ce0873b0e7468c441b873a346a005c39d00150c0e1818d1888170c0c68d43f78606002a1fac6ab0b710f9635585d287bf1aac68b43a5874a158a1d1c3a507450b5e16b8562879f27944fc87bc82eb341c0ba429f95260a7a0ebc1d7158503761d780dc87832dfc561439b969a1ea2197c32f157d05ae0b58abe8717) (ReplayFast.packedGroup 6 0x14c44a38c1b0d06076c36e823e81fb0ebc1558085088e140c274885d0f2226aa077ce2718aa067416b840b0d8e1a043898dd71bd605246a684d71c7a0edc4098c850a4a33ec75b882c819b223c05740ad80c62b0c2198725158102860318ab9157e10cc5618ac105a20b4c392409995860b0c3f7807f14de1a7c0318ab904b210cc56080ad102a0a644448a51151e2a243b180fd01de0d6c299809902720d6c44482d10fde1f3c55c82590c2a0b6c1e982ab0a062074223826310c21b74274844508e232ba04cc3af111229bc3e78923103a02642a788eb11ce175406680a1134a265424040fd815a2b0c16982d114de1f3c03184331582248c2a786470c4a02ba077c2d305a21c92056cac305a20b4c2198ac100c62ae43928abe8153208c43b8a530d7e2f1c63c871c813329b4097899715ba2b2203fc433158231a456183a90ec6067c003816300fe058c0038ac3033e10cc56080630fde0b4404c895510b62afc13b828713ce140c04288c7020e03f204cc0071586067c3b18063013209dc4a3876b0dce253426440999586018c0d482d10fde058c003876314f21a4c2198ac107521f3c55c8abf060e06ac6a887a9071e119c3f282db072e032c30c89e702360e1c32e8143013228a45c8409995f2222c097407f97f2240c55f89e5082e09dc57c80a9050d01c60b1807e80c7341c56184331582018c0388269107e0ea4634809917f2240c4f284170ec62d740cf800702c609dc57c84470153251c11e89e50f9e2b7405489550bf6319c3b686e3077e261a054c7cf0e1e29e46078691111a24ec1b2409995860b4c168806300e220fc55c869316ba001c13b84470e862e42038c063157229e43498ac308662b0455f837b02221f3c04c8bf9141a1cc41848305087e300416d8549075e25dc212844715f218ac59b84e90c3227643e7886300e2111204ccb4500c62ae455f8ac306f604443f78a790d2602b44aa89511282216c3e8830b18022e245248a4301321114054885d0c22140c03186930ec6073c2a7849a815b2b0c2198ac100e2170a054ca4913da269411c86e0813329e434986ff0a862664492876f134a12ec32c885c80ff166c2a4850e80e31f3c55f837b14f2150c21f88db11fe01ec284406394f21a4c5618433158202643e7806300e20ffc4fc888914a22a3c54483c91222240c3158417015222b4056876302c60a9444489df00fe2bec2a48af881531d8c34985d501de06c439a8c1a80e32b0c2198ac10d26018c4448a7914a20f240b180990e320b0c4568a89151e02a43b187ef157205144aa807101e6175407787150cae1cdc28187e680e310cc56080990e32018c3f78ac305862a3c5448693111229e452883c9028a255445680ad00e205d41a64071998601c404c843315821c6403187ef15860b0c5478a890d26222453c8a51079205144aa8163115a001c13b8947050e24f41728503086a22a44b68afa80e339942198ea700c61a0471e80a91c4e2b0404c87191bd62b0c16187131bae34843818c55033a0fdc16b840b02e2202440985251032148c4448a510a6611143f78a8f15121a4c53c83c9028a25540b188ad0ec62ae45768ed700e21e4475b885d1886140c0fd84071046294c5e38c7910fa1afc1de851f0d423b3c6108d49023d051644487cf14f21a4c40e814511d6239c077876f014108e63b782c6828b1c3c222812f142a27ac56440a995860b0c16987ef00c610cc56080990f9e1a4c1bd8889151e2a2445680a910b61f4411c87a306460c9c1fc8145020e10620a2c0ad02c622b44ef88890ec61f3c53c869300fe03ec2ea85ed05b2144c5dc854909d21572054c163115a277c5288c37103a0a1c45e88b1116e13a40548520815b1d2413b894680ff1114038c2a513562bec2748a4e80c710cc56080990e321f3c5618abf04d602645448a8f157e018c11c814480c710cc56080990e32058c56182c30e26375c16987ef15122a3c55c8abf1c7a0dec71487cf1bd634843818c55033a0fdc5768a791dae39947538cc305ae102c0b888091026149403183ad07521d941fc8eb700e21f4428480ad1ca6207446d8819097e150c291807f188621dc0fd86bf080e0fc41de40638c222ae456182d105a61d0c031426b87fe2834398830b087e15244fc87cf14f21a4c3b1816315f21ce409786f70baa145c0d88735084a306a11cc43315822b0c20b823905a62ae41bd87d106120fe43b282a7020a0e1c25883ef15c607461928321090505162198ac10e3227dc3f787cf0d26218c09188690dee1dbc3ff826b139a2e7208fc9410d2629e44cc83e90aa60f2c2a6868905fe1d7a031c4331582026438c8abf06f62a3c54487ef00c6047c3b18693000e0fd2031c7631ca2394c34288fd11ea02b407984eb0bca1f44442863b063a0c6c3178062823f31547148ab908662b0438c8cc31a9a047c7328ea71c7a37ac56182c30e26375c6908703033a0fdc16b840b02e22024409852519f6208c39e85231dae294c5e3814512aa250475b8c7910fa1afc1de851f0d423b3c1f48c21079603646b98270828b2b0c34987791049047e53c86930dfe1ada04ccc5514f21a4c56184331582052409c8d4d19860b5c08f8009028a389c4448a51079224446eb8c6b08e619e46ef8b071c6238f47328681158600246a68c55033a0b5c205817119f6))))) (q (q (q (ReplayFast.packedGroup 6 0x46e686811b05810866122845a836303c410c40e381c6039c0d8400d801a10722b4c47f033a16922afced112b9157676785f68aa33b3c4ae44559bc211522a6ced70d7d14ce6bf873c88b3116439e45258a4a1cf2290cd7f1031145e22c88268a2b33d464245138d7a38ca239cc4b1c65102e1d78400823711cc08d42358d26102a0bfc47302fd008e01185c883f708d455c8c5515da07ea239c07f08e513ce1ea889e89c306d444f44d390aa197a0e2c2730389133e34c86c4891b294434c80fc89071fd465044818cde19cc2af407f80fe045223ec96f01ba1002238c2bd0509074e0d28a7903360b642a4819f02ea111c14381d30d4511b653987cf13ee259c2fa8143160905fe378817f058110ae2158a3088cf1a6c463445b8f9e29bc560841713ee03744e9810d096110fe5258b6a87d70fac3cf442f94de259c52588890a5110ae5c38a368833267c55c4321888e0c8214bcc970869086607c8699052d082e2fa89f70cd507b610c81ed0b1507ae10581eb0b15104e2a186ff0de5102e53c85f50ef22c0214bc5f50f0e0a5a10ecb1b043a2b3a203cd1d0f4906f60de833512d60cc21fac70d15450fc6547878e87df272c60e832c87d325541c9812e87b325540a9437788e21b721b7c3f906ee0dba1ebc4ef099d0f4e4a988a110f10f3635a88a314610f2e41b881e878f1fbc3f58362878b13440f243b7911222ec398815287470b2c29342c19a1a330c1d28d150582343433a85c6870f2a4c1c9877286ab1aa43bc8d78868f25dc56c433785960c9a190c321050d0cb6308861504250ca63778b1c84bb097456843278726149a192c5410a290c8e4258839103d0c863e684d4863b15ec52c431b9482298a185c6ad0da10a9e44382a685ff1fbc02242f99b0a17041e242e596be0a4a163ca4b0f5d0abe4a888e0854f1f2417c42998fba38c2138c9f708da2eba135c4f90bea040413186151ad9098e4fb85f5097909164fb8967136508fe4fb8660847b2af40a882128473178c143422182e61be20e7c4e706e1046e08d86750ee106c63e581b0836f2af4110832c8363111c0d4c9f709a90626336856d0cc901ce55f830900e5061e2fa89f70a021e1c25e417b8c162d7a0baca7313ee1f3c2fa8447137105163e78a6f075e0eb406e83d7118e1cc430441438f9e27dc27c82bd0af21fbc398411f8bea27dc6a384a4823734846958c49030e171a08ac3a3166903f653980fc822329cc40a40fd911228da077c51f0779033655c8c5515da0912061ca73091902b603e85688153030c1c6833681431b0c1ec4071828e30c2023c0470142251454980ff00e10286003804715261d8c34f857c81331f3c1e3407f85ae2bd40c44047808e2b0c03f8009133d01fe2198ac100fe2b0c55f8099060a0c2416d8718813301fc55f837b13b501fe023807f12ea25dc352806280ff01fc02389530f9e2b0c2198ac1157e29bc04c830b087e0c14184854705b60ffc35289f9022a214c1e689b6813301fc5068abe81072604143407f95862d84023406392a62aa42874047808e245c0238ac315720e4c55f82cb0a4d011e62a819d00c62ae412c8aed1dae2b0c73284331d4e2b046f587cf00fe1a7c537809901421a0440a872f1112375c02384250e26330c16b840b0d8e0334713889d1012204c292808310f62bdc71e88190a4602a44118cfb129a3532054c6811c7a294c5e388030d7e0ef428f86a11d9e3adc63c4083819a389c6f5807f01421cbc3898dd718aa067404c8ac30d3e29bc40a8299084a330c16b840b0d8e10cc56083af15722bb448189e51112227440488130a4a1d8c03182590f9e011c5448a8f0d023b5c7328ea712aa38f440e8819015a148c482874d055e353475b808319f62bdc05440cd819a0264561807f0d3e29bc050881508662b041d7890308261cbc4f2840d11121f3c55c806306f61cc4293832906460c9c491881d072e27dc2a788b1116e154426d83ef156606dc1f040cd81322b0c03f869f14de028440a8299084a1d8c1d7890313ca1f3c4448a89151e1da44aa881d0c2202b615285d513c2306a050cabf01322ae456184331582028420b8137015a0c243b28902815b02645068abe81432afc1bd809906ce02846eb871318aa067466182d708161b1c5618ab9157e38f4714809900fe29bc3e78deb00c609645768ed71cca10cc7538ac112aa0e5c056830b060a0c2421f8047103a0b6c2a783ff13f210ac15785511d6e020c6218af703f6321440488130a4a25340288d4d150633ec1a388231ca21e32056cabf01322832050cac3157210cc5608abf006202841bd817b00c5028656183090eca244204cc4331582018c55c809912aa1f3c03f8a6f0142222434f8815075e294456182c305a60b443f78763015a04e420b89f7069a0e1c21780cd06aa046c29980ef0baa2a1436b80510462043403e80b707de11f454140ef8272111407e80ae815b10cc56080631572096404c895510f61f3c03f8a6f014222240238af705322a2434f881515860b0c4568a511282254416982d10fde2bb476b8e651d4e02b4299811f0222330c0774111822203f4057411f9572096443d8cc30f9e29bc444804715ee2b0c16182d305a21fbc5768ed7088a03bc07e80ae82370c8c19384d307f1033655c80cd158104462ea876314a21a7c435845b0dae) (q (ReplayFast.packedGroup 6 0x1e2436e83de81032b0c03482e705962b044b384cf1336020455f41a1834219e455c81b11a0e1a640b78787158601a41738a790bea0b2c0e986790362341c3c38ac300d20b9c53c861502a2053c3518a8b1a2606aa0e9c57b0d7a12f427a831705ea2afc4aa83a283570c5c55f41a1957206c403482e714f22b044b389b1052619e468387871516184430a8690830f29cc34c854b08b5048e4aa8c5a80d32b0c034813f0356105c47281231572061c37e89f70bea089c53c84951b020fec34986b705a606820d5c1870cc22b02091c1870dfa2b0c034813f0cf216fc091816e830f29c434c8187158601a409f81ab082e23944fb85f5044e129c3e78495080225e416982bd03422c043a884cd0dda2eac37b8c7f0df6286c0ba84471282254446b89c50dc216ec1d98a35151233020c3c679030e2ae20d5c4331581048e0cd87410d99040655787130406208c529862480d319e44fb85f500d229e43e781010d261de4308867f14c22c044338123157e067c003847704ee0d0a091c37b060e20ac5eb886282032b0c33c80690d3209740d58bff157e277c4448a7913ee17d430a8151029e040421c83010d2a048c27f81d286032afc254839917bd06ae3e78a790cf2061c55c89f700d22b0c1bd830717ae28343f782d105a6218c0d586cb08262f0c37b425d89de1c3a107c90109cd05c638c87bc82470d4c32482e881ab20ec5af40698cf23354661831f0cea1ddc20d818718aa356c28a85690e062ae40b881231b0a0f5444f80690c221de413184ff13ee29840b1867f1bd608d43cf80f90fae099475385531cca114c6eb8c4301aa3adc20e41fb928223c20b8c67900d21de413184ff02c605c4538869904ba104a0b8cabf0cb2294438b868b0e9e09dc2234123962a1a8206ac1fb1572347c58a867a80d319e466a8cc3063e19d43bb85690e06353c0b88cfb07aa227c0c38ab918aa1c940918069024639946f58d4f0cf23354661867502e233ec381818715723154392856114e20c7c3bb856907aa227c34c8e3d01aa1f3c33c85f50c2a0404561814f02a227dc5388699146608b418688a512aa2afc50a80c3022235bc34a40d59bae1c4c557846508b2104c22740699cca37ac2b08679030e2ae471e84531bae1c4c557846508b2113c6f584530e26375c7328a711586050c034830108da154c7538eb7083901a61078069118e0352229c5f515860b0c4658b5a889f2afc7138b310d0233ac753855c88271f3c33c85f50c2a0404561814f02a2061c55c89f706f61cbc1fc87d11056104c49a8863161e271c4e6835706a621a43c484528247113c23b89f70bea29c434c84ef0f9e25141328c77024627cc1118b56889f29c434c825d157e2944344844e84bb19e42fa89f70c2a1414561814f02a2117c23b837b07f229c434c84ef0cfa1f3c3e8889b0d1231dc54389b90b26218c22e825c8e4b353c62487250d4115de49787eb0aed05c618f877702e11cd64528a0c8d7718443bf86ba8cd727dc3e787d311a213e4255465f959a306a2e9c7cf14de27dc271812f897e04ba2bcc89b0ba5155e32f8ac281ab155c5068527001a229418289550af213744cf85030a9e2ae406a820f0cd51cbe0a78151150201a4463440387f2100a348c2230aad06ae0d58b3f0981107662f8aaf083907ae0f58acc87230e445dd441d9c7a11942b6841d0d211c9611d8d2084cb29cc4a2889b0f861c740618c7684bb099412e471d8f862ab238cc9f916bd1c3e23b819f01fe0a1a37fc9cb0dad1bc62a388988c83330c32046ef928a32aa375c671192d192612b8648852f1e1c5d682968cf72ae462a8aed0cf51b8e5af8c0e82e3106c0b885150476220a269c85709a51b6e42b89648daf13ac3388a0503051b466ad841e8d8b043c25b41e1931e088c0f044f18ce22a6c2788cbc88b703ec07b80f30f0e116a0d2cb850349060e2758182849b1e1c17441a5882209340d284c10c9218541a946c385d2095c28545058eea141235fc9f70b8216ba35ec5f50d321e1c0b78949097a13d417a45ed8bea29cc4a280ff13ee1f3c2778101088e17b2351c6990f0e05bc4a48a8b05e90c066838ab90dfe150c209830110151a162fa84ef0d0a2d6a350c47f19aa330c33a8d5b15e51a465e380ef8a4603ba32ece450dd61972344c4ef0d0b03fc22346798cf2253456146798cf2341c55c467d913613bc07f8aba86673adc19946799586011c0a48a0a87af226c07f83d6899f29cc26742f594e61b6c17a466b814a2e9a32ecd0b0cb919864e08b0e8cbf0ea43ce465d87a203be63c880301dd171e6f585610b8d196644b88950685195e3898cea8c4b2f1c67586568b5b14942aece4514a6148c5dd8d0b094503be2a8855d01dd128e75b862488bf1e2422f4333894621f42a685ad0665195e7228bbb051e1896251887d0a9a0ef42d6c51f0aa2157c2d68aa48c332fbc2a845fb978e17de63c85508b5b180c753400b873a002a2b4c41b001512b62b4841a883f1c8c2d684ad083d15b652984070d0215b22f6c6091371076655c895303b11756536886e8b93251456a45c78e2614822e1c1e30e8d145e3408516853337ac14c45a59d6e2a922c6c58d0b49170634a8b3b06ad16962c384688aeb10d433e85748b371c4c675456d9c5233aa22dc9f3052617a437c441d9c7a1162122c72305f1) (ReplayFast.packedGroup 6 0x1fa1ccccd5063e1ddc286841e8713152c21a8bc086ab361467d80cd1a9e0a6a048cbf501220caa0ccc199033610ac539433594e60cd21a5c6a914e628da19ac4c5146d077e0ef86dc86271854308821085ff2a4c55e82ff158210ca17fc3ab07f50b7e12b877f093d015619a802900aa2cba159c8e7128611a20d8cb730051048e2a582df17c6237a02bc435024500ce55b800f0332088c0198abf060e11e41bd8d5500f6179c22681b100ae169a132cb41050d067e3548a6682f7111c4d18ca8806700cc55c8a7a80672adc019417193be2ac2019c03308662b02089c60b02e1035614280f518760a4c4f283cf02f500ce0898ac300660b2c1d48a21157e0d2c2cf80d517fe1854159846f05d2277c2bb403395860acc237819f0066131427f826280670c4c56180d5075227dc019413d8bea1bb2019c00f05662ffc30a846f05d229cc089819904462d7c0198abf06f635543e8882b0e22286a019ca7311121bbc50a82ff006503560898ac307520c4c3548a73056611bc06a87110c2204f42cf834b14420b2c55f83550aed04f65618113027a0c4c53982b30d5203543888a17143211d433f826515860acc27c846f04c5099614980050f860e24087810b06ea109c132864507aa19fc149861107fa0e2c1e3839905090f562268abe871318440078199044617f40dd8abf00fa0e2c1cc89fa86ab17a438686f481ab044c007819915860ea409e8a171426286418986a9056611bc23a82231aaa1ff438f8aff05da2afc037810706ea184446380d5118e184403e8a730b3e0e4c57480a307aa0e240c183cf06a90e2655f892f13f61aa41498543099503560cf804507ee04bc32283650716159c1c480d50d1d0f5630886a907d904f6007819915860acc23782230826044c56183130d5229cc1598711027a0dec510867f0fa220ac5c0413d8626003c0cc8ac30566088c55f888914e61aa4388861108de11d433f813d157e29cc35487110c2223a404d413d8fb201f403083d5027a14da209cd550e3e2afc03e888907ee1f621f6c3ed036614ec1ae43f791da23a456686110cfe10d427c842c87ab03d404d43b191d20fd46b5843486272b0c089888f0f2611d40cc813f025a0acc0a880510c2a000416883b1059e003c11d808b091e001c089819907e60114055850f050e12fc29e849111d22b3404d873b0e4211ec0f48c1b056a0e3c60a411386220c4c0898b3f15850ece6868cc3063e19d43bb83b30a1a1c8a1d9cd0d073a330c18f86750eee10ec28682f882232eb421a87cf0bea0efc2b3850509a625044a8811087471d3c1f940d18a9e150c2fc80d087171de41748a73142901d62768074862b2a3c4fe825394ee1b92089c95904a6095c5ff81130fde17d41838abf062a27dc3e78ac3077e0b2c161861116be0ba4238893506e2026c49c893712a210dc27341138f2629e44ac825317fe351c2fa8113055a27dc1c588a70685044e4ac82530626044c1c588c715850e2e53c895904ae2ffc1838abf062a10cc4fb8ac10aae18445af82e904c60e2c42b8c0e871710d450a8afb12aa2dbc2a1876d08e1044e21c829d12b2094c3c9825717fe1fbc1c583ff14e627e430881131a8e2964223438b88662b021a9c87510e1012621380490d810cde3898d56864f29cc51c416f9516131c0b74321846e2eda023c047156d0c5e24385a10c850c365468b8d04fd0c0616b8cd50cea1b4217ac6a719f50b665508abc859f2afc14185b885731f6c54b8ce5088a13ac3388d0284ef0654644425d9a1a19d417c41cf811618440e742459a1a0674181847f0876335466186751ab60912113cdeb0201087e1fb86c70e06343418141019bae204c0804207957a2a243b38bb683fb0dec05b41e184ae1de43cd41d3937a2af20d8cabf06f60e2a023c00f008e2af20d7c4470a5106b60078abd0ef2001c33b41ab8b4a157a0d2c00f157a2a4c0078abd000e0b3a0d0c21f164a355a0c3c7eb128a111424c415d99aa190209ecabf086a0a4c3ec8005084e1a5a097c92f11362e840fe41118fc20a4c14289390b7502063e7885909fe11dc537812e80d3226c39a404392aa2514116400f81022ae4007866115820ac453c8ac300d20b2c34c811102a2053c09e843905720ea40ae81a503c20b640d782070a9e09f4021413d8d3201a40408ab90726003c33c8b0f15860b2c30a8151029e100c55f87a3044626545d6869504ae1de4281879b03aa1c52088c67908ee1a64034808115720e4c0078661158219b453c85f515860b2c2bd811101021e4c55c411185b21c542a485030642184c3324081830e003e561806905961a640d08081027a0aa40d58c59001e04440e941ab958210ca040c06903420e4c56182e70bea0b2c23b8081036215ec11383a913362afc528876d0356184430984c1064215945d582ab0a9209dc2988257094e1884220849f17fa051c21c81ad0d961ae448d8782844f2b0c03481a101020b2c0d8839305ce1a6453c85f5044e29443d1848d079225d4315825d14f224644938c0f04ee1bfa12ec337035618444e5854917b6084a113cac300d206841658abf0d0a0c9a0e9c403157d06c60d0808100d20e4c56182e70d3229e4165861502a2053c2018abf14a20f240d5cabf14a219e423b85f5158601a4165876d09521b5c4f489dd079e14142788a610642))) (q (q (ReplayFast.packedGroup 6 0x1cec3968b6711120364012802d0036222407d80f90f8a022c4cf8ab71586052400d89f715262534116849b08e2153c3f7844302ee0ffa016cab7129a126c3a885f502ca049c1498acd039a306c2808421157204dc3a140259586006c3a783f3111227dc549874d0e762adc1ab802501f21f14045822d08e21d3439d80f914de2f7c21a89fb10862bec0988270804b1cec4fb874d06ae2d9c3a783f3111222b4149807d007e00b45048955004a22cc0a9402d8e7627dc3a6835705262a4c5b38ac30e9e0fcc44488ad007e00ec39d89f70e9a0d5c149874f07e62d9c016803e807728241b3836901a20ab42f885a9118e1bb401d893081a30a1c29540ad9586253408f40a393ee13e45264049956e2a4c56182c30e9a1cec116804912aa2b043e7881d082a10d423e814906ad022e3e289f712aa12ac2808ab914de0ff203ec11d199d00fe0038a95088e29bc294402d94122904245873b13ee1d341ab8293156e22b43a783f3151e2d9c21a82b7050e17c437680a3039d006e561874d0e76002400d80f701f6026a00dca93156e2b0c165803f005a2ae463682f30726006c1c388890e761d3c5448a8f16ce022c338867301b202b42458a411412139c09e8223001e00144808bfb00fa1f1c46e80ef1572088c007873b16ce1d4410081b9037e042c10480d0827b17fc14982b7014604f2056ca9315860b2c444803f005a2ae41c38c6d05e6022c338839315122a3c056874f16ce001c54a844714de14a2056c2930f66316c0b5820e8147088c007818b015a062c111800f0a9e05845da865501461eac0dd82d5050d02b6234825104b60a1c1dc810f05da06ec1fa80ac81df062c64040d99582259c52589e3183209243db408b9586002466a8ab7001e34341ce803f005a315423f843b15722bb4444874d0e762d9c33a800718861564391825d011629bc4448b67000e05a47538eb7156e2a4c55c839300361d3439d842d0a061b0406c8af716a6375c66a800f1a1a002c1ce8c5508fe10ec404844b1586310c1c38e2715da39945b38675000e1a0407782cb027e0aa45fb831c81df330c0fa863f10ca03bc5e38e3d14a5022e56081690f7216045c9403f8e9e0fca016c307000e00b42b5874f0e8a0792016c88914de1dfc30880091516001c0d7825f111229bc00486110efe1704336842d007e2c7c045857b027e00b201fc0090c22170453782cb02f615ec09f8239111229bc00386110b8205ec2948a4714821dfc336842d13de17ac12f803f11ce22e43b082fb0b9607343ca857f17d2099211cc58f178a134411c41af886a1aec2c784d105fe14e40d78a8907890c1e003842f158100b630885c113de17ac3bf89430b0621342c5803f11d600b40e682fa85ff222453786110efe10d435d858f09a214e42e68370835f097c4448a6f000e19b433786730bfe2b8435d858f128613445688539148206ba024c007085d007635282708037007400d804915710bae71e868119c501fe621807e85bb278c257829f93c60a7a16ac10f07710b161858b7883f707ec2dd405794e6015c50a429f89d6136a0f7c6d50c220a94539852f0245020e55c877f14de15042ad8be90c96020a06fc7cf0b15027e169880c80ab018402a4033956e2b04052809f01be07bc38f400780662af400389f70f9e0a7c51384d4853f2af43088abd0d521de43cb425f94de27d41f842158bb21c7a102ca0706a1069655c89490649063e017819b12421aa455e822316ca08543cd861504ae0ba42f640a19bd615840d082990141063659082eb11c500be0178a6e829b06340a6403781b600da0adc223064104be1fc82ce805f249c490802f14621a2207fc7091069028671e86810cb900fe47484810e0a1b72017c033000e2af2010cabf1c4e1a04050401f803e2af455b813f16ca06540cb88c7176629cc656850b04ae226c0108a5b0bea00bc00f8abd156e04fc5b28195032e231c0198a73195a10ac0b482ff157e181416c402f9582105c2bd840b04d60812010c01f157a2adc5d9813f195a193455c401f956e03fc549801f157215cc010803f158200bc4ff82c50efe187c20b840a805f03fc00f8ab9005e2afc2a38347053d00fe07f8967003e2ae40178ad90de2187401f40ff8066007c55c877f0c22146c35440d392d20a1a01fc54715b222642ef84e915dd007e00f803f009f2a4c1a780ff115a0f1201fc0331526008401f8ac1082e0ea44b08779092d00fe00f8a93007e1acc241812e807f2a4c60f401f95262adc55f803f00660694183801f0d52224c08f403f91362a4c539868905a900d60868588805f226c5378810803f08c455f801f06f600d2010c02111360d641b087d109b9008616589f70042056c34e85c909ca17ac252402180422ae41af82cb16ee140c16e8ab70a9e034c06d80d90f9e17244fb87ef152629bc2bc82b1052200fc44d82d106c20b4c55b8647111e00bc463887516a900fe6a3898d02e90086165899e803f2afc1bd881a8033006400f8021007d00be56083c307522adc5d983af15b20f0c0c7846b156e0b4c0178bb315822a4c14e8ab7009e0f0455c89ff04be2afa1e1cab717662b041e18a9311221acc2438abf115a04ba1e1cac1082e04345cf8a90831f2adc5d98ac1075e0ea43b2818f152629bc44d89130785009621a802505250f1e55c8c5515da) (ReplayFast.packedGroup 6 0x315467d82c10201048e2a4879911722bea090c18f03d103fe222886b10d212ec60b81d30d06306c4a681a70fbd03be57d88e702da10d443584bb0ede074c4a681b280af00840b28a5b1585012e010816501de2294188802f15822adc01084210112021c481804b1222330c1828abf13be3a9c713800100ae03cc2a980cc80af18bc0258a9316d6015c56e84eb0fda02d452640ef94b62b0a066c713152639946eb8ac3063e011c68683030d8e37ac3408e3d18860e9421d88091026080c29180ef008e343418f8303074a10ec3ed8cfb1b0a3534066894d0e76067a077c82314a62f1c401854d077a03bc2a88eb718f102d6090883d108618dc06184b4814313ac222818115f20e542a485e115f6098447388eb054a17943b080990b6e146202bc9df05261ecc02b4021956e059400080210c2208ec2fa83ee80432b0c1828abf0622048c4ef802f156e3a9c0b28a73010e022445280b513f22d7c0508955128a25444a0804306ce24ec0c480ff158619fc361802081ff10d414281af15f5028655f89df13f22d7c2a98ac30cea335455b8ea70d0229cc7138e3d186a265c1c58ba50d86093455e8d4f0476330c62a800f1a420c7c25682451ab61c9475b8d0d043e275c43f84f3014102d65618305157e0c4409189df005e2adc7538ac102ca29cc04380890002229443987bd0c5e105401080ff12aa30d44cb8acd09f22d7c56e84eb030620ec3f6863b016a030c5b4818115f103fe4528089010e0c441828abf156e1db40c489df14e6000406a87ed098a03fc4ef8a7309f22d7c2758a99108220ec26d80b511c622cc51b40ff886a285457d884112a225040d7402199aa330c18f8b350ad21c4c6eb8675157e37ac3408e271c7a1f6c33f824d157a353c11d8c55001e135c69082451ab61c94686881310fe208c2e38aaf073e294c67582fd07a2391407f8021094506be42185950cca291c52084e68313277c53985e90bde035457c854915f610d45af88411076030a091c305157e2adc04381650726048c3b681890ef202243088a73114a277c174817b01aa21245af4123831200bc044831102ca2adc1828abf00d622945a98a930096122c5618ab708c6048a0c4c165156e08ec1c98305157e29cc0438089000222942fa83ef13be1a1413589f716a631b40b7893b02f703544228a1482df17a4174866d0cca140c42b88510e0105ae26d816b16be1ecc1498323031105ae42483ca805f2adc1828abf005e05941888ac3085e296a017c305005e0c445398abf114a000426281688143080c1cf80a0805f1fb401740b5986a2b3413680b50eea09bc5a8866513e220ec48440b58d0e0d744ad8663052627f441d851903be238a017c16b060a2afc3098ac3062205bc27f816b0112021c1828abf02ca184c5618a4b14e622941bf87b9005e0dfc27f8089010e0c1455f81650c260c4453988a50da61b3c5a981270e3a277c4a589f910e60494394893c805f2af428582230f3624f44f184e9033600bc0f38cd716a61c744ef8057159a1114089851905c2038405a416f82de10bc285416f93c613a466b817082d7095c27f826282cb229404c8ab882c3330c180411b99aa156408d414981de0ef209ec3050c8d049e4aa891906cd048e35482c311120024308877906fe048c3678ac1082a049c09e8ab918da063c01f8756827b2eb44a986eb0711049e4fc87bc82470b0c4448a73001218443bc837f151e2a245498c6d06ce2ae44aa854b024607e432588e709020a5c1e78409082a2b0416381ef024e0a6c3b085d713aa30ba093cab90a9629cc0fc86a9024d04b655e8b3f16c9049e0b78ab8801f003c55b40ef8a3e001a06cc6b519a503464fb8a790dc5032e67582ea803b2b0c004877f0c22140400e40a38a820aca045c8890c221dfc26884fb085a19cc0248b670fe61d843b385630b822a2c0038ae114de1e3c21a89430b162b444d4831a80fb22ec1ec836a809f1b740a94049958600fe01d8007009d009601d8007004a1a243c5403b800e009401d8049111200fc5c48a4700fa399455b808b014638f41db8a6f0d02267c3e782af1c4e193c55c8c55075e25dc57683fb01a23a9c6f587131bae06740078d0d06061b1c66182d70876202440982030a4619d4003894d19aa09144118a53178e0ccc5dd8e4519d6032c55740d19a8e1adc32d8af907021942056c77d04a5028e00480a30c221de436d40a39112028c4768152814729bc0048889015a2f7c05140cb988607d2056c6110ef203ec04d408b800e009401d8889007e2adc116895514de193c0eb8a6f0c221f3c0a98a6d11d2026c3bc403f915a00fa03ec007085d0126003842f158100ee003803b085e2b0201dc03b15721fbc0128007156e088c16882c305a62a343a188ad0c2200fc02488ad01ae032c1a140498092126c53985f50cb605640f0867f0afa0dc424e86ed0c522ac2024c12d0556079201fc74518f500ee45686a509a20094003878b12ee25d45bc8ab7001e088c16882d30d4a196c5998ad3055615142ec830c804b2a4c3a6873b0e9e27dc0518ab7004a0bcc444804907e602b41ab843502a625541b387ef022100b607b80fb0fd100960518025156e01ec3a6873b0446003c56180a313ee1d3c0038a6f111210bc560827707e602b41ab843515f6054c2a784670e6100964fb8ac30e9a)) (q (ReplayFast.packedGroup 6 0x29cc3548b5f0bea1de4131867f01ba1bb4425822d02560a12020c0070081022e003808a814f001c053424d800e16b2125c007064d0926003834a8473001c1994235800e0cd2113c00706a5087600382268433001c199420f800e0f5a104c0070855081e003843e8403001c21741fd800e0f3207ec00701f907e6003865a83eb001c5b541f1800e09d20f7c00710e107a600386ce83cf001c18741e5800e14a20efc00717b1076e00381e480cf001c033408f800e023a0ecc0071879075e0038c0082d3001c0b441d3800e193a0e8c007146907360038a3a8387001c51b41bf96e20a1a0afcc5f1c7a057a0dcc44b087a05020d5cabf1c4e18fc0a140b181622afa0b2ce3d02c9067e28b81b88313205c55b41778c6e2cac087853e82cb1c4c2b6415f9a1a107c557871302b1055e6eb81e30b86144c714800905f9055655c8b790d1903be0778aaf0cad04a64fb8ab912a61dfc280811d16f220a40ec40b989da02e2020ca6f156e1e8c0948040829329bc1e6808b878a1dfc30880490eaa1d843b3825f111229bc25084fb011610b44f7866d06ee1aec2c580a313460c6c5684137957a062c5898ac2810b2adc55c83af085e2b04561813702720d340a48177010a02ba0a4c42f15822b0c20b88e4828b3a9c457845103560522017c9f7005d050e3408d34828338f407a413b88ca145a020c10d04622b5c0204105808e1abc3bd8c0515b607dc17640dd8726193455c40cb8d022192058ce270195029e45588c1146d020655b815f158101de7528bc707a23adc5608ea50c06062200fc165003d012e42f8b3d0a06075200fc00f157a18440078abd003e2afc34f87a3010225dc0078abd003e2afc03b828115122a3c02389f714a21a7c57c85310fb21f3c47388eb0096003c55e80470bd630ac2ee851080971f4c058857509f2012c4d3408192ee007c55f88ad13ee29443e782bd008e27dc0078abd0ef217d41a18a6b06e2076c3e94077803e222455f404b8e6e10b200fcab706f62b0c0cf8ac113ee02ac3e7814314de029c06e8ac3156e007c1bd81410102067c09d80ab014e29bc3e78ac113ee105c4bc840105a60514561801f010204ec0cf8ac1082e25e455b814114de1f3c055807713ee0dec08284b113a6174c3e881d115c6036c66f804a828b0fe41b4821907d10506023800f157a1d8c308869f157214043bf86a5162215ac4a9866882772adc1bd81410276055c0aa83f906e60b441b240dd875e03740a289b706121f44304419f803e05940078abd156e0dec4fb899f0d920fac55c88a509fe24741b4415988ca15b200fc081003e2b0a07ac5210a661a0429a40f190ee067a053c8a5097e1f442714081801e2af43088763014e02044a88941008e003c55e861102b21de407880f501350566023800f157a1a7c208820713ee08d42fa85070b7902060078abd082227dc23b808115f20564271850e837338a471e852480c32afc18282ce804701ec0f880610046070c1d041b383161cac362897c835f347c33a887e835b23ac5348afa834f191c02a41a3846e088c588419f8c320522063c523018d062643b8188818f21dc06341898bee05220c1c465066e2abc71480091bd5031e2fd814880ab015419840b18cd60f7a054c0c7016202a20c0c2230e5e068a0bfc01516b105960d68ab682930524003854c825724bc2aa4123846e02da07cc0f901ea03ec4aa89968223298408841018316087207fc77d062900de01b8ab68123323404840f383fa2ada077c17f023503360078276816b003c33b40ad801e23ca053c00f0eb502860078a3c8113065c3ea4087801e2ea2035c00f11f1015e007824a809717d4535402f89f22932010c08701120084017897f004200bc1828abf04d22af2017c9f7004200bc5608089122201ac017804b0916008456184630622015c3548165156e2bb41828abf0d0229cc7138e3d010e022400088a501de1fac73280a101de01ac017804b0916008456184630112021c4528311060a2afc55b8057120618bc66186a91482291c4ef8ea714e6389c0008a0f014e251c3a48122814f02b454784eb01fe18dc08783e1014e18ec60b88e71282054a056c553019a10d41498afb0a9230fc57c40a1815a02844a3854915f6310c45c81010f31028655f86a914e6193c3f58e650fda240c3178a41148e277c0238001025603cc27580b501fe028431b412b957e2adc7538e270e26375c661831f008e343418186c71bd61a045398e3d18860e9421d88091026060457d88e911722e9402480990cb6353462a83550582208c5578ceb0b5903fe09589410bc903be035802f0096122c0108ac308c602240438311060a2afc55b8057120618bc66189df1d4e389c56e855301de03340c140ef80d600bc025848b00422b0c2318089010e22941888305157e2adc02b890315ba18bc3548a41148e277c0b28aed0d0229cc7138e3d000202b40908e650312310c08080ff01de1c2c0c041898096015c3548a73060a2afc00088a50312048c4a34189804201ac017804b09162b0c231831100ae02b41828abf0d5229cc0448087114a2adc4818add0c5e290452389df01fe03bc38585490cb5060e1828abf13be2adc5398087114a30ec6628a148303152432d41019bae330c18f80471a1a0c0c36383a5087620243898deb128e1d2c2b58d4d1d6e) (ReplayFast.packedGroup 6 0x7641b3895502a501ce55b802d15862afc111807301722adc0168ac3157e0dec03d8069044607a41248ac109160334197825d02a502e6009821102a20fe422680c5017e2b9434d88c6810308f40408242812b00440444073956e00b45618abf06f601a4111879b043607640f48151029e0044560827f051601ca046c08d012a10ca044cab700f60fe413f89930192022204acab7005a003c55f822315822e6c0878989051601ec0668487000a2b0c0348a7306f601cc2dc832f118e0084093812d11be1cb43a685430cbd023655b802d032e06540cd8abf1586088c046829d02a2129c1bd88c7024e02541398807050e15242654095956e2afc0348a7315820a2c3e7818c811b00b45618a8d05a22adc55f802d151a065404a8ab7005a2b0c5468abf002206540cd807b156e2afc13d8ac306f60fe40468091076a09e204ac12f1581004e55b8013002e06540964031956e00c43a1408184aa084a034c06911122afa034cac3156e00b41bd88a5113628341b4809f002201a45b08ab880ff19fc5e44069889a1e14060869b167d00e644d8b43156d00de55b8b83168500b655b81f31a4200e40238d0d005a270c62183c6805b2adc01c8047157a00dc561802d157e07cc55c8aed18aa35346248c43058201a43548a73149622244b381d080d302040178ce4807307cc08a80390cea3354690818915e500e655b803703e62ae45768c551a9a31243818c43023500de55e86a9006e2b04539802d157e22240b44037805a2afc55e8037003e076406e403798862adc55e80391d4e0764732802d157e35340f98c55033a34341818037022a06d43538cfb08ae389c55c8ac300d2375c31f867f19aa2bb41d3802f01ba18046f580ef1c7a093203ec975068501a6308867f03b2019655b888914e608b44fb89df01f20b9201ccabd0d5229cc0168abf111205a201bc02d157e29cc55e86a903e62ae456180370072002462a819d1a1a0c0c55b8d2103e631540ce821f1a9a375c26b87131d6e00b47138abf15722bb455e81d91cca38f4340807f05ea087201ccab70272105c086823106fe0b0c4448039084605a459c817905120b8c04a83e307ba122c1e44037956e2af40168abf1a1a2b0c0048d4d03e631540ce830319860b5c2708e270d4e33ec3dd80cb1bd6076455c8aed1cca1aa45398d21005e310c63583e500d20dfc444803702d23394753839f0a460a6467781a1178e01940a24069956e2af40168abf1a1a2b0c0048d4d03e631540ce830309c2389c3538cfb0f76032c6f58ab915da07647328dd701de101c5e3828f05d608040a2406583b23994175402d95862adc55e837b03e62ae43548a73005a01ec03281f104122294450894700d2278c03e80c7049628fc522832b028e02e455b802d157a1aa45398065041222940ec837b018e092c195814700f62fd4034836912aa22840f882b101c102e621380b902461d643b7877d09762b8c41086390ba22be2070c9e314e611843e7828715f213a450382050b8a1e02063c96700c901f655b86a914e60824452809112ce092a034cab7005a2af43548a7300ca082445281d9058635da032cab7005a07cc55c8abd03b21aa45608065058601a401880c70322222403e80fc818f041c5604069956e2b04032802d00ae121c0f9807b15722af41bd86a914e61de4308815b0db21adc2fa81ff0dda18d4002882e80cb2adc3898d2103e631540ce821f1a9a375c26b802d00ae343418180650d4e33ec2258ac11d4e270c03d8ab9157a07641bd8aed1cca1aa45db815b0632310c01480f315ee038415c8c49087a06e403487131bae2af40c18ab7157a18443bc81f315722bb462a8d4d1a42031c1cf83e5198618b408f84ff0415031e75381d91cca148c6eb8e3d03c6055c0b28e45178e0514017839080d320c41cf81e31d6e031a032cab718860f1a016cab703e62ae455e8aed18aa00b41308ac100ca2adc0ec82ad04ba185c5478a8906f61aa453982c3045a0a3412980690ef217bc4fb8a7d105e0dc428287c301f219cc47185db1641019603f8abd005a185c07885cb00c903c655b81f315722af41c3801f1a1a353462a819d060613843538cfb036a34844e1826115823a9c01682ad04ba0dec3e785f312ee05cc078888903ea22ec0a940f19c523adc4118abd03b239943898e3d1bd6375c62f80f50a4635341328c4916462014610888501e109966f58dd718be1c4c71e8aaf043a031c1a489d084c3201c016c1f315722af41c3802c84bb2adc1bd87d1145e1cc20b9ca730a8624940b9825b91ba236c45287d084a72adc018825280232adc008801705a22a02106c7cf097e0a1c223820d10861e9a106c5d50c121fe44238a5c805b1aa453987791a8e17d401786ed005a13fc25f8287088e05d44c687bf0526210c10687c0805b27dc0178779005a1f8a129cab703b20b0c0068a9e82ab254c2a583d30a1e13f40aa41f3956e2af40f9837b07a601ec55b89530a961dec3548501058a068c2cc41f3957e29ea00ccab700f607cc383801882b32a343cd40c79c7a05040ac80c6807b2adc243807b063200a401e8290841f066c0c58756807b181c01e41d9952629cc35481d912ea083a02fcab700be2f3a083c107075a1b7a128cab7152608ea0d0c59b08aa0684203419f88ca067a06ec9f715860b2c0048611156e)))) (q (q (ReplayFast.packedGroup 6 0x32cc031401b80022af40c58492802f07dc38f4015956e000455e8223001e062c5b68b65044a1e6c0a88b1b071a004c1b7400180d2000404c8ab880032adc0168ac30d0a006c0008a5b0e8600440128abe80032adc00d802d15861a1400082b100d2088c00a82570ef207841968013177a065c463801100422afc02280d0802b005c2fa87cf13ee2b0c00082b100d229cc1948bab04c6005427c84ff14ba0a4c304820d10860ab4307811104ba2afa00bcab7158600b4111801b0d0a005c54681e100d21f3c539804314da030c0a985f513ee0c4c00a882f048e297200dcab7158600b40a8829d0446129c04b400180022b0a00bcab700420afc641401584c613fc22340018002005405580730d0a17d400b80e307dd005e55b802d05860dfc1118365004227dc0328a8d03c22eb200ac001156e00b40188a5b00420764519400180e600040128a5a80032adc01680ab00e6003c68682231a4233540008017002a095c3bc81e10f0e1dd43c4850b1a9e004c5de819718aa330c0b088c7004211fc0ae82451ab6012400d83ab156e37ac389802d001e343466a800b1bae135c409843d155e04ec01080450d0201a433a8e3d13be057c027871300d229cc3f58e65002202c45e3828f00e1013e06a80670fb621ac1cf82fd08e639141ed828f00ea2eec7328121150e013a00ac015012d0096012802c80eb01a4539807182d20512033c1c100e2137a024cab7125e1eb200ac01700e6005455b83f30fda184c2748069005a29cc4f182090e9e05c466b87a105d1005655b800101560fcc01680150e9e012412b8bbd00420b4402284e2809313fc1314017956e00b4111819b03c2005c0398273054e289400a4017898a13fc1314001956e01cc01682230002066c35486ad0d6207841898af905d2277c0244001956e01cc016800f044601d42458a4b002a283c00082ab032e01bc0f083130376277c174810f054e0dd457c828707460122000cab700ea01cc5258015141e00b40558393059604ac00d80170eca019c213800113ca0df41e7860b05e214b46bc4001956e01cc055802d07260b2c095801b1496005400b827f00420d140c783f312321d94523800100d229cc4ef822f011a1124060816f0eea213a03acab700e602ac0168393059604ac00d806914e60f240e180171306100c03a807307260b2c095806914e627941e7860b0226277c0b7817a80eb01d403f8073015600b41c982cb0256006c53980690792260c0e1801700ea1eac0448ab7005a0e4c165812b001e088c53982ab032e01bc4e581e10e3e277c0b584eb0761022613f80210d0a0d1203fc1470f5601fc55b8069005a0e4c165812b044629cc1558197139607844ef8afb02d60ba4275859480ff09fc01082a30b260d1203acab7005a01cc0558393059604ac00d8a7300d2070c00b82230c462bac26d84ed0176109c06d8067032e0784189807480cf09fc010808080372adc039802d00d2088c5398ac114961ee44f1829f15d6136c27684e90b9e02ec0598067183230cc21382dd000a289446282930262175c37981dd0ca5005e009801a802b2adc01680150336088c354879b0e26004c6a7807301560c4c0f086b10d5a02fc661812113be2be41748e6500920254753802d001e343466a800b1bae0e7418f8b350d4e202467d844b1bd6317c0a085231c4e208c0a18bc7002d01261c982cb025609ac14240179bae003c686867507322abc0588218802b00b403980ab017e005430a814f002e03142748e6514e6074c1d78cc313be1fb40248ab7005a277c53980690386088c7138631014e0044044807f02b101260248393059604ac06a816b079e05ba024cea70e2600b40078d0d19aa002c6eb839d063e2cd435388090172112c6f58c5f0282148c33a882302862f1c11c82eb0c1a0e640248d4e818b00b453980690386074c0628021167e0aac0ed40c5956e00b40a786811c7a399430a83af001e343466a800b1bae0e74661831f166a1a9c4048d2113863a9c0348a73068a203c4ef80c5156e277c034802d044629cc3f782d1118e2a340bf81e10a9e0ba457d844502d90316540836306ca011471380f905e6080c29180c5000203043bc87871a9e315467d81610c1a06ac1758bc70471031655b8615005a01a41118a73151a2cfc0f082ab00de2e3c261882e8183277c0348a7305d220bc06a8a150bde2d7c143883b0185005e0398121156d0056039801502422ada00acab700e600b40078d0d19aa002c6eb839d017e330c18f8b350d4e202469089c3158201447538e650182005400b801100420b444728e271c7a32541c78b29081a1a0440783970406322c2918d851046050c5e3823905d6183428681ae818301cc0558ab7005a012416c40bf958201cc055802d027e105c472804917d502e6016800f1a1a33541ce8675063e1ddc3538d211386143417c4067949601a403380e7046902ae55b802d02a20a7411184a7012d01d655b802d00e6277c034822314e62a745af89970526255400287b30256136c03a8290812f038c0558a4f0971023600085f507dd01ce55b8073084e2afc226802c80e7023403940818eca09fc164827c80e72adc0168abf00f62b0c0348a7306f601cc0cd8195032e066414a81c3118e2b04245822b05160cbc59085b9067a0d0404b802107f20f9c59f840d0102) (q (ReplayFast.packedGroup 6 0x4561894d157a0094560809301ce071201ecab700022b044b38a6f157a0794245809304be18443bf84c9034600cc2ce86ab1102043c3d881eb0c6d00be55b80011586253455e8025158229bc01e802f041100f61738ab6806b2adc0008ac3129a2af44a98024806729bc2a080830c962fa4268402b958600040158abf001204d2015cac3059610940098001156e011c21882cb026a0b34015800d10e629bc019803703c900ce55b803515820dec245805f07f209fc036832a8057004c55b8001008e04e421882cb006a2b0403d837b059a08c401581e70916292c5f9810302120fe41b6809117ea0cac0198ab700f60dec1188028806706f41488647006600f419f806d0c4e1cca015c03f00262adc02382cd006a2b040cd82cb06f6228401583f906c900fe000813509a21a94012403d956e03a40004033956e000455f807b06f601e409e863280631ad41c1402f8d661ad40e2402d80262b0c01683930596149a016cabf11122b0c012877f005a002400280d911da1644045402d8c222afc1348a89004a097c3bf8a6f111200b4012877f005e03dc002402f804a25dc55f8a6f111216ba016c1e51482001455380a30b2e139c216402580262b0c55c8025157e0e4c1658526804b22243e783bf0ef20092015c227156d008e585800080432adc0008abd031604b200fca6f0c221aec07d809a800b2adc000801300462af43548ac3004a2afc1bd802f005a0ebc4b3897512ee007c01080310eae2de455c8119000a000455e86a905a6231c3238339176d001600b851d000a2adc0008ab9072601442188053015e0b6c202802b03aa033c2068032800b18440ad803d000a026a00bcab70002008c55e8ac3004a2afc35480310eae00b44ba897716f22ae41bd801f023200bc010848700f629cc3e78017032602bc12c83bb053a013414384bf0a920bdc57d80a5065e00f200bcab70002008c55e8025157e1aa4018802d12ea25dc3e7837b003e01ec0178a7304c601f401f85f513ee056c2a48955108620cc37c804b002d00c655b8001004a00bc0118abf06f600b44ba801f0042121c4bb8abd15861aa4539804105a600c408c88c7015e053403e81f70bea152437c404180022adc0098025157e00b4017837b12ea00844bb8ac3024e003401f80af053a293c287403f805a25dc0118abd04c601f427f85490a1d008655b8021059d007e0098ac3003e01041658afc806b2adc01a8000805b004c0008ab700462af45618025157e29cc01681e5114a092c04f802f06f60b3c32388a31142251c4ed8ab70002121c1bd8ac3008a064c01f8ab9020a00c2022c7d10cfe02745c0402d956e00040118025005e122c55f837b157a1aa45398049000228440118abd151e2a24012802f157e2b0c539804515721f3c08c802d0bea18444fb8507105e07ec4dc404983ae015c3ab81fd0092001c2da404980f623343ac8509051608dc09980b70052042c02c402d802600043e7801114e6064c16d88c704ba0ffc26e86e90059011650880988087052c09782da80832af435481630ec62de42c2402f805e2b0201fcab7002600041bd837906c900c60aa8ab8805f27dc2fa896700462af45398a5d005e242a012c0250bea008c55e86a914e622244fb80ff115a00c40118abd004a17d407f87cf1112152406181ad1282073a018c34312c6035c4bb82ef06e229840ba81e50392265c1338941039d00964448a7b004900b64fc89ac804b008c55e80251a9a310c01683af0f9e06a2016cab7003200040238d0d18aa067418183c7087633ec2708ab915da37ac56186a914e605a456081931d4e24446eb871318be00b4463806f0232223c713835b1c7a355c340824d0c1a0b040208007010900b60008019156e004c0238d0d18aa067418183c7087633ec56089111bae317c456871315722bb456181931d4e240c20b82c1155e060c0cf852302ca1f3c5e3814501620edc540873103ea0a7461b8977050d00961348abc8047000455b818b14e62b0c00d80230c2a2d9448686a90e9a186c3a5861d0396009455b80010d52062c111800f14e62ccc0b481f91582151410a4025957e01ec18b80a08047000455b8ac3003625342df401b956e004c0008ab904761e4c0a8803f03022afa00cc0131cc9005655b80010316088c00780050f6a008c00c82908027000455b81d9157a088c0c58013026e094455c850113ee0054000801304a22ae4280869d030d005611f85c10c2a0b7a009cab700262afc00d818f14fe000455b81d90476252455c401380022adc00981d9003608ec5938ab88027000455b889b03b22af4111800f03162db403d801b002a0dec0098ab700020dec0ec8abd001e01ec0c58223090e033438f87f115861e6c5b281c702a21a6c1fc808080272b04561823b0f360b2c0db8b650026063c55c8241049e18540a88be514fe085c49485cf13c6335c1fc8933022e02a402a848b090a2b3c15a802516e216cc2d884b303d900960008ab71582278c0ec801b04762ae42b8889b042e2af40c582230f36095c46281cd073612cc11485b3034a328c2d14015956e000415d81d9157a0e1444d800f00f6006c0c58223158608ec5b28013031e005455c815117ca29fc214840f07f21ef402a83af0916077a00dcac300022adc0ec823b1572006c3fa87f7157a062c111879b04ae) (ReplayFast.packedGroup 5 0x13dc00680210072149c4aa800b000a2b0400a85cf06262ae400781ef012606cc019400f80022adc11185cf0072062c0028ac1024a2b34393848902ed002e0098ab700020b2c0088037189e0dec28e807b0446021c11980bd0201001e0008ab7000a2b040c58ac3000e08043fd400780322b0c002801b001e002466a83b3000e375c686867519860c7c3bb801d00162adc0008005158200241038d4f003d002e005839d0876202422586811c4e38f410181ab00ed007e11d8c5302c1007600289671581006e0098ab7059600145608011001a0804010400780022adc009800915862d4c1168955157222240028ac10316088c18989e3000e00141008ac0800f1e6c12b8967151605f4570400580022adc0048005157a088c0c583131586006c2df40058012001455f888914de1844012801d01ca1afa002cab7004a2b0c165837b000a0eac1828283054629bc03d8487006a0cec4448184800b2adc1bd802500121dfc3088a8b15860b2c0028889003e15bc2b58027088e03b435985e3000e049c5704007800e052200fc013156e00245618005005a222401d802506f618443bf80b5099208dc5788487004602dc087801f054223b406c85ab0b22034a013c0250ade15ac5bc8b33088e164445d8a6f03c9001601280090efe184456182cb005600dc00282ad00ba0ce4264856f097e29bc35f4005956e00040128ac3059600ac01b837b0c221dfc03d8487005e009c0128009023a00942b78a6f0efe2de425f80050f9a254c5364027899208dc38d802707f2069a01bc013156e28341848b3e805f00240128a6f0c2202b423b80370d7d00ae55b8001158600b4017837b0c2200943bf82cb00f6121c01f8ab70002121c03d8025005600f40208b790d56043c1504041956e00942b7856b088e121c03d80091586097c53786110efe0b2c01e8b79054217c4087802304461d5454480370af612f4333875d0b1a19cc26c8c0a807f02d401e803f00022adc05a82370d5600a402d80b7021e042c323820f01d60a8414e8127037d00fe264822303162adc55f848700f60dec3f8402b804a15bc2b5844700122b0c53786110efe0b2c056802b006e15042c3857b13621cfa01ecab7158629bc1bd80250efe0b2c45087cd000a2f94536402f804a2adc537828b06f601ec24385b9065e229406f402b956e2b0c1bd8611004a1dfc165869f00d602b423b8037024e2d8a004c001156e2b0c015894d157a002421882cb005d00d60308ab6805f00040098ab703262afc006804307fd00ae55b800115822b0c015894d157a0024016802501262afc1bd807b006a00bc5448b67006e278c01e8b79156e))) (q (q (ReplayFast.packedGroup 3 0x88c00387b9001e2afc0028ac10f72292c003800311da0074257400f8a5e06c2005cab70016001c111837b00f600a2005c001156e001c31e8abd0efe0014560800b157e0dec03d8611006200a411b87530d660712005c005157a08045604007800e002c55f80051582080455e400b80262adc0038abd15860dec1658c6d001600260028ac114de002413989f7137e04a2005c00512ce2b02003c0051582259c0098001156e001c5618abf0316088c165801106f613dc005852712aa0034010800515820c4c4f185cf15720054007874f0e5a12dc09285d10065003e0098ab70002001c5618abf0316088c165801106f6) (ReplayFast.packedGroup 2 0xc5604009800a2b040038201157d001e0098ab715860b2c5068001156e004c003863d0012002c56182cb001a0c140108b6703460dec03d8028801300040098ab715860b2c1bd8c6d001a001c31e800515820044010856f0ad62314004400b800a2b04005808f157d000e4f18ab7000a2b0455f8a4b05ce)) (q (ReplayFast.packedGroup 1 0x600080030dce150c00b4009800a000c3bc8a73002e17d40b38220800f000c002877913be005a002c001156e000c11d84188007002455e8007000a) (ReplayFast.packedGroup 0 0x38ab7000a2afc3548a7306f61f3c000800904b5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804800080a0000080a0001000000004000040084000000020000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804800080a0000080a0001000000004000040084000000020000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804800080a0000080a0001000000004000040084000000020000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 86, 91, 102, 122, 156, 173, 175, 183, 205, 207, 215, 231, 234, 243] 0x804800080a0000080a0001000000004000040084000000020000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
