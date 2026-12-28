import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c48851)) (.fork (leaf 0xee1d439853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722644b889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1722dc5a8b3)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x19623c45883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x15222414809)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11f88e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc33837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023f478881)) (.fork (leaf 0x1e62d459893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce38c63867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb5563234)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a22c448889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1da2b45588d) (leaf 0x141852))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xd4da2246)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e22c457891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0d416825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4748d1)) (.fork (leaf 0x1722c454889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcd593242)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x20220430841) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6a054)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a473869)) (.fork (leaf 0x16629c51883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11d80a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2c45788f) (leaf 0x143856))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xdbdb035e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c4578ad) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8c5)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15a2744688b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1541a815)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x120890)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c69897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744c821) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb956b236)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a625c49883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd85a9248)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1d42a835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16e2d4598a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2844e81d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb155b2b4)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224447889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d454839) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a859)) (.fork (leaf 0x15224444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722dc53897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a472869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11e88c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da394568a5)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144858))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xdedb624c)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b22644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x109145) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc758730c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x102a03) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023e460881)) (.fork (leaf 0x1762dc59833) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11b806)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23746a89d)) (.fork (leaf 0x16625449883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2c45688d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd65a5348)) (leaf 0x1de33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d439835) (leaf 0x129822))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1622b454831) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a26c4681d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1d239c728e3)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f636c6589b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1f63d479873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xcf597242)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2944a835) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc05792f0)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023846f8a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b897)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xdcdb2362)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 8 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822c4578a9) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1a233c668cb)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19a2744888d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1d22a453889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xcb58f240)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3785f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x4f01e)) (.fork (leaf 0x1722d459895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844e821) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbc5712e0)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2644a893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12581a)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762d459893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239c53867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb355f2bc)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16224446889) (leaf 0x107607262))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762bc5582b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xd2d9e33a)) (leaf 0x1de344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1922a444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x14620c11803)) (.fork (leaf 0x16e2cc53837) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc3d802fe)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce39471863)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2fc5788f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xdfdb836e)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc31853) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422644a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc5a8b3)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235464859)) (.fork (leaf 0x19626c45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x102145) (leaf 0xba1340e80d)) (.fork (leaf 0x16e29c4b837) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc6d8623e)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43b839) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e478881)) (.fork (leaf 0x1762dc59893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb6565234)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12e25449883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xba15426845)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b45288d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xd5da4246)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c4568a9) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2844e89b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee3cc6b8d3)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f636c6985b)) (.fork (leaf 0x15e2444788b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d22e454889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xce595242)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x14622c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7506a)) (.fork (leaf 0x17a2d452895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c62cc51883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbf57723a)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x134838))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xdc5b1360)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635469893)) (.fork (leaf 0x1e61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1de39c678c7)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19a2b44688b) (leaf 0x130830))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de39c678af)) (.fork (leaf 0x1622a453889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xca58d240)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844e891) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xba56d236)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a626c49883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc4d83b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235462855)) (.fork (leaf 0xf21dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2f44e895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb255d2b8)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x720dc1a833)) (.fork (leaf 0x1722d44c839) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c336)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c23646b899)) (.fork (leaf 0x15226444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x11620c05803)) (.fork (leaf 0x17e2dc59837) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a472869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc357f23c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2dc578a7)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xdf5b736c)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xee1cc31853) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba354668c5)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0d40e815)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc8589310)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021f43a86d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc59893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb8569236)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13625c49883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x124898)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ea1d439835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1e22c456891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c71867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e2b45588b) (leaf 0x140850))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x122894)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc59897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc157b2f4)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2744a815) (leaf 0x110619430))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f636c5d89b)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x146685286))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xdd5b3364)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc54831) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1762744d81b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1b235c6a8d3)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x104147) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722a452889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x121812)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2022043f861) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5d03a)) (.fork (leaf 0x17a2d459835) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239c72869)) (.fork (leaf 0x16629451883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbd5732e4)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622bc5388f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdb5af24a)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc70881)) (.fork (leaf 0x1762d459833) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x139842))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb4561234)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16228448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2ec5983b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e638c59873)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x123896)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646b899)) (.fork (leaf 0x13623445883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12222408809)) (.fork (leaf 0x17e2dc53897) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc4d82302)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2ec568ab)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x10416f) (leaf 0xe05b9370)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c234466891)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12781e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23646a899)) (.fork (leaf 0x15626c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x19222424809)) (.fork (leaf 0x17e2dc4b837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc658523e)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43b859) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023f470881)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce38c53867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xb5d64234)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x340580a012223846010) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x20230440841)) (.fork (leaf 0x17e2ec5989b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd55a3246)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc48831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1422744d895) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1be36c6b8d3)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44680d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212422809) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b899) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22c454889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcdd94242)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x12622c41803) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x72064)) (.fork (leaf 0x1ea2d459835) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1662ac51883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11d88a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2fc588af) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xdc5b124a)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 12 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61cc31853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1622bc56891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1762744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1be35c678c7)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2744688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15229c52889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc9d8c240)) (leaf 0x1da3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x85)) (.fork (leaf 0x1e62ec59893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844e891) (leaf 0x125643484))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb9d6c236)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16626c49883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c440871)) (.fork (leaf 0x1762cc5583b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd8daa248)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21dc39867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16e2d459893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2544681d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb1d5c2b6)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45a899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1762b45588b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xd1d9c244)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19224444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc2d7e23c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3945a8a5)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xdf5b724c)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722844c889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc5d8b3)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x13a2444688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10c145) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc7d8830e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x104a07) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c470881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb7d68236)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23746689d)) (.fork (leaf 0x1a625449883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2b44682d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124818)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc2a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822c456891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c718c7)) (.fork (leaf 0x17a2744d81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc728e3)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x131832))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc4c839) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x122814)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18624c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x610a212422843084)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239c54869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc0d7a2f2)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x110619268))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17a2ec4e89b)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xdd5b324a)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 4 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1be36c678cb)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x101147) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722dc5a899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1622a452889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcbd9031e)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5b036)) (.fork (leaf 0x1722d459835) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844e821) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbcd722e2)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a2644a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12589a)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1dc39837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c71867)) (.fork (leaf 0x1ba2744681d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11a804)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224446889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2b4558a5) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x123816)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c64859)) (.fork (leaf 0x11e23445883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x18620c21803)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc4581300)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e6394718c3)) (.fork (leaf 0x110197) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1622bc568ab)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe05b924c)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da394718c5)) (.fork (leaf 0x1722644a889) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec5b8b3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646a899)) (.fork (leaf 0x1962ac45883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x103145) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc758723e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e470881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb6d66234)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13625449883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec5983b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xd5da4346)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 6 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d439835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x110a1f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63cc6d8d3)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc54839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3d479873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xced96242)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18622c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x79072)) (.fork (leaf 0x17a2d44a835) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23a473869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbfd782ee)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xdcdb224a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 12 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc56831) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1762744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63746d85b)) (.fork (leaf 0x15a2744888d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722a453889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xcad8e240)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x87)) (.fork (leaf 0x10f1b3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227448821) (leaf 0x126645274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbbd702de)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd9dac248)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762d4598a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3a473867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb2d5e2ba)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14224446889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63cc69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xd259d338)) (leaf 0x1be344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23646b859)) (.fork (leaf 0x19226444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12620c09803)) (.fork (leaf 0x16e2cc53897) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc357f2fc)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de39c578a7)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xdfdb824c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 9 6 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc39863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc568a9) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da394668c5)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2444688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13a2540e815)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x120810)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f43683d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x20238460881)) (.fork (leaf 0x1e62dc59833) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e899) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb8d6a236)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x16625c49883) (leaf 0x133836))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xde1ac33863)) (.fork (leaf 0x1762cc5589b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142854))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd7da8248)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea35469895)) (.fork (leaf 0xf21d42a835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb0d5a2b2)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x105603262))) (.fork (.fork (leaf 0xda14426845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45a899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2b45582b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xd0d9a244)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b235c6a899)) (.fork (leaf 0x13224444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2e45b897) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11e80c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x202384688a1)) (.fork (leaf 0x16e2644b893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2d4568a5)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x146685508))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12681c)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 9 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822c457891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ba36c6a8d3)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744680d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc5a839) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768e9)) (.fork (leaf 0x1d22a452889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x121892)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x20220438861) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x6604c)) (.fork (leaf 0x16a2cc52835) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c629451883) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbdd742e6)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1da3345688d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdbdb024a)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023fc60881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee39c71867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1398c2))) (.fork (.fork (leaf 0x104159) (leaf 0xb4d62234)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1722d41c835)) (.fork (leaf 0x1f62f45d89b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e634c59873)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xd45a1246)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b859)) (.fork (leaf 0x19623445883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1322240c809)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11f80e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e639471863)) (.fork (leaf 0x1422644b889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17e2ec578ab)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xe0dba24c)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 10 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf0e187831104b10efe1bc8843075f21bc13243ad94b610f41d2c08103c50e7e3058af70c090e461d28a6313da0e421cec0df01c209821c9cabf0cd50e463a4895912410e3e404880d04bd0e3652d81ed154e07a21c0c38710d621921bcca61107e085c42142e785ce0bb413043779dae3b9a183c3071a910dd61838d4686e70c1c6a24371860e350a14fc29f18c10d9614f8c5e86c70a7c62e4361853e316a1adc29f18b10a961528c52868f0a946284343854a313a19fc2a518990cf61528c4a85530aa461a433b855230ca19cc2a918610cde1548c2e866b0aa4616433380163092198c2dd17a90cbe16e8bd2865b0b745e8432b85ba2f3a194c2ab17650b1e1638ba2864f0b1c5d042d385a62e52170c2d317250a9e5c282e1054e2dda192c2e116e50c8e52b84f88533295414c429794aa0a5a140ca51050109fe528827e821b294408643218e9e298a18fc9df09d619aa18ec9ff0ec6251a18dc60b15c2182218cc5850c110c5e30785730ba90c56531874712b2248a186c74712b21df2185c26b09c6205426b430981ae2962183cd3d000234fa182c803100a29ca16bc5d515b6174a160cbab175a0ad62768a60855330a41368c2a854b311c2c88c48854730dc5518c388543318c2d78c64853f31541388c5681fb147452e40cb982e305454f8bee8017002c6028c1280170c1406582dd17ae0b6c5e482d717720b1c5d480fd05420a8c15282a9053e002c7728ee31671002e0058b46853f0a7c5aa42a9856a2d7a152c2a916d90a8e1528b7c85430a845c640fd85822e6a065c2dd05b60aac16382d317d62fb45ec8bdb17aa2f145e38bbb176a2e8c5ca80cb054e0a8c5ba8b7716e22d9407e8b6281972e145bf80cb14b10c1616e82db05562ffc6008bef06062f9c5ea8bc717662eac5478bac86072fbc5ec8a9917b50b861708b6104ce2d8a170c2a316c90b765e5826f17990b6e15582d7176d0aae16d82dd05560a9c1518b8717122e045ba8b7716e22d9407d8b6285bb0b4c5cb42db858e2e9216bc2d705a60b045cc42d7858e2e9a169cb8f00062e42163cb9d04d62e7a160c2a105562e2a150c2a505422dea152c2a9054a2daa154c2b505522d7215ac2b505823b8c7708b368583002c5a242b5853e2d4a155c2a1054e2de2150c2a505422da2152c2a9054a2d6a154c2a905563b8476f8b348557002c5a142a9853e2d42153c2a105462d9a150c2a505422d62152c2a5054e3b7c76e8b32854f002c5a042a5853e2d3a151c2a116ae0a8c1528edb1db22cba152c00b16790a8e14f8b4a85430a841518edd1db62cc2151c00b167d0a865a6829f94aa2d22005ca51167500260048ad9001509f60048ad7001509ee0048ad5001509e60048ad3001509de0048acd0015001e0048ac3001500160028a83000d09c60028a81000d09be0028a7f000d000e0028a7d000d00060008a7b000509b60008a79000509ae0008a770005099e0008a750005099652b8a5314dd098652a8a5114d9097e5298a5714d509665288a5514d1095e0058a4f001109560058a4d0011094e0058a49001109460058a450011093e0058a41001109360058a3f001109160058a3d0011090e0058a3b001109060058a39001108ce51a800a846328ac005422f9452002a116ca11001508ae4d1800a8453267c0054227933a002a112c8ed0015088e475800a844323a4005421f8ef6001a10ec779000d086e3bb800684331dd400342178ee6001a10ac771000d084e3b7800684231db400341ff8ed6001a0fcc7330005076e398800283a71cbc00141cf8e5a000a0e0c729000506f62d280068377168c00341b98b42001a0d7c59f000d06ae2cd8006834f166400341a58b2e001a0cfc595000d06762c980068337159400141958ac2000a0c9c55d000506462878006831f143400341858a16001a0b8c509000d0586283800682bf1414003415d8a06001a0acc501000d053e27f8006829b13f4003414b89a2000a0a2c4cf0005050e2668002827f132c001413b8992000a09cc4c7000504c62628002825b1304003412b897e001a094c4bd000d049e25d8006824b12e40034123896e001a090c4b5000d046e2598006822b12c40034113895e001a080c487000503fe240800281fb11f400140fb88f6000a07ac00708f20012079c00708ee0012077c00708ea001206ac00708e60012067c00708e20012066c00708de0012064c00308da0002062c00308d6000205fc00308d2000205cc00308ce000205bc00308ca000205ac00308c60002059c00908c2002a058c00908be002a057c00908ba002a055c4590011029e22b8008814b113c00440a1889a002204ec445001102661ff800881230aac002408f85520012046c2a30009022e14f8004811309bc000408784da0002042c26b000101ee133800880f304a40024075824e0012039c125000901c6091800480db0484002406b81fe0002033c0fd0001017e07d800080bb0244002405b811e001202cc08d0009010e0458004807f0224002402d810a0012015c05b000900a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x296412d805101a5185e64a8617192d11862308a6281b3036452c448984ce1e0c25584888633183c18c46b39106221c539464f8c9e2e0a196c32d181918ce3198eac8d5318cc75542c185822eba301c603177d1a96530874b11a220fa351c7ad14bd1a7e530836906de297c34bc74b108d1a4e6d682ef1b5d1a26672869f19cd1a0e6f888711be51a0652f82c9011a0b2a339c6230306099400282608cdb348c16e8d208cd333cc67a8ce519ce33645608cd08cc736b43f88dae8cbf1a2452d465d869a2a5c1ab42cd859a297a32dc6f30dc1196652f82d1150a0b322f0c3ef0791148e21885e104c91316436886914e51096405880f06671094533432f94b607bc0f5432987ea04d41ea4303892a1eaa16ec71714b90b6e2628a668557163c30042a988ae1492152ca5f024604ac3d442a384ce122214fc8151022097a005c2a30cb20a7c15282c7188a0aa4197832900160aac16d82dd184a309c181833317b6305c2918bac86672ecc5e3833317b230545dd80c314b10cce5ea8bc317a62fa45fd8c05181d0ca61948be30666032c5fb432f8666032c1978bfb1822002c6134659854231ba151cc8118fe19641518c708cb30b1c620834706ca0cee1508c6c858f0cec32c832d18220b1c1978bfc8cb3308c1968c0518190cb61638bf917ee0c0c169c2a717bd0b1e153832917c90a9e19686590cb60b1c169864f054d196e1608bb08cb3180c5e0464f96fe12b45c0464d9a5e001c698464b9ad200146b5463d94b2387c1c38e208c6b298c73e89871cfd18ce5318ea9085a3a9a316cec704fa3b22198cecf00123b42197c32917d20cc430182db17890ca6197862d05820ca2316c603178518ae6ad87651ab918360f18a5a8c072eec0418bbc8bff305460b85570aa209922fccda71b7236ec6d68daf1b422b1c6cc45ef892215022f6c26504de09822f4c749108d179624b85d68bc7161430345e18e8a1eca2efc5a3134e10822eec7f30bb904fe1b5813f0a8917763fc82648b8f1644041868503c50bfe17f87f114bd067e302819f025a09922e0ca6312462c4449245bf907a29820cfc601033e18122ddc30105ee09820f6c1ed14b5169653283ed07a5168e2168a62883b1074533442d93ba10b453345a1830e062412c459f93b223cc4e5459d87ae0f6c538459b94e209240f781e88b331d8c432459794ca0f7c09b83ca8b2b07c408581cc80830e7413080410181164e08e81e28aff0624031457b813629622b2c3a3074209622b1ca6110862c444224561907e29822afc91f14c5157643284ed10b501ce0f181e900e614f60f982608a77265430045398aa61554539453592b6255c4aa895904ca15342a78a728a63398c4ae8e648a5f221444482648a57298413284dd075e2112292c1c7151a072a28eca5b082e10440f1420399ca080c67345158ab2156c53944d989c21502234c62d0c5629ca22cc82b08b1085e322864300631e1412f402b8df21b82012c9ff02ba2192011c02b0046009410b8031006504fe2738a6081b7326c658403799ca07dc67340358262097a019c0db14b100c60198035006200dc0018267027d117e52e85ab0dd104fe52f847508d213642378a5d0a2a04fc098845f14c514562a0851308be298a288ca65072e0fb427f450f908e2982286c763132a1192285ca65072e14261f784fe8a0f219457488628a0b252c58a894e8a0716c4280c56f0acd13fe1e48a6489fb3a4413c8e9289f3288451b44f78ade097a276c15d08cd12d63b189ff0969037652c825b01b9137e06e8a5889b31be452e447184ca1d1442340d794b22a4c06b4463938a2c2c4e54217806a297c2318025006e00d410b8a5f08e2121c530874b14c5020e0418a5889ab372c6ee44d39c5609dc71644cb9d66132a268c74b14c5133e3498a5a839f1d7c0e7894c899b2074413834c890b121475e44cb890a3aea264c95712aa29ca263c9f913de29ca262c42115721062260c74b14c112fe2e881ab0b9d12f64a48b2d129912ee2c0825e895f27fc257447f88fe296a25cc57504c912d623b885a842f00cc01a80370006099c52c8083096a297c2348a5d027f297c23a86f90b5611bc2e881ab11ce121c10b813f08be298a09fc4d9027e09943ab8862896f18dc2b344b5806e00d40188a5f006611a423a826714ba1be42a0846f0a26117c531447d941211f210bc171042d12ce308861514e512c63f28ae10fc512be3b1885a890f297c3d58b190f51121675b827b1d71120e2c789468903194c328825e88ff280423ec58f0d1111de412847688f71b8c58586e888f3162412f44779046097a23ac98314c511ce3f587ed14e50a5e3b3829688e32364460835088df173c57d85cc88db27c44fd8a7288d71d743ed4469919e298210bc21704c9119e10f826483fb33940fe8ce688cb1f7458c87da88c7260c53144618e96276448f43bf877e298222fca5f0ade097c3bf873f0f5511762df85c706351166414825e88af15ec5314083810613dc52d445584ca10c43ab87e288a709b431f856d0acd113e3b0885a889b218c58b8860888f27fc405885a888b1f7c58a87e28887299c4e48b27138910de480890304bd10c63f787e904c910be52f849b0fde1eba215c397084b10f420c43ff91b6238453943f9887e283452d43af90d60eba1fbc8b9116629ca1e8c369069e) (ReplayFast.packedGroup 6 0x4bc38c482594c2138c4f687988feb16c4280479994c21d2c3cc47f384ca10c43ac87e484331bb410c855e8faf23d447b825e8fab1cfc39545238a46297a3e9c6f30b5e116a3d9c8f50f65168612c85a102051f3e4ac895b04c900ae2d7802a8f93028c3d547b38e8217923d8c3cb155e1c023d7c039014604cc38741758346068412c417382e605d413047ad91e6298a3d5c03b028e1c3a3d4c8d114c11e9e47d88fd04bd1e9647d879b8eba1caa0fcc8bd14c1074e0e981f9128d1e6653088b70ac11e5e52e85ab0de61b5a39aca5d0b6e14841e047059c8e395a1b8ce3b1c2e0dc2339cdf51c09196e6e98de28c9b36c46e2464b9b12367219fcd891b450c9e193833e8c6b33ac680463399d6341a19ec33d19a918b665f8cd48bdb32fc66d42a1854232322cdcc751919140e1508c8689f731d4643433d867a1934660433d867a192c659435b957210a452d84270b350cf619a835b19390cd6150833d19110a8619a82a118ed12de52e81490cb500be1338053005d0c0618087f710020bdc2f6444b8c3a05f433944498b6a23dc136858b0ae212da1c5c26d11fa1944281427d8e0a09f4466898913d628ba131ca2709f5043e131810e85130e2c14443fd88960ff214ec44b05390a162248284854f0a9c39a42e1854e3024170863518390cd615383350c5a302a27ec4fd0c6518f631e86328d5313f435447958c7a1aa23c9ce611ce11e3e72f8e708f1b3984737477d9cbe39ba3bdce411ca51de67208e508eef383c1ba47759bde37fa3b9cded1bfd1dc66e58dde8edf37346ee476d9b5236f23b5cdab1b791da66d58dbe8ecf0d8c6ca43079a1a0c1a3aacd0f060d1d466718cf68e9f338467b474d99c633e23a3ccb91995002e0058ca88e6f002c653473598120cd2153c735054e2f8239acbdd17e90cc6760833086cb3afc19843479d823b1219dcebf1d890b1e1638c90864b0b1c647400b858e002c64942d3864a31e2163c73506760d941a382d3058e310a39ac32518f91cce1928c7a86633b0c19844859d6a1212319cea50c651aa675186328cdb3a84354464f9d3e1aa227ece7b09f918f673c84fc8c5739dc31546039cea180a1bace1d06e90dce70d837289a73864269863d1c49134e2698e3086c735641b143619aae0d821a1cd5506850cfe6a8833e860f347c18343379a3a0cda195cd1b06550c9e68b83268c9b32bc325cc9906b7321419ec2a118e50cd660d82e0854318d4150835b067a30ec60c833485430a846334635980e18b65ee8bf085832dc4160437796de0b02198c377066218b4766433186623b521bbc3770c6a18b4765463586623b4a27ec4fd1d1e18d474244fd89fa3a62315c62b1d1a18d4741462b89fa3a5a301c6031d1618d4740460389fa3a521bac3750c7a38a21bac4d31c690dce1b9863d1c4d0dce2698e3286e30dc431e8e2286e3134c717436386c60dc43158d6686e3192c6ba43639aee36021b0c36106c618ac6b243638c9635ca1b0cd771afd0d0e1a183610c56358a1b0c64b1ae10d0e6bb8d7c867f0cfc1a1862b1ac10d0e3258d6e867f35dc6bd4307860e0cfc3368d2c867f193469d433786ea0cdc3368d2a866f193469c432b86e60cac3368d288657193469b432786e20c9c3368d26864f193469a4325864a0d8c1698c3f06850c961508c6a85c30b841b0833f066e30f2170c2a118d10b06195860305820c9c17083250c9d1cc647c8a628e5f3a1c4cb8e88887f10fc2cc407380e6296a2bfc26b010215fa081c26d0282046408145e580021e243af87348bc729844ec869e89af09ac26e84d68b3f183c2f1406384d601a403143878b3e0e1c52c459f911a0d4a09fc369027d14ee30985e4812b09ac04a808100c514e602884ad0a75140613685008a6b167c53344f992aa255c29c853486ab237c473857b06a9002600484f889b3144c26c41e394b60ec41da81e2861b0014186442b8856299a1e4c3c914c90c2e28f863906151cb62a18ae50a91107e20f8a6681af035c019447b88f62972049c26f01251c9620f8a668833106453344218842299a348c69114b51a363468a5a8d1f1a3c52d468b8d16296a003c0070e491cae000873484f309e44d247299242298a13dc27b142d1c9e002877c88a309f422846e58dca2972370c6e114b91c8e4228a608e432104530432381060c8a139c00104e51c7e4218a608987000c261427784ee23c238ec7b314bd1c6e3d88a5e8e3309b4081439584ee0e522d3c2710b4d1c5e135806285930b2452f470f84ce00ba030c00300c10f2e1e58a64879f0f3c53243cd879a29922b3c26d0acd079e0f38a5a83d307a452d41e583ca296a134c00704d107ae0f58a5a85a30b4452f42cf859e297a165c2cb14bd1c061e98a648dff248c53146ed924a298a374c7a914bd1b9e4938a628dc71eac52f46df84fa28ba36ec9c514cd1b6e0048a368db3270453346d78dce297236ac91d14c51b4e4e58a668d9b271c53346cb9386299a069c0d314b1106e20d8a66894709ac26b445b8dd22972216c6e314b90f0636f8a5c877b002422d4339877a0f04538432d94c6260c216855e808f011c2518a5e85a70ce41968c1f019630846028c0917e60b4c5ec80fd17b50cb6602832c8d8f29743708aff0dc91b0e05680a904b11b0637a84eb0a890dbe1b788b706a11afe3b184468d7b))) (q (ReplayFast.packedGroup 6 0x7f4538453d83e214f2521ca630aea157a520ca67087a062c20f447d88fa296a51fc81b103e097a334ccf50cd2333c66c460b8c16099229ac9ff0a6928f625585ad1477124415142a7854e1aac13244898b5a1222358c8c1093a150a0c0cce50d62339a0bfc17f030229c251ccdfb1cd6382c72d8373146f271472646f78dee25fc36f487390e61c6251ac4e704c928ce290851f04bd28c6041885a943329742908a18945f237c42d4a2d94062732515c4e10e82097a50cc0b9016a286452e4a17942e298a514c95115ee252a027c04f01ad289e53189d911e6285a50fc6f509d6150239ac73514b9286637985c90dc1285e3948af10dcd28563238a011399284e08381f10a4928460278032941f1d843954a0d93b627324fec8df0a19079e52d81eb1526079a4fdc7850fa927ce52e863b0de61b1a11fc23f038927c64ca831c8b33237c2cc49d193a229724f7c4f50b6927763ad885e93af16ac2ea47358e221cd24e9c8f313fe27324e8c7110f2d273e6cc8db51b6e198c6c2864a83071c7443f821b04c905f664a8c9702fa060c1304079838a01e40e449cb81c6039453849c994c615e44c385ce927b261c1e649338f02297a48fc2dd0e2207aa448c27104c91dde530891f0e411d9e52e851b144a1b1a397c72f112118f6397863c8e6724cc3bb4371927a24cc1b846038e5e180a269c93309a50dde1bb8732864f236c193434391b60d0a1b0c8db06c10c9646d876685a70ddc19242c186ee0b4a150c2c106ee0a82163c377058d0cf61bb82c10679140e16083770a050cd61bb82c10669032e1bb82c101951d1e00587468f2b1cbc3ca44fd8e5e13f2354c72f0d5118ae397862a8ef724f43bd4779927a1de21b9c93306e50dd64998e1106e9271e49e8e3c938b24f471f49c38a26145c12f444188820fac1c2825d0779268608e87188d6b00dc679453b8a76125c30989a08d631ad43588264938309943e78759129903fe32186450e22163c0e9825f0b6a03fc15549bb932e13fa4d7c75f0e79269e3908b0d0e3d24564ec8914934b296404d80d89347175c4d0caf10ba10c066d683011b5d267e53283f5028e13fa490c8bb12410e3616e871114b6062c1c6499d99ca083c673499b94ce191c50186d8933313cc42f499194b628042c78690930b1f3c479850492fb115c2bc81cc92ef23cc3e786ec92eb1e9c12f8741125125c6437814f10c125b63a4826492d7124438185ce92d30b041bb83350c2e036a175c3cb159e0f32174c2e905d629c24b2c78b12c7237c458432186420ad42b0407780ee15824afc06f03e60732349c6931b42360c6c649458a0a1d8c2648991128d24c63bf878304bd1cde3a0855e80170ddc39b8945190605dc498800a928b0c94005417782ee31c249ece370e6238e21bbcc3708ae30e2160c2c1093e0dda499ce1511aa384a498c2d3058d21f643e8a60925f26ec4d78946925b07fc10d8862809b0134011870e8427084c4a74885910a296a495c0531249249e10d81ff10c9249601c870e92472984190892189d6158248fcae50a1d24763b189528d472614531446f930615e423742158d4608543714293852609ca46ac8d514c1246e01e870e923304ac093853e8427084c4a349178c1e160c18d491591e61b72489c591063523ae475871c80fb183c2b9831715be175a032c07d00c92446307826485c3216c461886502ba0992153cce50d4e339a065c2a701960b82487cd8d1b4118a664a8629192d243673189771cc905de64a8177192d242e2c2894f0376182247fce491cb10a0e530832114a20a0a476c2ab0b1e23b247dccbb198523e652d85830c1206e426748f194b6160c34881b90c111aae67286ab19cd14be6f8852f1be51a3e0c881610e3d069634781a50cbd1f8628781710ac11cf639e872a8fbf1f7c58987e091df21940ae885a8ad315a42b348ed82361822475cadf0e35210652d8699108123a62b3825e91c737a46fd460b825a0484305406580ca1c5a46dcd4b109a353246cc26b04b1235e1f68700919701543d74295852a09ca461c75710ca086c3f248bd916622e61d78860916b10c413287570fc922ce57484f3110522b62e781250ba910be4c1842e91532bbc2e848a79c9a227672d8e6a91270e0c32e48918f2a18ac242864f0676132c1b2488f808e121a34dc69b04c916a62d485ad04bd22366618cd88f631ec4532488b89c6128a444c15d09e610fc52d488789d22122442c69b09e61a3a441c3af04ca1d5c43241af8abe06bc373448f891e0a8a0deca5b0b061a6434841a7837a069c34848818e9621fe37181270e3911c653083bf075e13a4238487d875e09943a2872290f729843a589ed0ac121e652f849d13061b8a43bc4eb0e06150243aca6104ca0ebc274872290e716444a347ff8256049c2a147fb8ffe1fec539485994c615e44c386ec90a71bcc22f4851813e028c12c484f932e0f32426c32114c1212e45a88c509911d0e4cb83f50fb517963a185e4908f297c1ef8045059121160f38aa503d1210e12f85b5054521062c386908a1304d4284483f93b2299c2d1818b08391b961e08afd0dc920f64ca82aa8927124c15145b58b6e16d412f483b8b720f2a41cc13704b120d627c87cf092e1cb2415c7db0fbe07fc0cf45c98b6616c412f45c58b8a17242af4829831e0644003412f8212) (q (ReplayFast.packedGroup 6 0x2d8c2654b818cd2371a5bfcb45196d2df65a28cb4894319a46e440498942297c02482d08943233c250854096f7233c43d491992321f7255ec76312a1012e025870e8843299c2108abd08352de6505804296ef29641c1834c96eb0d3c54eca9d06ad012646a804896e716144ad8b1696e300f41e1469b8d321a6a01ec03d015a00ba54ac03d0f0d03a612480e915292dbe088871896db1b0c1a6419b94be0da4423419394c2298c3a5819304be0a7c09d87988327064c0cd855e96d72cfc54b4b6993b22982319c63306552d9e3a58b38820b041438c4b658ce636625b1ceaf14163ac2334ca611b82203c6e1420f99be19a2105c20f041609825a3ca61100e22ec38f4b459956063465646b594ca0f7c3d8464994b6334466e86b4831b2974324818d14b50dae1b58b4714bd0dae530835706d62d125b0c0f301aa1d6c51487cf14c528b672c8df714592d7e51b8e5a96bb1e243c5825e87ef0fdc2874b5b94c625643734839827a20e25acc635064d01260248540947b14643c58a3c843b298c4ac8a1683ff07fc10e8a28840333941008ce696af32ec01b8cc31489087e108821f14512d561c1809b06a12d4e1f083cc96a3097c51f872a86470c8c42f4b4f86260d3259dcb3b169b2f645ed80fc9607331466c8b029697271c6d24b4994c2233c5a24b4794c20d5c4688b4589d616fa5a1c71514e52d064e580d6967f18dc31c825e967b29842df8b1f0e412cee60280ca9673298445b850e966f0f7c1e64a2b94c21ddc5158562962f253458b894e966b115c2af4b338282051c1e14b3186fa0d7c1a84b2f827a04dc1e14b2794ce0e5c520496d86ba25b2592ca5d0dea1b1a591ca5d0c761b1a590cdad0b7636ba58dc32b19de341258ccdad112236ba350c6a10b4d28b64228e4891b729842758a2c8657236c195432791b60c9a19bc8db066d1d5646d8754860f236c1834a2d94c2277c2b0446988d217323c3c0ad00a21c3a10bc787042d23ee40e8a2c914f233c24e85408edf299c4ef880b0db917e66c68da70bf21da46e4876f1bb21dcc6f487331bf61df454388a70e5d1b665338a25103a1b62344ccf30cd21a2447d4a7b895229ea58ac3f9087a2522588ca0909ea010a587c5850c321822586c3e10b8123e652d88f915d223c2415c78b10552c263ab886b0a0d2c166d688011b5d2c0e01b8cee96030f8436a4a51915a29442ea486390de0534431445188521142351c78b09561f6a1f0c3e10d46297a57dc94716522522429c62f14ba1c444e88aed10a52be625488010fb92bde00b801107852bc6437814d10c12bbe4ec89d295d7299446b8aab0a212b9637786fb14e52b8e25486130c092b863dd819e95bf2b3c1544a35946a298256ec06f01812b6e1f683ba95b30ebc55184f308992b5e275853e95ab289424089d2946b28d41df4aa594c221ac5524ad3944a2852567c1f503de29c2566c59103d52b2e27884d69593296c0f8811703cd2b1e31f864104bd236e68987091a210b1e46d82c71566322a163c2c719452ace64a8c971566320a249c51709252b1653185790e962b0e36a8ac19652157a55fc95b14c21f3c27383be934304a4132439b830e0e6c4d04abb86b20db41af8a70956f297438885b907810a3e1478272955f1e1c24748d7872e235a495c13d1255024e5318729161e1bb202cc4e10945010e42d8b1d10b900b60218059005a024a556c71f134e2aa61b58a5e889f208c2274a9f892e2a7a553c60f0aea1752552c7490eed2a8e1d782650eb6219254fc11b134525de2c3894a92db0d9c538475194c627643e78977144e15d44b6474d8ea21d346728ce719ba33445608cce938b298c4ed855e8ef722dc40988b08a87150c0af8540845b157c11686fe8ef3168c4ec8a4086eb0dd43bd434386ea1de2195c32b06850b4e1698ca291b70b1c652477b938a1dea269c9c51c9d0d8e2698df51c110d861b088db06c6365a54dc3611b25271e1b08d9089a7134c4e343739c1a0dca4bac9d912e92a060678a80911702fc445497792ee298a54cc74114c527261ef89c89257025c49549af8efe26ba2f2c8f50bc914262848a64952f214c52e47a590461e921e9c99707a529b60288a6c91231fdc2dd88011121122624a8488934f269c53046e58dca29723d9c8110f6509fe426827e8b370ddc2cd4a9594b201fc06c46d393fe1b4a549c9df0d992a4650186cc951f09cc12c4a8d94ce159420d4a8b8aca09ca544c74b14bd2456533880b13fe2452221c9ff08852a1e705837295032a04531482b895620aa542c80b14062182541c49d093e0b22540c7cf0aee1ca253fc5710acd29f6109826494f7184c3034a7987060d6253bc74b10f129d652c80d9151200ca399c7330ef129be6c28d8c94db025c099892494d70bec17f8a70807f1a0c530402d805a00fc0e44a698f121e2c5294281909a0a0252bcdf7108b271c70384d280bb1be4526405b908a296a02cc05900ba0722021c04300b6072252ac54515b6151a488c6131221294e322864304bd29460dd826481d7305c60a80eb14b1293e4f386de949b10b458386e085ff36b417f8dae85f736bc6d682fb1497198c52f46739b5a2b1c6d743718ce60dc2018c7870061292645d88b0948f29741e08aeb0dad222e1c7888a948b336467749218c56229e4e288a68407248453041fd8406) (ReplayFast.packedGroup 6 0xcc61a3833096272184589885e837b296c388862f03791f7e5d983d08e371fbc3ef81130e35124e2558492985320e41e54c278fc2060c28744dd90de13744d3452b8fd214aa1b9cdf706e530964bc89550dcd308e04d8a78984316141d74c1f91ce1dea60eca9b1b492ba60c583a30aca0f0c5f241a3839a05541344095834602520deca5b0b061a640de488790de221a45ac431116a12a43ef48e98b6a23a2382c4290e09133e57484ce93f71f5c4fd825e98371b0c53c4ad393b22b4a424c4e710de21221cdc1370735304e2da8c1304bd306625488010fbd304e2558c118e220aaa607c741141d3036317869b0cd52af62d189d908350d964ff8abc86770cec1b24c0b8b1e2fca604ca5d0c761bd43b34c0794ba18bc388845a82fb361452f8bbf170236b46d7817d0c951f2e38882ab0b1e28043e58afa980313842b048fb944a276447d41bd899e2ba40de461b83761b5230cc6190c3629ca5ffcb1313310eae1d883ab08312b46568841a97fb30140654bfb819613ea5fccda517ef36e45bf4a8f87862a3a5fac3c306652ebe4f68b62955f026c557834e8e0b109c4e545dd88662eba13bc5dd04ed13f67258e591cda18ac27e83470662132c3018e691c861c125f8c44917e12b4e4798ad297e728243b18afa97e31ecc5194ae79bd637ea0dbca5b087a062c52081b703cd15560d18bf084ef155413b42f995ce1c8a179cacf05f20bca039c01f00fe01ca5f8ca5b04b60eb25f6c1e714b12f0e07780cd14692e462898b908897112c64a4a2d945a399a3b8c3c306991d562bb85a685270c3c14943618eaa0d82183c30706c10c963aa8324890b0c1c1924347890a0d1a19dc48506751286250877096ff12846ec42d385a62dfa163c2c716fd0cde685833696fb32845be432b8656296a56ac81d15a92dde07e8b76947328e45304bb98c7629725c1c8f517052ec65dc8a608f3720243cd4b7b9762299a46bc8d714c913461ef8a5f07c213442434a8181de2a02445c0b5111519560c686548c6323dc31843e387c62f0a1bdc09706f5214e5bd8a608feb214c52e433d8c8623dc2c687f4821b115c08642998eca0a62193c33d064d2fae45b896297d329644e589a49607296c32284f50e2211f2195ccd10c922c0c6848d05066e0caa027ca5901c2013a5f3c70d161d123e252848e97cb01a404a496192c239925f1c08101a5293e4698a4e97c32c5c4a88a0b0b8d2a561b48b54826704cc54a4bdf8dfa1bc42644ba787f22e9a5b7ca0516dd2d1656781c6859b2d145e9404980920b32319ccef0c6503a60748a5885e70bcc29e4bdd908a37dc6f08de497a70ebc3e78bd304c92f6e2408aee97b310fc41f4bd784ca001429e4bd58f9e25424eeca090d360ebc4ee45ed9caa298c72185311139036e06d85ec8c6b237c351433d867a00dc31a4bd38eb61d243934b819b6e2e025e8c8c90d812f3e296871e979b301406540f1982e03c460a405980b2097a5dacbb5064d2f2e4ac875912a107f619381fd0c692f2607a80d501e627023fbc4d31cb505f63fb82f7064e05f45dac66d0c6918c63188bb4939f36b46d78b051689048e09185408ce72e0433989ce848f296c123832e978f342419b4bc59cc625747324bc386ce08ea5e0cc9f16f9112e2258c96977f36d45c044ef89de135a179c2f3159d2a8616082c716fe33241078cc5154213ec06d4ab5832e066412c4aa1980a032a195c9c7065617e20f2cab503c91cbe6dc877309421ccc6ec877d1bd21cba0e3c1c7154207225dec0db198919b606d862c8a4723c429144cb8cda132a5c2cdb51702375251cc9d91709242e476890a929b1f3c4a6461d84160014153417d992a325c0be826f0c391cbe51c872e9777379452b4a7d9a0a0caa228c0db198a336211dc23b08a1242e4858a7c913b1df451b889d0e5d245e388891697731d2c4ec87e0976f183c2ba85d2976b163453f4bb380a2025c3d54aaf94da0f0a1bdc03b005d08f611e837b08a127ae2528aae93cb27ac4f28a72976310d45d7c4270e491936325864c975b044c3034bab94be0da416449298e9224a25d4c35115591ce639c877696df1c5436d4107820e2dba2b3c5890acd2e9e0418042974b239c5c54ba38eb21fdc3ee4ba194ba2cfc59245738c1e15cc2eb499990de26625c8c64517212e7e4fa8a72973b184c24b85d08223320c0884123824615125cdc37f06ba0d425cccacf03cd2e5e28b89c3071e1e6a5cac8d511760d3a5c9c8bb0a812e4627a80588223140c0884b8f875e139c2b14b778a362dda5c6c807117914ae295825e9717235445d83508f371d043cd4b7b89d62dea5c4c7330ef92e1e0cb854695df202c57741118c2e036a082c11102092e163a5856096b7298c3a48b5a97071d043af872a96c72a9451a46238e82158230ec61d0c4609921cdc1090735259e3a087a4841733941058ce68a8f042438c412592ce151c08981250c09259e08a81290c09012e2c385048047008c025453f822a14fa4b0c96112ce29ca5a6c74104052d163fb82648cd323b4132464f8c9e132a2fcc66916c617e24b4cb45169a25a2397cb630e5d1936334864c8ee319a43b844d58cd21352150cb4d05410cf65a68b450679140e5a68502866b2d3419a40cb969a032a06dcb4501b51d1e5a2874680172d140058cb9199912165b184848997)))) (q (q (ReplayFast.packedGroup 6 0x8543a58b57075e309c28388651886296a10bc6f906560c5459b828d127a298c37c8315181e296402b83830ec61f1c10b8a0912ed0a3653187310b8215d41fa8a6306562cdc1d183a10e62303c52c805707061b0c60d8763042e296c12d8be301a60f3404082c3005e159210bc6f91722282414985c902522a8a10ac88114bd06ee1178a25143a288c57688ab113e225c45283f5119a085c61b86f909fe04d410a8a63110e0a345998141133e1c0452c80570706306c15982e50eca2ad40dd841a851b0fd461b84ff026a1be45318b330112000414a88eb14b610840ddc5a305b60fe45528a3510ca2f0c0dd421594be229c24e86b109ce12fc2e882151341085e1178a2515da227c44b83f5119a13fc52c8217186a2ccc61183690136298c52f874b0d560a323e3ca5b04b62f8a146c2db174e310210bcb3318460da41c1805714c60224139828d052a297c3a582db07f2085a0ddc8690aea175431281ba845f296411787c707420e8c2098b6c8f8f08bc4d489b7136a288450d8a5907060fd461b870109fe2ccc4498b75069a03f437c88d514c6221c18a8b0d0aea2d8a117ca5907060fd411783a10746298c3618b6d06a22ccc1e1893d0f0e127c5c587c705860f323e3ca6314be1d2c243422f845e0c3c1888c348657297c4678a7714bd0a4e5048998845f0fd44668a590706224c5ba834d01fa02a43b1822f09fe30d409a800105260fd427f81350df223544668c37101a298c3eb88870922150c25f8bd30f7a1f1a149ca630df223541fa88cd186e221c4758a5b0842168c5538b62845f298c1498a5911261be41c1834d015a02a407e8b7511aa0fd461b822f14b2224c5ba88d507060d3407e829306561be42d1882f0842150452d8491067a0e3a195c5311caa33ec37c8bef07ea30dc3418de11d3a30140658377058e002c7018e4316b620b424e84970922297c6c284b9071e0ca4077813f030a0cf46388dcf0bfe339c6688c3b12d21d3c66484851ce60caa117c887129e1be41fa8c37011228244ea8a090df208bc55e8b1f156a1c4c0008295062a21e44a584910cfa20dc2a049d589fe30d409a82950252266425c494f94b610842d18aa5178612e2475c6f9141221e44cc8491097e2f4c3e18ad88f8f1f1c15148cd87c21c02443c3f5025204d427f4837906e217a416c72d0a82150c41684b902520ca4152429394b20e0c1a680a901120a4c61a41dd93da077225cca630f9e1bb45ad84b88d9725ac12f42e985d20b462ce82d083bb298c4c18ac483af277c365402d8a7a00b413041cb83ae07740e5468d919e127424345358df214d2313ca63130615bc47e846088e3299c3238a90811311c4044839514c514d64e186e088e302245338b0b122a298a1d2c25b07490be646682f8850b299c31d8a9285070a14141439594ce202c29a42f99436275436f42b1900e221a157cac116010a764a787d2852f21441b4835884f718ec57741bb915a175455181bb0372189c262827b14e5083623883af05f1051e0a38c32841323ac52f408d841a082413040898112021c1fa8a5900ae1a34046827f050e0a741ca831116660a5c0448b330a210a5e14b82e505620abc3c38c458aca0f52346c38314b117761cb85dc872b298c4268a5f130612744678486853703941ca417b9ce618aa044ca590d1a02241d1817b072e015c1fa829a98870fe441f4879867a2e4412f4129892e1cb409489a2862b20d427c84e714a90a6e1c18c1b011a0ab413f829b05c90a061b48c1a82f72964346808907462db43988a63109a297c4c18b57062a1a341cb8a591126297c45b808914c6260c52f8057109a0fd41c1808d05020a1c14e829702f61e0438e43158df2233c24e86e909b2146c43c85430ffe15bc18a82648d1b296434683f514c623ec4268a5f119e1274243468d80ae0fd41c184ff0e02050415782b705ca021460d468b8d161a345838a5a988306640314a75887210cc2ce4217900e297c52c809b10ca010c437808301a629d416e825b073a296c13882171156060a491c9ed12452d5e531857512b61bfa14dc297050b0a1414d487994be00c443c4b1f963e16bc27f4b1f831a116a016c06f005917e673984ff0bf204d458f8a7c965b02241d18b2c842f1b9410b88b0963f2d5c6388c3a8607297c58f8815053e00c41814b37826a2cda419ca6310660ebc2ba86d4987f1bcc59f86e0987b330c522ca4514f90ca61ef8328847b0f6c11e4c3b8b36185c5e04c39886e283a046c08b011a0b9247dc9870e01160632387a711f515a62c08568986f16bc27f4c3587ea267c61984fe97c729640a3814104b21b0c5f14b6d87062db2619c14104b130c602a87c882f7015c1c187f105c905e6134817902f60982596c85107a129fe1d58e548d9b24044d746cb8d9a2cb436541eb93da15c453f84eb0dea16441c981ea953b146c370433799de0cda162cc31058a2a72618c2c5069d2fe64e38bf8985f033c2bb8c0c985b2dd452c4b4991ce010a3dfcb3b0f7d2c7658e8b48985736e42504a8981860e524cec6631b091efe2cd8bc08dc72a2437147b58e961ed2355ca5f0f021efc38e41a794b628042c7847f132223b40ac81a688971aac4ce844a929f2bb436b474586d22dd2109c21314690d1e1d786210989084e3a28776834f253c10981a704c90a9e15380030415) (q (ReplayFast.packedGroup 6 0x296c2678690902f0b7443142f993120be2117c22f14c11c1e5268a5c805f1c1c01746cd902e1b320c4c18917c92c7e4068b90870f23541c341678b22059c3034aab8f9e09943ad8a288bbf299427f8aab0e0115ae0c685a31356106a049c56b01250fe61fc85de92e31be44cd48a3931a09e20cac8ab163e06545338a5d0ca619445ae46d391e61b4a0caca5d0b56297437c81951656225407e812301362962194c6f90245065644a8b2b14ca0654455889b114603f45bc834b14c20ca404d8a588653297452a832912e206341fc89b108312de61d083a30d8629620caca5d11561e243c5819509022c7a0caca65032a0e841d186c314b106565bc8a5b1156062c532834b0856226c20c8a6107f2298c3e387cf032a2c7a282c1470a1506563c5814516ba1f5c0ca850496f3297445580fd16f216ac52e4b798df229325adc57505ad27864f089e714e52cae5958a6716f22d6c5324b79869622ac58f8b2b14ba16ac07e8a6516f21be452e4b79949a296c0c6841914ce10ac1fc813b14c62d744ca8763032a2bea5adc3a307421b0c52c432d8e960cb25abc91106352cae4558b1f027629743288b5c963f29742d58328961b27fc4324a518f021ad452f48e994ba172461f457d8afa15ac474435391ce15ec1a9421984322942583c49f0595031e06380c0848f296c0c5824696032824279804293b71be42d5853a933716ac553421994c615e44ed821888e3299c512881d08e22cac4cd46dd8c76276c36e4a8b94ca05041d183c884372a2c12c42118422086c3ee44679486119c3734987930e298a569ca6507c20f2a562c5af07952b061f283eb139515ce381857295530fe45018418941f1cfc5074a0d94b6196400e802c8cb3296c29e82610a4a01b40f344df932a2bea147c76313fe0ebc432427584ea0a3a235c8df0a0d0c8651884de85fb237c23542f58c762832179c5c7128d012632c804883e722ec19041f183e207cc17982f505fa09824e2c5791389274e4ed881d13a52a76386871509890fde26283f68ef71e043bd46899986192466f8688952716442c7860c952326546054a7789d622ec2a249d58f9e1d8c4a8499f81fa0d32468c8d115512666361857e80fb16ac03e4985893a260c2ec44a38c72128a2dcc5b909fd25de467884892c324dc72a494f829a05744d3494b91a2309a0ceca63019e256c0ce8984925b299409a83e912130f641e648eb87d20f3245cc9310f350e6653283990a1106760ce8728904b258473147878f0e096240aca61102a20923eac75f0fa921e65308717056a22ec2b148638106034a416c18d0c76071a36cca6713fe1b623e3c76316f11f0e1c18a588e1f126c4d141a5834a22e20eec1dd14c517e652f89830dc517463c08bea8a9f23545ba454d812e0f0a194c6f91539025e04b870e85870f0c5b64055915a12e2015ca63005601541ca421d94c61d2410e41bb90262b4a09fc4d50ee5015e46f8b5d116100be4c08a4e805721e452d88630df21f1c53183f50586296402b825b00561cc41d083a3105a0e0c3618be301a62e2c06b893d0106020418a8565005e127c39685430aae09945e987c3125900ae53187c710c621e43b1853114b20b0c52d818b19a21a0c6f08b3b0df2390c02a83f5186e23ec1948129027e153447a88f3105e267c1e483c3005633ec55e82db03760fe424e84911b0a1f5c61f81450a9e17e22a6c86300aa1f1c37c8de110f2296c6688a63058629641fa8c37027e0ca409488fb03160c54417899f07862af425c85d10a9a2dd2416c313100e2db22a7c8df0085153646a8b62827f298c1fa88fb149e14c40c586831676390c1898807084a202c4068abd16ea0b6c46a83f919f61b8409f87d70e02124416288771b0a17e209fc8d514c60ca409483f511f612e4416813f0922153c2a6838f032a2512161c3f501fa146c52c8b7707062ccc188835109fe159401782c3079921e63e38a6300aa242447588bb100e237c4b288b10f1221e2475c3f512960e841d18a5907062db43618b3307860d44475802e9297242402a83f512962c1c01584fe92970fd461b89090df20154216490987ea03f428d8a5916ee0e0c599831106a213fc2b2802f11d70b0c1e648cd876e3952443ca630ade23dc2af486394b21f1c5d9882f10c522064aa8ae4905f004c00b882e906f0da441b486386d220de1e18c22905f0e8c61a47c794c6297c4c1874b119e127424346ab9256096217cc6fb05f117e601b8cbb06ee0b1c6638cdd19e62f1c4e387470e9a12147018e9d0856373c72a85f88bab21441a745d190de22ec40384e714aa053c46f844c89ef218c437856287131bcc2bc85d4862b298c2ba895b0b810c0e5eb82a885b313a4335429589d23032146c303184d0a0638584c4845f201c4f0886d16cd085e21d83890779085647a8c0e80ab01545338b0b122a298a0ddc4bf0b9e0ebc48487768307184c2e9408994be1d2c4ec86e3030612543d38a4280ab0fd41178a1d14462bb44558897114a06ec39883a314c60224599834b078624f413380550e1e303c24f86e318621be418a84d909ee1702044c1bb14c60e5c1d08731045e229444b889f11562bb45118a1d07ea085c0dd8a6307460e84044821507c2260c52f865905b20a5a10ac1bb07460e845318731045e229444b889f11562964140876314be) (ReplayFast.packedGroup 6 0x16ac068858b0716298a306c99514f50346530880b0a26145c12f8a630e8227643bb886f18fa298428b851304be10dc40589af14be29941ef80d108260c4463640d194ca144c28b843714c2202c12f89af14be0f7c53189d9042a1d043b18a590a3627fc07e899f172a239c2b08043056a020c0688415033231b2068c8e707be00043b18a31107231b44278397081e15944a3891b0266164406887cb0c1931f651389db0f9d31ee405876311ce0e0401280430642020c16e87111526078c4f84a738b1627c24c5c47314e6262c3f2453f822614fa63cc9a302260e7a63bc58b07151c8e578872298eb14f45f342538e1a094a450c8e7114231ce1b4835098df2cbc32e4c6d800220e41e5494b8b0a0b8634d82e086432654571831904c905364058265075e252c0a6885e86130c244738320877b0fcc1de4c6b932a304a332c9d914c508fe22b82b50cca08fa634c1590f9d2cf63d887011076265c47645bf8b7e2cf446a835698cf21343a5819a98cb29941f78b3698c7299c4058a0308c52b86064847715c1173e02380450b9d1cde53189ed0e6d1b5e36b8aed08b51e6e47a879b03b626ba630c4c50d5a0eba34dc69b0fb512d63c088b4804b239c25a876308ee0092339c673177d317e0d78c268adb209c533456784be15b42b34c5d8b1e137a5c0c3970845192e5df8b8116ca192a5e6c3691845095e5e68c3a84a7095c12a8253049a18445728006946302a451887168dbb27fc36e4c1f983e174a3f9c431088a265425487f28127256c0494b2b94c6276459545478746151a02eca5d0a36017250fc51b143d2e9e531898306292bd65718af514f52c6605c80b5130612545d340eb982e3054075855116311a9e2c4845283ef1a9c0fb8a5a850b299c40582848bdb39cc5328a6703163a7421585ec98b70e845b6490987ce24222c9ca5b087a164a605ca61147227646054c5991e6298a62bc36916a92b7606f8adc9817302c2b04c5594be01141ef83690d01314e41c83cc98a3320c30b86fe989f1a245e345a5930e1692626c80714c11c4e3988b72899f23541a7428194b6133c389828098970f941f58a70989316445058afa82230444316497f917625fa623c6f10dfa29ca5a9cb5314c9310e24889a28d471d8c4ca86a2945f03ec3c9476b8ec628ba17ac8f305e91da63b4876b16ca369227dcb3b09f52de637a84eb13da2de261fca0b05b51dc609987708e5f271c3b68da509aa1cba61cc18b14b529264038a488dff322c5e046798dfe298a33ac6750cf218022bec0b7017e0324328857c986f265c2d446d991e61b6261ac9ff10162732561cac314c51cde53188f50e6d25ce53088070a1d1d4e46f875d10b51cee3a9873b16a125be66e8cf2929325bc4b98a728c3b03c430e46df911221822a5c8bb09d6152a25eca1d0dbd087e4ad8585097907fe3ad821f03fe0c320e5c5470212072a334c99707ea25243ad85b50cd11a6e09087e48d2b099434d84f30d292fd65fa8a66825f04640974af387e22bca5ebc25f00622f5a619c57513092bce21d83bc8dff1b9c57986fe8bb315e42ec4c2f941627fc3924c25893a173a3f8c9970bbd0bde3f882f714bd1e4e05a80b716ba237c3ed4207835606e4335420584be24c4249408d811a081c046820507d1081e1f4820704c116a62d784fe89fb1e4c27e45678b52159a60fcafd0b99089e3ed82270fc50bf63c482fc981f2ad41d082da923704f448d46918d22056432f468d8d1a297a605c84d03352ffe24a85f8855f261c157446f893a11ba451c613094a181a310c8050c42228a5f5c4ad00a627f2433c4f310de219a5f3c18b0a492f9612f875d16a12f8e0c6863b06651d5e53283a30f6111ae1d78757100e11aa442c88508612f5e51f8a0e88fb296c23e84f31412163c47c88ed04ca1f3c3ad895287d30fa41f98a70960f0e8c1e146e394be22dc371448d891a129c151473d92621cf24e2c9ff10b516b6255878b0a3216b424882a283cb079430647e794be1f6c3f382a305de2c1a14cc9c514c50a0e255850c810b02141418298950b13cc4378a0310162ffc5424ad194ce2b4420e4bc3919e12744c187b4974f17242e749a18e22117a4bfc72d0a86268236fc8cf13ce25fc37e86de968700ac5324ab19666142a556c49f0a91290e2d5831917ce2d0a164caad109a0b224a5ca61019a03bc1d7880b0e4114864a5880b07460e844288a6313b20e5c2098a4310161e042904a438baa0d3435288e70d9a1afc4ff87630262097c2c584de9297298c1cb841304ce15944a58a59012a2a4452d494b84ce01a42b2419183221f3a290c3a307422144209873114c61d2c4ec89831486252c1a78a5d156214841a78a250faa2f6a558c34f06b2289460f42d385a6325416382c118e22ac464b41518b5e05420f5c63703d5252e1b4894a87ef0fdc530428d851a2982044c08914c5084e53088cf042520ce4188832841b083453041b7836e299a5c8c38311ce1d8c2324787828e1e1a29ac53514b92de607a8c2e95c3031461c47b98f722b8238dc71b14bd2dbe3c0834c96cf1be452e435391be0d4a3eac8f50fa9283e47a8a0e905f20bc53245d1900e17422eec5dd14cd124e2db8492966f2cdc5324b2b984a298a26ec4dd14c129364c98b6e931303cc5e1486396ce29821fdc99707f5118e2318a66899f))) (q (q (ReplayFast.packedGroup 6 0x29944798a67128624fc49d87310b5223ec0a18ab114c2297427888df14f625c44414143875602d44798a670e6213d452d843d05b502d60318a65128224ec39887d7016a0fb431a40b58bbe298447a88f700c629944798a670e62050c52e8a330fae02d447d85a91282250c49f893b165200ac4038a2f0f26237c5ae84a70fca0b6c2cc82e1087a20cc2ba84bf0372259460f86fb0d7608ac14041438fae02d44798a670e6223dc47a814318d629720a1ca5b087a0b6a05aca6511e6299c39888fb0b52018c4a08943127e24ec4108ab114c2228c05a88df00c502d64778aa3176e03ec2cf406394b2050c52e88f50b921f5c13388f314ce02d452d83ab0106250c49d8063028a0c3c1e181750b260b742558600828b02d452d88f314ce10f439882da828729644798a67016a296c21e873105b623cc53380b514b60eac0a5813104d61cc41878a610ef2050c3128a5f0e96233c2b04143816a0eac4798a6714b629945588a61061e13c40a58143028a29740418943127e24ec39885ab03161be432f845f05ba164c0f183c30d8613fc47d8029154e205c4738aa2816b0eac15b8a5d11ee23d405a8a5900c631aa15bc4f50fad018e1338a5d14ca23cc53383ab010623dc47a87311562142c3d88b7502820f8446a82db076e0adc139821b0d862ad40318717056a174e4e186f90bdd0ade42682b714be125424341b98aea06e42e9468b81f61b8a32fc613175a268a2a1c6b312210a6e39d8648811f0ce4047829a83f709240fd807f03d10eae52c8a6113a229944798a670cbe0c3c5ba88d5002e00441d587310e020f842ef85a914ba250449f88f70086239c32e899f0df204a42a18a6511e6299c4a1893f0e6215d416b81b90d1610f43c18bf48a870ebc589838f0922150c5e987b70f820a8a32fca6511e6299c4e883ab0e621c041f085df09fe16a452e8941128624fc47b893b1652290453d865f04ce010c46e838f11ca217c1d7886d0c1e167c5538ae50f8209e232fc8f5127624fc4a18a5d128223cc5338a6513a21cc41d584ff1482197c38083e10bbe16a4350897113b929065a48a0f828e2ccc054834c93bb2fd4212814110be29ec1d746d5957a1b5232fca5b0c86197a237c70308dd274649f876b100e29824e3c4fb0cd925a62e4805c8e3b1d2c45b871c896b207c3b5440991be12d21d5ca5d11e6299c1d583b1128624fc398896908120c3c35082670fae290458149698e620b6a1d5ca6507de29742d588f314ce0eac1d88a6106260ed44a08943127e2ca442f886f10d62444190860d123e0ebc2ba85a783ee169a350c18d02ea1a8245ccccf0cd918963128a648d43297432fca5b0e22197a312c3df1851131e4ad86250d410bd632383c0849b296c668803719b20cda122c8b904bd090e6c28a5f17ee258c1808da10c2e08046c68bbd1489090651082450486090412684c705e90d561aa8c830016271c67d87f512d20d54602885292d320344b4435586aa2d0c53040cb81962f045be8ab317f5271e1aa8a9514b1214e6408c508e571cac53047bf98e2185c3df472b8e9627b458e8852886f1d1c627435586aa0da43958c7f1b0a10dc533834f0626214c53149af8d321cec4b4c74d0c923232334c3ed0cd105360a68a608543320415049639b762dfa250cdbb09411da654d876892132a6c6d34903938e1da247eccf114f90b4e1698cc6901b0b4c664400b85a6002a163c2c7198d1cee1638cc88d330b1c005462d92d218b2322c9691989166e59d859a86ef2cec1bb40cb8196166a174c2e914bd0abe39d825e853b0abc531419d81de067212ac1490539093e34c89dc8413093c121825514be11cc3c0820887170e2c53246438c8a190c60947d596ba2f9239ec0c90e791e5e5b58a5c8f07303c5334753920629ca049c8f70125151e4848a64826f04dc2a346d38da6299a37bc81b0ea51b6636c8a668bb327a437b446b81ea11aa2bec80d1595127605c8ae0825f23f42be408b830e04ba011c0ad00450216045808489271dfc3ea421590120852229c78309250d561aa82c706ee3014065435586aa33ec3fa845286ab10dc5338c7f1b0a0da452c8c0501960ddc61d86f318a216ac6388133093a299435a8a63160e11d42ec83550bce14323c2c9c90f611cae04d8a588d4f16ac48885d88bfb1e1440d8a0e8acf1e044b14453935e323a21bca5d0c7616ac5fe8377058e1bcc67d8c7f1b0a302452c809b086e31f4639874508a60ddc61d8c5918a1114e4d78cc9060e2f1c6368c070a2e144c22987a714c5114e41388e70d4e159c498875d09621e743954437981229742d5863b14b22ff41bb82c719f631fc6c2879713a227cc62985170a260c1c5e38c8718a217ec2fa85fd086e114c644853498b331646384c898136315c450875d08c9316604d8c7318ca316459b899719120c72627c74d189d323e1838c87178d32365e38306991317dc5c84c4f989e0c1a643ccc90c9131fe63f82c706ee30140654c8594b6334401b874e9903032c1bb4c7f99f612144d78c5318fe30140654c7f86ee30ec6288c7118fe299c53286b5072e2a445314c7f98b22cdc63289970b1e0c7263eca2518ad31b652d8cd1006e25ba629ccd114b6002c01b874e935f002c664874c85ef1d8c586408d9b5a36bc17d82f701191f2e437814f16250e2e1ef8c5281a3) (ReplayFast.packedGroup 6 0x299c1cb8bf48a83298c27689ed10121d0435a8777150217841d7423389d61bd459f80fb0a822962076c233173d032628d80c880c303b403040c9944a03222f9c0830f8d15063a285408a9f2ddc2a0444f983a113a2a5cd8d0a9515062a78540875b2ef41d640db977a036a2f5c67d0cfe216a2f0c3a3074204540898a5902661b0c58383d114c22e5456b45d38b921b2a2e6cbaf14c113a64778bd4832313a40c844cb822a132a2aec6ed12b630fc2ae45c58236044c2e6454b9212197a27eca65072e178222cc8bb0a361bd422c8a1e89db1cc435a44cb8226152224ec4cb1ce6180a249ce9d01a23a6a16cca610d1e0b62039ca5b003201ca241c77f0e7d032640e80c8817302dc05c85d2850323cc1404477872e2534531446d94b6334401b8bb4876f0edc52e445981ce152a227cbf70d26258a1d8c03718790eb666c83a5806e2c6a1b8c439086629c219fc983154e2444387826485e70e9452d429985ba1c440f4422994ca0fd42ef41e1969e2ea20efc1df03c2034a110cb2f05d508462d5891680fb1bcc03e41db93b60eba0cec8d506a100960128a62829b003c0ba8102819323042b34025804a03240a68a5914c2202c48089d90e82296c12d800113fe1ddc1d7818b033a141408f83ac8383363c19f414d932a0a6453089d9042207040ed814d004a24043af8001025604543ee88e704421ddc52c8a0f14ba142c114841315a60d9443688e512aa13e46238a1b149d08a600081c112021d7c1a686c313fe08a214cc49714ba0344012814d0192296c1088a6107621dfc52f81db12021d7c0008371089e1f7425687c902ea0a644348b0c85330094108877f14be07045308a2712aa05340648a5b13b2076c480875f05e60f841ed83d7053a296414c84ed0e8a026c5cd838508162b7a227c1db11ce13b452c43b193b21dfc52f81c103b624043db87fd0ff204b417983e107be1b9c4ab8a5d07622b9451089f90db61adc4e643b18b56268a1b8cb670e590bce3bf8a5f12021d7c00087570f6210542078413072e067c52e80d10e5a296437886fd04b611b4179844e84231ffc53040c98422032405c8476842329742498a5f1402053401289010ebe00040688a610e820a044ec8a21143608a4108877713b21be4513895509f220d439686b30b8a1c2c41442298eae0e8c14e8457028207940cb899510e5084642887df14b105363d98a60804b009452f86cd14c100960128a5914c2202c108839714ba16ac3af8a6313fe29844ed874113b22a940a6877701de256c2ba80b9018a03244ba886b130225ec4c387b106422a7452e42118422298c3d98a6084230e5c52e800104220664312421194c20e5c2d58901000202e406485970c4a177c361831107620d344ff8c7a833f0da42ea4025804a2a6453040258ebe24044ca821114b6009452c819f006e27c42c283651046378467d8c051902214c39d8649178e116470189af17de29740688cd11b3212743bf8e731b0a29846e785ab12062d2c34184d50ee60dc4530877f14be208c52e80010c761bd4592848313be116c50d83110eee2a7431283af04522e721b8ccbb1986336458d8d8d1b42258c6f48dfb150e0dd437c8d9919f6214c6618cd9163636346d08a610d06373c4f8858513fe29740688e55190611ec2ed8c9706e21c3438a8a61132a0d944d48a1b0eee21a42648a6286e31b844d5877716c20ebc2ff8b050a062efc3368dd516b237943268df70cb621141b884d31cb613f2241c1c116ea235446d44598ebe240405c80c908b21e244ca89ff13e2237c4a542119402120a0cfca5912021d7c0cf88e70422237c276c0c501362984639873d14bd08464058a60833f297406889950ebe067c2548211120217cc4f84211842226dc4df892f0bd60f02108c9010ebe13b20cfca59132a24043af80c5019211943ed87dd14be2d740ed87450b56298458684af13e221bc10880830b22163c0cf82dd0a3913b64ca8b0d095e27c41b2858509d9217e52e863b152d1ffe4058b82804b296452e873114ca0e5c4ca80b913e20d94209840f082a0e8c5318585132a1d840008025104627fc3c488df05c1009636188230926297c2c78a5b13fe26543b080c901a21d141a7834d004a298446888e70f9e276435f8a2b0952171c43487dd05ba1ffc0048bde90bb10c43da4833819a2bc41df47a58866109c5c0473f8e7e1e9240cc8cf1471052e0a58a5c902f0f7c1ea47839642292a31acc2b0c6a128238bc40b0cb91aee30b86a197f619b232fcbf712c618d65b28da0809f29641c1804e8bdf298440c8c008b3f260c6124535817e031432985348123298414f8562811f0244047459b8b362f045be8ab309f5164e47383508323282c253819110b913a663484a68957237c17044a7941610f44a8445f92b61f3c1d784e904550ede0688b22875709943e78928868f036c58d88fd006e22e215bcbc102ee032a140c9d910162852115ca6113da1c820f2ca6507de2a2a0dccbff14bd052e37c845e828b25a452e414390da18641a340b58342164a031c8f314ce0eac3988063016a09ac098814b028629740a2830f14c2189452f8b030ef21e620a2c73111e6050c2ef83b105b5050e52e8a6502860fbc1da83b1075602d40a58063010624fc2d58a610b3213d42788b0310d6079416e832082870eac05a814b00c6)) (q (ReplayFast.packedGroup 6 0x13b442780dd0fba2e8c3ed880101da2cb45408807112a21d2076c10314a21732050c0a103ba298206ec8df0b25028653080dd14be0284530802b17662c1c187809b06d203b42c980550786053408c817504b62ac409681b303da17cc0f340a194be2ecc02a8ae914be29843a287b30af21ec41f080a10c6e18e42e940a194be29843a287b107ae1a3c02a842101420da404d835906fe0e14403876304b6059453089ed14be00ac3a285790f620a7442683e10d1e015421087b3100e0da41a9876309261bcc04d81490b9e22b4167855d11ee28cc25b889711560b643f18891037e2b720b2c3c903161c145bd82db159e06fc2ce8a0b04d2059418440ed97660f0c1368a6100562c1c187899500aa05d459987630926096c34783490f661e4c1e583c904be0f6c1eb83f316f6088c185405594c200ac52d80ed14c2093c02a8a58849f299c501828480ab296c02a8a91026a142a02ac76314c227b40768a5b0c5e1bcc2bc833d00aa1e6c4c1827d1632097c1c784f509c619ac34e824f1622126c47288dd08d1015652d80ed14c2297c12a85790de627b403183ef072e16ac47d88ad044e015212ac12d0b61073e3c08b7481db2964530802b14b603b4548412d8ec618bc48a8493013628241b48bb30e8a164c4078311061e2c1c599899517e61f742c38ad3117a189409681270af2307a076c0ed14c2296c317891509261d8c1cb81cf15621d120e7ca5f039e1c4452d41cf839e09544738ab10cb90956588844508ca24c461b8630839f296c50481cf1109089e079829481db03b411383ad14c1089e52d8471092627f2111c08317d103b64558a1d114a288c52d8471113e22bc52f80ed186220bc41b8a5881db297c238876314b203b42a08b37000e1d0a076ca0914be11c404d8bb30ed6020c0768b0718821592076ca0908e21dac27a876311de166419e86f30c5e03b452f87b107c215e437983690c5e018c1f7845b0b561c2c2fd88ad088a1f3c33c40ed800e111411387db044626ec12a870b0bd616cc07645c58fde17143f1455594b6047c2aa43cf930e0f3a081c1a1020519e62bc8a5f11f6173c376867913c627a442687fb059d03b607689448433086442c45b38a361f5c5ae85b280a3014448d45b38b6628ea186c7590fd20c32339c00b190919c61d1814c8cdf360c52f8d990cc62fe22d8c5790c5e286437989ed0f660cf451988e90dca138c2d8830a8947287425141fd85f60bfc0fe464b84be172451d44c78b0e131a2abcc170aae3052314cd99183a17622fbcd8f1b4219ca0fbcce703ee3392010c021003e1e0a2f8c0cd019e273a00dc01900361e0a2f3ca6711e61b722eccbf7133a152a278c7a718c5136e38e8a5e894722fc2ec412189e2136c25141138242044c37445e1950e3a7444e45cd86d22aba2d8c66f0cd5046e08d8113134515061f783970a8115c645b8972896b282427a84b48a8304d440b44fd875e2c4a249ca610ae2298453189ed000e018c249854114ca0e5c27586f509fa1ad42d78a9f0af20874606457183ba297a2a0ca65072e29640688a5b023e06da249c5fb000e124c0038a65072e15045f18b330a15150600385fb0fa6142a249ca5b0c5e1f4c285445f98e218a4350445b8fa613f222cca6713fe1dba1d6c02b14c9001e53081dd000d0ade34882648467192c6ea41eb845220bc62d41d399160ada0e7ca5b141221020c8c99707ea1f92003ca61000e0376533863b122a298a003ca61000e2c7c0038a6114c6037428b87d70a2e1d8c504862f13da13ac37a833d0af2270c5cb838f0cd61f443e681d30ce2216a06ec0070c5e116a003ca5b14be299453085fb0dea1d8c003826b0c72144c445857d0fa62964041825b01ba0eb435a40dd94b6298c4f684eb0af2062c1c9805b03da282c2c88afb132e26ec5a987310b8a12e2003ca5f14ca298453189ed000e1bd411985170fae037431b86cf167e0e3c2a08741153e117a06eca5f14c608cc28b87d714b203f45328a610ec6296c4f684eb000e1bd406e86b5166e150409985e107420e8c4cb825f0aca05d43b885710102239c1c9866b0322016a06ec233180a320452d8a5904b6298c28b87d7092629845a187630d0637846cc89ed0a62390c73984eb1b9e001c7018d851caa1bd463885790196062c3358cfb039e36bc58287bb0f821f1406e8b97032207aa1d6c1330ac908ce22d8a5f14ca298400386f514b2301422c8c8108b618ec74e8cfb14c21a0c6f08a5f14ca2d0c6cc8a630a62390c7398dcf000e380c6c28e5518e215e406581cf1b5e1eec10a823316660eb222fc45f142d116e2fd86f50be2116a22cc6b5026615045838232875b18dc5328b3f0466174c1338b0715a5037653187d714c216c42e480dd071e1d0422f42af99a20eb452d41038212040a0e7c29b135e2f1c39740dd94c627b43a08a16800f001c5488a62800f17c452d869314ce146c52f86f5095a001c13380fb14b2298427584591726026c06e808114ca15943c2400794be001c53188a5112e1bd44ca84a914c2173427589ed16e615dc2b084ed120e19fa003c6f50bf6146c37586370c722d7459f88df147e22c44628a630fae0abc3ea85f70bce26542548b73149a073c00382648d271a3c531400789f2001c425468f8c7628944e9467f8bce275a32fcbbd0499001e35780068c07) (ReplayFast.packedGroup 6 0x39cc533839702fa37842ef82db14fe390c1d38e6308d50666531811100ae299c5328a91072e06642ef899707be2b1415686250002088215bc2bb04350ab65488a67072e062c0be8332849b32ec5f785351986333c66c8c83068d0886548871100c6190c23e4111844216ac37c8a6313b62984088805714ce296c0c58a65072e109421e87250b462a94214842b049a22ec1a285b313122d8c488899b13460f844c0897b11f6127c54183eb059621340f8877717da2a74489424d86ee32ec16385350d120bac661824d06c2116c02b8a6114b6373c26a868319a2336401b82210c2e320c63884fb0cda18cc31487751c863784471834314c636647018a871c0639cc52d8e431b9e00dc2988445052a0cec13e862b1cd60eb47248a571bca37542fb8b5919f50886088805714ce296c0c58a65085605f61ef8220822329843418de100ae298c52d8dcf197614d46618377058e1a241268cd119b200dc0888617190631c427d866d0c6618a447182eb06c2116c26a87731ce614c472a8d991c860d0c3be829508d239ac5af83731bca37542fb8b5919f5044653086831bc2366465d853519860ddc1638689049a334466c8a5b006e0ab467d8b1b183a0bac1b0845b09261dcc53185311caa015c6e7862911c60adc1b98de51baa301437c8d9917de14d46618cd9163617dc5ac88071176146c0be8111097a159c3c086b1178608bc60a8a230fda145215bce7306ea1df414a833b04fa390c49042ad9bc2298c2988e5506ee32ec16385350d120bac661824d06c2116c6688cd914b600dc530868300ae373c67d84d5163618a42ce429f91e20ada062c29f09dd01866cc8bc7169617645fb8b1b03ee0c0202bca6100ae16c4531405794ba015c530880b00c208445428a6313b2276c552826480c329945308a5d00ae191c405806114c62a441cb85df132e0f7c0968b2f0b56276452c8711148e28945ba8aa511aa26241088af504c90186530805714ba2c7c32387110296145c53189d909e1015e52c8a6114ba01843298651055a202c4de80c514c229740308b0b055a26f44d8880b14ca298c02b802f0df2276c2d589ab0b9e26540688025119211ec24087150e1a310c26485db123903160628a5e80af0ab452d82b9087a29941cb8a6114ba110403086530ca2202c0c68b0b00ae0f7c1f185df025a0f945978b7506ba2b3c1da81e68573298452e806116160ab44de89b114ca265406880250ec625442408a630df200bc248872d09f2239452642ad94c6298452e806116160e520bfcc710c2e271a062c2050eba031202bc51b1176015a030c06111e6298a030ca5d00c205fc068814a82ff298448a8a6280c3296c5308a5d05ba1c5457f870d14c62764305880b031617cc21e82ad144a286c4d6817f00c2276c2e788c9132a1d8c26489530b0a171c27e42ad94c2298c4ec8c3482ff276452f8453119e1d2c3bb85ef098a09144bc812f090e12645b1406194b629941cd818b087a01cc564839708820f8c1ef85df025a0f4c1f28b2f027a2dd45c0835d084e0d6c625808301020cbc58986250b220ecc0a182750c0e086c13084ad05720ab40bf80608be7202c3868715132a27fc57783651436255426484c50be6237421f460b94c2245453145fb8bee37522f9c80b05ba0c7454e85c71625173e5b1899511e616142e745e18b1618322e9cc4304bd173e3b189ff157e254a1a3c3470a062c6c2ab861c84270ebc10942d183e20b422e6c8f309d116ce3c089830e962f0c5538977086116c652f874b13061a322cece731c06390c23544b18e22237c28d85ab147a08440a58a6914a61d7437b84b111de19dc493860a8a931d8c4a384e90b1628fa0becd991b0a14d46618cd9163636346d08c83177e05f40758502896712cc18d412b825615222c9c531088915762ff862c88972d742554347999e336452d8b1b08960d1a29ac37718a114164068648896f201c25b44d394ca0f5c47544b7941212da1bec6170dfd05de0bb859a816302c41be8aba898f37944e78b84896f1d8c46f8866892730ac31a866314dd0d8e32d8362809f296404d804e800f001c53144699ce611a20bbc1770dfd11de13e833088e337942f88b84812b032c0bb809488d71dcc47187330bc111a619d862b04f9119672483ac88b736643b6899d12050d8e6fb8362889f134c3c64445946e1e321d6ca371cb90d4e6f48dfc86131a643a742eb8d321d32005c00b0e990b663a3874c859f3a6c3ca42a19d36193a14ace9d0f290a1674e86a884fb3a7432742558e6211da128c0ef1065072e37986a6830f061c0e54227819a089a0a1c8690285093e2828a64811b006c0464209934229720fdc81914c106fe29a8a5c83670944104416595622992062c0c50e79053636b8a5c829315d4263413783f6296a096c2eb14c902d605a8a5a8127024c5314103832e04da076c0d508d50376227862881b3166c32240bd9386192a050c4ad1721001e0038a64812b0a845e0405589aa1dd2003ca5914c2001c533863b1229001e02a809b04b6298405080dd01b229b45838397000e15940408095017a00ac28640d980aa0374050849314da04d404d8763020626ec1e18b910cba2dbc46f82290fb502f64738353017a036206eca610142319c536813513da026c02a8a5f03360da402283df18ca00ac16580070ec6))))) (q (q (q (ReplayFast.packedGroup 6 0xcec13e817b16be119472a8a57072e01cc6f241e98fea07a217dc3731bc2379203fc2d319a2296c6c28a5f0a0a22342ae80610d0d01ce52d843d14be2e146d68daf05f60bfc0c58ac90b761c9403f807304ba0d6a0bec17d14c907a60f48a628d1f237c52e851b17421e2452441e994c207a452d468780aa238c34345d58efa0dcc2ea428593da29742d584eb057613c451e8b4712f62a743cb423384660a122cbca650746165a142cae7150e0dd472182848c3b288c30e46878e662a1c33fc77d0bab2d7c271c29509c516de3fb85b6893b175424e41d794ba075c52d87110c5e297c33f8369069e03f454b45b782f623fc2ea85b68cff075c3fa8a5a8b6f399c24ec49d0675075e52f81d70e8a2962271c17b04fa0cea1dbc3690fcd0c2e4818bc7152214120ebca5914be2f340eb41ed8b6e20aa0ebc1d714ce298453181e98af21fd452e86f30f662fc422489ed132a14643b1825f167e1e5c271830b07260b740c58083071a07a462481ec83af298452e8a250de6075a142c8e3150e0a120ebca5d0c760edc0eb43318a321f5c3ea428586622d7c7318593050919e640e8a330acd19de47388df18e510be2178a5e844f15e437982268ce329941eb83e50e0119b616e85c688fb2654031847c8cbf31c435d465b84ca244463c464f9416137a325c11b073d192646f8b8c874b334452d863f07490aee53088070575191613e853102f5190e57a8ad888ab260c22a84310c43126c3da452f89921882238c7d910790d4e6e7854b121e373c53088e306a611c429746418936184c45481828a072fec06d44518a6a320c281861708a1060e24d8182856327b445b874b056118fe4298c8318e2185c5fd84508c7b1a0c57341d794ce204c0eb437d98e20b043148b1b06fa223231cc49b098518de2c2895b0c1e1d5231ac9c10f9e129c54944b19206185c32f445985e61592221ca670f5a2ee422c439194ce16b440589df0da612c422141278ec6048c5d28126853b15e44f68a650e920e4414e87b08943366460e84a089b3298427580fd13862e2c29d446b917611aa0fecb8503fa11da030cbc700c10fa61f48b36822b299415683df026a213a05ec6f90a3622ec24b84d90e5a045405e40c594a6031412f4633917628f43eb84e106f2158448385ee8c63146c45d84e7017229540c780908c571be424b812909b21722100ca3d09021d9a0bbcb5f02f50186314820100c1002e0bb800a8c470b4c005461f901a002a0bbc1771019074e0e9880c841704a456c40db81b60e9445c88fc8037008400d820a8c3b2384526461b802602a43b8461589f22f44264422b84562982184ccd114b600dc184461194c221ac39c45cf91a22dd2095c53f1231049e26587dd024e04aa1dfca6113da2dcc1df451991be1a8a235c51908d512866cc84a10b9e18364ce890e8bf7070411944779b3217ea198cb5f0f1e0a54198827d02f62574732421994c61c042d488fb04310a160bd828508ed182e1d785f78c3e050a2f9ce0317ba1fda2f7c91116b609921f5ca5307d5176e53080ef01e61f0c5c5822086af298407780f30f860884468835682ef0ddc0bb853483a7214c64081d2850b39ac142417b9cd605ea2eccd8f12110a567398294859f39cc16745d59ce618f22e7cc2b0ee512862508772841f2ef410743958c5e0e522d9c3690ba90b264d382c884a3094453042b987da0ae2197c6f9065d167600b86708b130d8422d455d978e10dc22d40b5810602d22a1c807169d14ee53089ed0c45145653088bb100e146c0918b6289fb265c2ef44f38df214ec4cd8b628443088453043eb87d6097a278ca6113da20445a6427790d223744648276893312a43ee42bb8e0622ec24c4059871e270c02c422b8e8208aa109ca6113b61be42d582bb042502f65ae80bc87131cac53084eb0dea0e244d1898712f6127c63082c889df0a6418d44d594ca0f7c41c812c8967273c5fb44b19366190431f8ac70e821f5224cca6109d60c5c5ce83be85930b2439044938f12259a235c49110ed11a630886150a85025604a8534843f26543b1821e8403080458d444394ce23cc221446394b62824348899707ea23b447c87cf0cd1015e532839715d6142402b43eb8b1214021e9ca6713fe23cc4ec880b08c50ece53089d90d2d036606c8cd8875b1c0c2bc8392874f22ac44f87f2868f29842628346872b28242c787110d290d1e4f2871e835706ac30d404b92b6012a0f5c1eb14c90cce4f58264865f183c2ba85ab13090aee3078c32838b2cd40e242b9932e2dca156ca630b622982149c21314c10936473838305c103c665d8c050196330c66c8a5917de093458d88fd000a082c078862c849b032c6618bef19b22c6c47e81f70ab9069e52d864714b61c440d3417f990605fa110cb8f04c9066652e805794c2298c02b85b082231e6c2da822080af0664088821114c2298c4ed85ab15221c4402b8a6714ca0e5c1268a91132a1d8c031858f1412088448e880905261f3a126ca67075e2a440c584250ef22a945b182651192234c2798b1313ee281c34384b28333298c0888a5900ae29941568cfb0332301412641999b9e0664530805714c604445328a9114ce0e5c15c8e0302fa201c55484b085730ddc65d82c70a6a1a245e386290332366460e843708b6124c5328a6302222a4402b8a610d06) (q (ReplayFast.packedGroup 6 0x15940ba81270ee22e5404082f311ce1b0431a814f0f8d03660178a9119a21cac6c28a611b9e36645f7837718e2276c3df829d053606040de80ef0bfe301406c8335066e2d2c0178d9906ee2a4414d8d8506120c94258818f1c86334452d85311caa1a0c7018cfb04860154399877d038223cc42f85f513e1070614a833b04fa05ec5af8a871bc2238a0dec9db132a0fec13287130f61063e53081bd031e298a0dec39114c5063e52e8a6109d627b4278802f132a14643b186f50a2a2cfc224857716f216140de895b040e0e4c02c8b150316020c2d5805b09dd061658b84a7159900be52e802f14c5012653283a1074600f2017c2ad14ca0dcc0c78449044a29844f6872b09d61bd4017886f030a0f7c2cb8a59007a0e0c1d0830f0e0201241b541858e5636145f78a6106e6063c5a18c83001633ec24283770a6a1bd40c28449044a1b1c317829b178e240c01780f301de17fc6688a5b04f61a0c6e78e0318e2185c27d82af14b230142a58383064e015415d81c111ae39546f08232844b2ddc1898a5907061362017c2ad14c229941b9818f030a09ec27586f50d8e18bc0178aeb0b2e29641c1803d00020e841878ba10a9e122c1fe8585059100be37a8a6106e6063c0c289ed089213ac52c89db0b5600bc0f08383085a2a941fe87151222080e1c48636831f0614530846b0d1d061652e818506e60ab42cb818f04062ddc187803d14b1080e531820306e60614156818f14c221bc53285970dea13941ef872b13da296401e838307420c3c2df85df0093213402482d504e5063e1018aed0dea139444b889f114a15140c7814f0899080e5318185055a0dcc52e86f50b2e298427584490406089452c803d00020c3c4e182c2844b0614156837314c229741128b790b0a080c5758a6507be2964118873107962cbc4da82c885872dd446a8122807b0ab45328b6d05862cbc01e42c9987210643b1864e84630ab45758a650b2e0f7c5b982b90fe20f341d08b2f16d9089610183fd07062962101ca6113da1cac0c282ad06e6297437a8aeb09d629941ef8aed1176201c53b8b47143a288c28a89230246080c27c822510da1614024861905de1d543568347131a0efc483827883c30c4c1c784910a9d06165318373065229841bc8a5d046229641c182bb11ae39545f7837718e2166c39d8c8309f6185c10782eb19f62f1c1b080cd01de03cc1ca82af0ed2334452d85ff10de13ac3418dcf1c061c0c298857908de27b46c281e10a9603f402a8c05064e17ec31e8a87030a0dd41d2418594c221bc2758373136e26e418f82c9030a2ab215dc5ab14c21c0c53282ad07c2272453184910af211241c7873709b2048412f423194c20de452e85ab09d61c0c1188a5b180e1c4452c80fd07062e2c15d8a5907060c5c531423194c20de452e85ab09d61c0c52c8383046203f43648b8b057629641c1831714c50aee309853f073d08c61948a611b9e0de41b98a5d07f6235c72a8bef06ee31c42cd873b190613ec30b820f05d633ec5e383610b5613ac3418e030e06229c6038d8519a20abc481854b00aa301423486130aae125c4ed8b9d0996048c193872d1c8a08c41cf88c90bf6154c3998715104a18f46f082ba88d329641c1831714c50aee3be82ba862f0ca4530837914ba0fec2d584eb0e0611244f683fd062e183c31b8573046225ec621849f071e0b241c48a9d13260c621feca6113da0dcc13283af154a1d24189836a87f716ac530870314ca0ab41f089c9062e2e74531849104ca11244f6838f15490e962f9877d09c50de65a18a5c865329745768a1d1446298427588bb0652298c2d58a61100e11ac45d84eb0e0615e427889ed0ac62cfc335837908d20e221c6caab1452183c3b085d286e7297453083d314c50d565318e43121a19fa17fca6301561caa15dca8716be05ec6f28a2d09390ac67218a631b3218a44718a87121e2e146f28a5708ca164c14a864506750a1e0be87448063298c52e85ab0156298440388b710f600c43308a61100e22dc43d866702990a1612e8af28483120c53140318062298a113c0dd16ca2fda0e5c3430ba900c65308807015622dc52e80070e2a1c3457f84490bfa128c117881505621d2c4f68a3317ae00c44b983f7091e21ac0a183af131a25e42c2860701f6072a10bc3f1042d0866641865e83d31d2c403878111be08bc59c847307ee21a40a1898f12f209e44a488b483af2b3c1c6415d94ca297c3128087108d02ae0eb80ab14ce209c52e85e714c502ae532815d015629644958a5f0b2e20da0aeca6314ba297c0558a59152a16ac53089ed0a360aec4c082848157075c52e800703d202640ae8a6281330c3c1888a6514be0da402283df033631540be859707160b2c13f885101320a1c63983fd01560fea0aec1d714c227b41898a5f14ba001c2d586f302ba1c441088227180e03f44508b0904ca244432541e398e2320c6028bfa82bb07a46f08a610d06373c6c28a5d14be0d5467d8007190631c416086170dfe14145e38903027e380c721873300e6075c20b841314ba18ec52d85790de616ac53089ed0626297c52c809b0cee26543b18aef01a2090425788f305ee286c23d808302ba21a416e870d043213240f18be080e7320c63882c10c2e1bfc2828bc71b3229946c28a59180a0e94487862911c62a1c2988445052a) (ReplayFast.packedGroup 6 0xb1c02585350d122f1c156843719063954298808b06260c3c188841314c2373c6f085ab0c4a1a0c4ec8c7104261be430b84fb1b0a11ec06d830b0a961c4409f88e308da17ec17d8de506ea1df40488a6314ba31dc37c88f313fe289403081bf005d02467018a570fee05ec24e8e671c8623fa045c00b14c600f4479804b0332298440589d9154a022c0488a5916ea08c446a8a3481531c444764095870629941428073055a165c1f183a1080e1b0c60d835d14ca0ab4416857f159e0f9c1c54091807a002c5318a6113b2202c479804b0332299452e85ab14b20e0c5ba834d11aa02b40548b6309e6159415c88fa811700f453188f313fe01843e78763145101ce15685970121018653088071176298c07780f3044100f6025800b033201cc52c82ad007a165c048403d8016298c0258a9114b6390c0cc8a65055a33ec1bb8cbb058e14d43448bc7006e33444468b1b086e1da40398a59007a0e0c53086831b9e0f7c72a85310b2e022c530806114b9022e024812716ea0d34380854b015a02a4045406194c61ecc2d585e1017900f65318a9114b626543b18e55055a165c048803d12b62dcc2c28731162a0b6a01ec2ad14ca165c53086831b9e0f7c53185311c86018401e8049024e2dd400a80110e02022c2a5409194ca0ab45978b7081170b7c15b8d8480c3298445d880711be0182039c377001632ec1638cfb009614d421b8689178e298c5488a5b006e33444468b1b0ed2066452e817f16b217646e7822714c6276c53086831b9e3954298808b062601cc04a8a6311ee23d453085ab13b622ec51e863104be18cc2708905012221ac2f740959c86049a039ca610d06373c5318e550a6201cc7218126811729843418dcf0b561be453189db1522296c4ca8e550a62390c09388bb100e237c03080ef13362dcc482863280e72984531899516e60ebc3b188bb147a08842b1895917921d2439384e10b161ef45a8406194c2298c1d78bd916c5012e53282ad14ba298c5308a590ec601cc4ff80d110162764479804b0266045418e83650b22256c08183c300c20e8420a85650d86022c1358b9503760a042c681eb0c3628844c48b63004a239c126827704be17ac5ef810108f5018635a82ac8097298c52e8a6100e623cc4ec80d113fe299437c802b004a08740308b1f009617240948a8504c9018652e8a6114c6296403989d914ca00ac012806111e6202c4ff8763055a296c0c5825b012a2ccc209841109a61ec41e489bb07b60fcc18e85910b8e14740f38247088e2c4c0fa81f1159e239c438896d15122e6a04aca6314ca29745308a5900e60344015802513b20184479821d10162dd446a862b043e0882045c40f08b1020604583c280e7298c3b1807314123172039ce4314ba29845a18d9914b21a0c72a8cfb0016298c298837719760b1c16c8a5b19a231b401b8bc70b12378404080731b9e31c409f80f101b20374093408199f63954530868314b20ab452e8b43180a2fbc1bb800b19760b1c16c8c6d178e162452d825b031600dc668876314ca390c6cc8a630a6202541568a5d1686237c0058a630f66201c45d8de106ee32ec16382d918da33ec5e3858914b6062c01b8cd10ec6299472186830df2373c09f80d90d6a165c099811507421b0c2b2826b0afe020443c82b510de21ac05c812b04aa12ec110409596ea373c1ae8367024e03740788b1b18e2223459b892d09da045404a83f3159e305c60a8557030a15443e740d99b9e237c60287631b321a0c67d8a5d0016298c2988cbb055a2fbc63880f101ba238c0e58de508ee2d643168c17182a03ac30e85590ab62e144878d85045e12f43c0898a80e7299415686b502662c1a030ca630b5a2b52028c81b103e22940a2402f8f9e0e32005ca610886297403085170016298427580fd055a298c03189ed0892270c1c7853b04561d045ca8a8102fa076a005ca610886297467d8051190614d4005802f132a018428b851301a2063c72a8a6109d61a0c6e78d9914c6390c298872b0fae2a445b984491b0a14144e1838f178e08ac2c48b4b10de12cc093405180c2297428b8a5914c213ac07e8a65055a298c4f6844913860e3c11586110a7621bc0de8b950d6a0144583406194ba018453083d314c5018652c81690dea0ab453283970b56301c52d843d14c213ac53189ed031601840be85df17c60ed41d681e680c329940b4839714c2036437a818f0b56301c52d84eb14c6062c21289ed00c608743418c8300160ddc29a829b005e33ec5e385891b9e229c6c28cd100c201547018e430e661124094816d10de0484115825f09221cb46f087cb13fe01ca0b6ca6113da17bc19082651222260438a820282d305b40b48a5a82db1bd42d58c0682d329843b1816913fe27cc42f8a1b144226d43868a290c2a298a0b4c02f1b9e036467d8e5514c213ac37a88a71b0a16ac6038cd106ee14d414d80611906002c5e38589031e1a0c5318e430a62049a030cd99178e2d2c1568bef17ee01840758c0508a1049e70180551712380c14a833b04fa05ec5af8a871bc2238a06cca65055a03642a085ab072e298437a87b114c60f844f680630af204a44b586ed09721cdc49c8b3f0a0215f412f40d994c600bc5488a5b132a29842758a65031e1bd4156876301b213b435a8b370b2e2dcc1d0816d02d2296409986c30786))) (q (ReplayFast.packedGroup 6 0x59c4658007047204d44af8457021201940b683e107be2b0c2608a5e82db09640088c450265019604f806507860f4c53041338266299a040c0070472299c0b48a8d0aca02020b4ca6700d20c4404f8c410392076420e4167805e297453183d314c105361d7872304c9050e24085688277168c3cc817110c500ee52f836904b200ec3404133903a1b4a07fcaa70cb5021e65d85d9152211b2008c13302ce004400a813314ce159452e85df132e2bb45118a1d000203fc1ef8a631076050c1f6814d0316298440388df0ec622ec0b4884d010e0b6c55e8a0b087e1f1c09d856115f621ac09885850b16099412f8b5d095227ac1db416985be005c0088015151d059e0178a66829b004400a8a670aca177c531814307da2a4452d414394ce0c3c46f8011002a299c2b286b507be20ec53180450bbe265c00082db1416298440381430022005453385650bbe265c16d8a0b11be201c0a68011002a299c2b285df132e0f7c41d86b505b6282c531800102fe10f452d84530e22294c478414d881221bc36f414382760da41658143087a10fc3b18afb15f230820a1c80711be296c38881ed14a623c444184a9028618142fb8b1282871c4427a84790c0104ee5058a6710de222458940ff8266299c00880150aca29742ef8997002e000452f8a61116e201c0c08a63002200540998a670aca29742ef822914c2297c45b8997144628743a580ff0316050c09d8a0b0e4a168c2b889830b560c6405c83ae827704cc008801514ce159452e8a1d1446177c4cb8a5f045203fc0c581430b562974018816d029a28745118a6114be1d2c1f68807116e2bb436886c502d2059c2c2813b10fa260c05c416781fe298452f83ed100e00040c78a6114be1d2c11783ed100e265c2c7867511da242c0b387cf120a25e43348b0f07ed063e0b485850b16195412f865713d6098c1d782650eb60c8a0a6ca61100e265c0a68a5f0e9622dc4c183190b9602e42fc88991545060646f878107860b6c5058a630e961c6c0bf8399087a230c52d8711117a03bc2c181ed14a606944f7829e82ff004400a8a670aca005c1e18781100e177c4cb876302eb0b6c5058afb0b0a12aa0a1ca670e1a0c3c530874b045e201c55e857107ee050c4bc89550fda09e20b6ca61100e21bc2cc4169932e2bec304875b122103fe5308a5f07da22dc4cb800114b62c0c50487110b1e16d423180ff0372294a0b3c0ff0d16294a099ca2514b904b625a85870b1a112a095c997079104a625b8320824f265c5f9412580160662091c80b0765048672a896100c6170208aca63062a0ae449e410194c61f3c18a83030b8103f63988397132a2dca079c4d1025903c62998537134503ae3e780d9922209942c285a68187176c3e18542817b22dc26740b98c26044c1cf40b594c61d2c4c18ac3110e15d412f838f09ba2f4a056ca5f14c6260c56188870aea0a32054ca5f039e1ea424340a78dde0cfa04eca5b087a2b22047c33906fe023a04ac99709fd024643583af10aa215c3dc849881170e1421d83bc80f701ec04e80a714e101ce5fb896316ca1832033c45700ce0f3c2af4007800e002a030c0cb1906185c281405194c222dc0284057944a2972028ca6314be1d2c62f40498f0e1d2c447403d8936119a003c00714b900be52e803d01a227fc532802f072e002c531806300ae1be42d5847b05ba01241898165061e29840cc89d902521c442d284f30972296446888bb10de0e0c1a88b13016a1b0a024ca6514ba00bc00580570b5600f406886f908f60e5c53180490b561be40688a65072e298c03183ef11f6298440589d902520c545b188d1117630b2024c19913b61c442d28a5914b6062c5308425157a1d4427980610b9d00f652e8a65005e0e5c2d5800b1bc2298c0318cfb06ee32ec163805718e2276c3df8617086e1a245e38a611b9e1a0c0248c83033213ec2d280db062a1da409f803d062601443bc8a5b14121c442388ad880a3298418a83af1c86002c3418dcf19f629745318531197612e4149877700c236143a08e030a961ccc4718a87088a0a5419d827d02f6119452b8de50bf611b419e8b1f18d500f65328a5d001600bc02b8a6114c60e5c02481990b4a018c18a86f913b616ac16d8b77141610f452d833d007a08242b584b909ce0d5c0f08a58809329941568a5d001600bc02b8a610d06373c67d837719760b1c3df8689178e31c41cb85ab1bc2298c03183ef02ca1ec401588fb1c860c5416d855d141610f409f8a5b199e00f452c80f11c062dd416287330091012e0d881e680930acc6c28dad056100f652e86f914c6146c028805d113e082a017c00b14c600f4479804b033229941568a5d005e29644ed838307be0f8c03980490b56002c0cc8a590706299453189db14c206ec52d8285144a2bbc3298651031a22ec30e880b00e60ab42cb83e307be035406788f301a227fc04582b5012a1fc42ef83cb07ce02440008bdb09161294421889b032a29e41ae8acf105a100c1ad81e7010616440b38861162e25fc4348bde81230ab44cc86248117298453181230ac61bc437e86b7098a2634092404996ea0d3402488d506ba16ac3f885df0796069c1f383f101522b3c0c58a5d0df22974068800b08f6048c16e82b5038e100c213835b14e2030c11a81a2805f002c531803d14ba034467d83771976) (q (ReplayFast.packedGroup 6 0x299c52f823d00f62974530802b11be2ccc187834b069220843b184d30126299c5998a5f09a608f453088df06220c3c1a484b514b6062c02d873109fe2dec1f980810786168408c8a5904b6012c11187c680b7299c52f8b33012a299c53086831b9e37840018c710582001c65d82c705d612d46368a5d005633ec5e38589027e36646c28b4b14b600dc6688a630a6239547218a5f11be0d2c4108097132e296c0c5876314c608f45308b330be202342748a0b00b6020c226886f075e1f3c18a818515a605ac3d58b06812f2fdc47181cb1bca2e144878b1b111a3014065409589fe2c1c5d98a5881270254133878b156a0f0c5838a8b02560fcc3a184ad0122024c52d409594be299c12f826d07862ecc52c409397e62824096409194b22dec5a0404b94ce296c0c5804b0e49020652f816f0f9101ee5308789042a298a032ca6110d617a2022c4f714c1010612583970082005413a8a8d035205e2020c24f156a15542c0841a8073184c3078ad880670384508401f8a36297200eca611b9e1a0c1b1400394ba000652c8a61012601042d18065000200742d58002803b059c53380310472296c0c5801d02ce00c452d818b06220d1411c809b124a008c5f58c5502ba1034506401d87862c1c0c3841e803304f401c80c71249000e0498a670002007427a80030e22059c018834500320c3c1a4806514c6319c02085a30136020c00f858f095a14e41558b0709f9007e02c803301a60f0c5838ab501ca09b4084841f066214942a3807a80030194531804102ce024c533809b01020074041800318820004398839707420e8c2b286ab124a12b44ca85ab003e265425689e714ce20fc5058b7311be22244ea87630b321f743fe80110fb5007e6088a5a80232a74048400182ce024c533801d0106026c6208a630082168c55e842107f215ac52d80110126299c0b3819700ca026c0008ab50d562494256809505f9004600884f50b6900460018a5b0e22024c533816700ca298c633801114b602fc05b804514c5004651983c1112e22ac008801f0bbe2b4c3128267132e21fc062852280cb010453181670b46024c533809b003a020c2d7813d165e310441c856500020044210856b14b62adc39a851f008b1f5c1f5404194c601940b38041112e22ac63380ac8083059c00e80830102024c5338065112e22ac008804118ce026c1ef8597012e212406483a7132a1d8c07e8175165e0f2a020cc6700ee08e404d8a5f18aa0f7c1b480450b2e2b741658849008209c404b82cd132a3062064c17d1882135204bc92b106d01960b38c670126299c11c809b0102019428d85d080cb297c62a8369012e038c072839d0a3603240b3809314ce08f41cb817d0ce20192064c03104720324548889514b601dc0c585948193237c524409782ce297c0cd804500a1024e530802d14c502064038a6080a307cc060401d803a299c40e89ff0ed500760288a09003901961b882da80b304f4051892480a300745058a5b02ce296402c892b0192014459783c302ce2964018892b15d20e0c142818b189a08e40848103185e168c5318799056a151c0e6870503a203da02cca5902ce296c62688df00b22ba4531813d0072025c3b18995089a03f45f58a61075e297c57c83df06d20b2a02cc01d010200745058059165e019202cc01d14b6062c04a878114c2237c5058c4d13fe1d8c28c844d0e4a1f94531886f0b4610c42fe89830126064c02c408194be0f7c04083ca80a3059c4958ae914c20b6c0288c2281ef07544d240c982ce296c4958ae90136062c11c8a5f07be0da4022883701020b2c56e810505cd02065058b2f13fe0b6a032ca6111be019416d406f8df20802032ca250a361dea028c16706d2297c29081f9144a201c5318bb113b21a7c43585df132e01441208409025e19e2028c1670a4228940688aef11e617f432984810bbe16d415c8332803b2984403876a80330f7411d400394c6006452d800314ce007444f805100ca007c4558897114a059c52c8a6714121d8c5308c6700de15940348a3080df299c09a850b14121ad455e8ad309fe309c4cb87630b0e2bea032c13507862c1c0b28b8709fe1644093405182ce29b452c401f80222ad200ec01d1036207c00c814514b500760018a670a3600742a08a5f0ace15044608a5e803b00645488a5a8007032452c8a5f07be059c1b4804518aa08e409a809b15ba05cc0b18a6316d2000a00cca63003206340c586d88033298c09a80650a16007400c8a6302ce298401680030b4602045368a58803b298c530802d003e059c531801d0b3a04d43b188df14c2201c0288a6302ce0074037816714da2962037cae914b10146528822913762b4c35a87db0dc6297c02884ad01f605fc3eb87af11b101963b1816714ce1b6440e85ad0ca2194c24089fb0bca066a001c16714c2319c403810b08ae1d8c46f813515860f845a98ad3109e0fd4398872912b61ddc1d780030d3609843c08c54805b1ecc51285ad17b5007e0b38a630b462da40408a6d14b100765338b69026500660b38007047204d400c801d003e257c01684570212298c2d18065026610a42138a6118ce2b0c1f0884f15a6298c0b38c6702661d8c13788df0e620e8439488510f9e05b40b3806f04720da402280c101f203dc1f4416d92661a6a099ca67144a04ca032c5a307ea) (ReplayFast.packedGroup 6 0xee0178a5d14b2026c38881a1005a297c1eb83db0e8a31cc5cd8411070a00ec5cc4051813631cc473828e8077005c53188f3007500d601a8a58807716444f8403594c6005c4798035020616444f84035806a00bc02083c300b20bfc2568995007500d6016802f14c2202c5318a5d11262dd432e8745004a23544738a5f14721afc1418c7700690106530802d005e0e841d184130a42067c52f403b805e00c4016803b005e08e40c5809b14c6298463389d9101600b44798b910e2e31bc1b78ad300ee071201dca5f06d205743a24033976e0eba016ca5d14c600b453040318622062200cc0310015005e5308a5d002e298c2d589d9101600bc00c8a5918ae2d5452f88d500ca2ec452f8a5d0df22bac19f401994c2298c0168a5c802f005c09280190136296200cca590066005c092801906fe0d7c1a84019802e049400c852d14c2298c4ec803b03ea07bc220880b002e0494020803b0032110400b8125072e04e401e823d0ce22b3a020ca390ac2297c4268369047a0b4201eca6314c2202c52f86271306048c5d88931011100ee5308a6313b200644058017024a00ec2938bce8077298452e80190076090431389c28077005c530886f10d6244409282ff14c6006452e85ab1016062c0198a5f0e8a102c15486f90a4e14a42968c0b0bad006652e80410032005c0928a6105fe00cc4da89ad13521104405818b072e298c01e823d001a1d14338867717362bdc2058acf15be149402580510076157c41882f680a319dc2d5825100ca244416b83e115a6017c12c8027175621340788560807b298402089a9136a298c4dc8a5f0912189c3a58983048a06bc2be803d002e049453089ad10160dbc47388830952143201ec123007a121a01dca610316297421e839707c22b4c02f82590076009c5d5827f0516043c0868271022e027448f8b3d15b1012e531898308c1006600b812505fe29840198017024a0a1c52f8a630e96276411c839b0882202c0c5843d072e012c1bf801908461e9421485df069e0f946258ac10f522b3c124826900ee07340aa815b0795012e405818b0cba102c59783cb06a20dbc1ec83dd06be01dc5a240198472298440583c30682006415a81fa808329742d580410912012c37c86e08097297412084808083010408e8591002e29742d5844114c2202c0198125072e297c11e8c7307a22e6c4738267009626c4240875d10b60e04477808316ae19c40eb404b94ba16ac37c86e08083005c52e85ab0882062c0198125087a0e5c020804b14ba16ac244824109021be4370404b94be08f45cd8671159d010652e891f05ea079a019ca6114ba298c249806e802f005c5308a5d005a298a00bc02f00822bdc00b874514b1005e020802f15ee19744738a63072e00cc139876514c2199440583ef14be1d2c47d86bf05ee018c5138017126e24d44a7846714b20b8424d80a8808301040a0850a808300bc428804100d20c442bf8a588083051c285400d805e0034009809f07a100ce531884d023e0fbc21e839714c227640318a5d005a00bc52c803314c6298452e802f005a21341f78397144e25741dd8085057e1d1459983d48067297c3a28bb315ee2ccc18883c300ce168200bca6300c62e9a00ac03314b1001e533804b000e296c5318a5d0006237c5308807002a001c02d8a5f002e2ecc52c401794ce296c5748a58802b0b6c3d887c7087e22241f0886b0b56276c2f74007800e2a44531400794ce0e5c1f78a6311f629840038a63000629742d580f500f5001e533804b14c60e5c16d843d14b6282c0018a5d0b56007c3248a5901360234533804b072e0b6c21e8a5b14ba296402d8a5f06d2026c1ac837f1b9e03b45318003002a005c13a82a700a2001c5338a5d0d063784025839705b610f452d8a0b0c9217c46e780030056366402d8d85197603b452f8275054e005c00a8a5906d2026c1ac837f18fe1db409f8bb314c610e421985ab047a007c55c8e430116086c3d88671057a29d44e5823715ba030437c805d092e2c7c020811b11560a8a028cabd1c86297c6c28c7f14ce001c1cb82db087a296c50586490be200ac6cc876d0d06378409f8cbb100e29645d9808b043610e42198397047a1ec433882bd14ea272c11b8050811b093c1358c4101061be437b8707115a22ac2b7848d04bd022e3418de114ce10f452d8a0b0c9217c46cc8cfb18e20b041638ccf12de2f1c5a58bf711c623341d48e63180a032c4468b1b121e2e146f281ca80f703bc06785ee80b71e040258a6714ba007c46f876314c617f403d8a61005622dc045818b14b6141c436805a8117298c3a589830ec60114040831512b615d439886d48103260c218862117a501ee4038a608097012c0468a6714ba298400f804b0ba21d8c51187811666000c23a88b700f600ac46f882114c608bc02d8a5b031601140458a0b0126298c3a58afd01022b0c2e285a30f9e107c39885c08127024c5318a5d14c200ac3988b07062a1f242568454812713fc0c887eb0fda1e8c2188ae5097d022e533801f14ba2084530802b00f6012c5998a63045e016c52d818b09a608f41a583490ed6020c52c86bd15d2096c5bd808b17d102365318a610f020caa040c5750b7a217202dc7630ba2288c50e878111be12d4504833d0a0e172412f876b10d2123445981491315012e533816514c6)))) (q (q (ReplayFast.packedGroup 6 0x1be037833a810b065c1e14083862615b200fc08306d2007c5aa8a5881071c440a5407f9c86017203dc0ab001501be150800904f9000600480008037002400d4069801205a2003c009000d019e004809080bb00240e5405b80120ac202bc009052901460048602809700242f6404980121072020c0090bb900f600481b680770024593403380121082016c00915190076004841e80230024215400194ce006c0088a5906d2297400087450b2e2abc04c401b80360074003874514b1007652e85ab0036005c00e8ad10856168c5308a5b0e22298c3b1806316020874190401d94ce005c63882c118a20044055801b1c86298c11e8cbb1b0a33ec72a8a9114b6334401b888d163600741d083a301fa0a5c52c83851b32243c53185311bc231c416082c718a21a245e3855d1c8629846e783530d0604fc0e58de503fa301410c401d9b0a366467d8c71058231445488cd1111a296c01b8b1b121e14c44ca87631caa37841638689178e1574641841914c2373c505868300fe0df457d813f1c06238c2c28807039623bc263401b9c86298c5338a610d06005c6f08dcf062631c400880ab1976361463f8d9919f62974298802d178e2d2c22d813f003a001c0b28e031caa1ccc3be8295067609f40bd8b5f150e238c5fb822700362c6c5488cd1111a3014065401d9b3231c40168bc71696390c53086831bc2373c00e834311c6089c6028060803b16ac30b8c831b3231c40168bc714c614c47218de11b9e298400e89950b56320c3b18a630d0637846388a67019e03bc07a81f712b615d410880fd0b0a0c6406c8a5b19a22c5452c8c0503ce0a641be845f00c2020c4718b59008611dc17d83551caa04841da88fa803b3014030803306a6007201aca6b026e1e0a019c9951412190a00eca610d06373c6cc8a6714b230145fd846d08ee0bec6f2844503960a5472a833b013a09f4180817b0c9a0074232402d85820b1c12b8688804b168c52e801f14c2298c40388b70ba204ec0328a1d1446029c0f4401194ce009400b80110b4629742d589950ec61434254802d14b2026c00b850d095a2974000891b0b2e0f42016c02d0f021f943d1879d0f4229842b8803314c500b600b828314b2143425485a30e8a29841898a630e961e6c4c18ac3016a221c2ba879f0a5500960128a67072e26541d083a310a2298c3988369141610340cf8359003e239c2448a59172212a42a4402594ce0e5c4ca83a10746298c3988a5d002e03f43b1850d0952009418984e914c227d450283af061a1134132894f029e056402289e704a61e44463898a804b067c20e8409189a04ea008c41f0836005c4ca8a6714c20c4c5058a5d0b5600443b1850d10ca12a41d7858515f6298a00bc57b0ced004653083131416297421e816514b62bd410888bc80130024532400d9bc21a0c5dd400994b2002400b8a5d00562982004ca5d001a002452f824100761d4c102400d94c200bc0048a5f0a42090401d801114b6202c04d8a5d002e003400b8b330a150036284800d070e00f2006ca5f14c61d2c4ec8a031306189c498825f085e125445e85750356307a004c03b14c200bc016809b002e2ecc33b800d0e8a15945998035101629740088a5b1406034401284af05ee04ac3d685c910da21a418e83650cfa002423d888114c500ee530801114b62c7c52e403581362ecc0f283d0805b015c0088a5b14ba191c00f87110dc9005e5318a6114ba004452d87110c8e276423f899111e603440ac82090b1e16ac388899504222bd422e831b0b860eaa008ca59007601043d88a61005a00bc5318017006a26044c18a5f18ae004201ace43009200d45308a6313b223cc10e8a5d0b56202c016802f07062a545aa88930e2e297c46a85e30d4a105c3a582f91656012c5d88a9d047e03fa024ca610d063784641803518e20b04628861f0c2e373c531802d1c0600bc00b853119f639546cc82ff152232ec0f1829b055e11b45e3858901ba11dc25088e31bca1ccc5438a570efa16da008c8f3132a0d944aa8b730ec627fc52e85ab0136202c00888f3132a0d944aa8a5d18ee202c1b485e314be2a7402e401186a2239c12686bf05ee23bc008403b94b2298c52e8017006a00ec63b85ab132a298447980d1009200bc04d8a5d007616ac00b899507c22984405802d14c623cc6398745062a239c20b841100a21afc4f8866d15c5012652f86cd00ba1224240825f13fe07fc5ed857d00b500ee01d83e1005a00bc52c809b00922ecc1e8404994c200b453188f31016012417b886b13fe1d8c47786bf14ba00ac01289d914be1d2c0338af716ea235435284870262126c24a85c9048a050c132406794c2298c52f874b005e005c47980490d7e020c3b189ff0062096c40589950f0e0c742e680470b221a14217851d01510126017802d14c6026c0188a6111ce19dc32e835114be2bdc46a8048807726540d08a6114c623cc01d859d08ae012c52f806714b100ee1368a6314c2202c016802f002e29742d58069006a29742d5826d14c629844ec880b002e23cc068803b0d9a122412f89ff03fe137402d8bda80d30c64571805d14be014452c406794c2202c016802f002e298c479809b0e8a096c639841111ce1d8c18e85c71389017652e85ab13b2202c47980d10d9a1224240825f0dca26b45e58321129e135a02dc6b9067d) (q (ReplayFast.packedGroup 6 0x14f41458be7021e0434036891f0252079c52c400d801200a401780a3000e10ec0c583e7078e00cc1a480668017297400485af0006298445b861d100e298c3a58983045e218c03287e1158621a419f85750df61bbc572852f075d00260058009001a0e8c00383a1005e000c2d98a5f132a296404a865d01420162006ca61000e062c53180230012001c01280090e62298408a8a5d0b56002c003818b074600bc1d08851000a099c026853d006a168c01b8a6314c21d2c4c180bd110e0e3c006403794be0dec52c4035800e001400483a3005e0e84428804d0a7a1cc45308115011629742d5800b0316298c1cb80490552282c01a837b14b100d652f874b130602f40ff8ac30b8208b40c1810113ce255401a88071126296201aca61075e025c2b188e702c2057c32e825307fd009604a8a588047000452f874b13061a32006c50f00ee1f8405b83ae8017001c0c58009005e2c1c0058a5f00020dec52c400b801210142068b07000e062c0178a63072e1cc4530800514ba0214548899514c6002c52c80230cb214f413781e70b2216ac53d89830201002653086831b9e37840038cfb0012366400580851976320c0c582d30002297c6c18c0510a61a245e3866f11c600340128e02801b29843418dcf1bc233ec65d80851906188c24286630eda04fc6028853000e297454383750096020c01a800d170a243c0558a6314c22c7c5048711132a1e6c54880a70b6a1de44768292806b298c298844f00ae05ec72184648037297c3a588d5019a03540898034801313fc1fa8cfb180a01040048043000600646388cbb00c1002652c8383005e026c003804f09fe0fc41f38005003632ec004801911262d54598836d007d006e53184ff005e0fc41f3800714b20e0c04d801b047a0b8c033401b89fe0fd452e8de11b9e298434183cb0a22320c60281d310a633ec21b8689178e00dc2d5802f14b2026c1c1809315a6297c3a58099007a023400d4043805e001c02780050a7a00240208a590706026c1f883e711262d54598836d14e2019c4e580e9046e0924029826904c20f0c03a80710e3101060c58006807f29c403380e900a6098408383c2807b00bc0038005001229641c1809b09fe0fc41f383cb05c6035c033839d01c61c140528a1300f22aec05d854c806f0f7c6c18903006d00e634183070ed204fc72186831c061ccc04e8a8711c6152c6c18c5714b100de2a5805511c600da003ca5b1412001a01bc0af150e0dd404e400794b6001c01b8a6114ba2964017809b0706024c2d5858f0e2200e401b800714ba16ac52d871108e100e601c831a806f2984003802b14b9001e5308a5d14b61c440178085132a001c000818d0b561d8c52d8a09002e010c52c88ed11e222cc32480830e89001e530808514b6297452f800714c500160028a62806b297c3a582a5067e244424d80b90df61bbc261871510060c1440289e110da1a7a010c5ab0de60cfa002c021010a297401a802f0042001454a8a58806b00040c6818b14b62a4438885ab08f900862d88a60803701f403d4007932a2c0c0884005805e001c52e85ab14c2001401e8c0514ba00140018a591b9e298c5e28e43003233ec65d8c7105820b1c6288689178e10dc30b8c831bc22984403803f17f601843b4813f00361c44010846d1caa021c03988e300ba37942fd8d85116e276c1978220803700dc001802f14ba00144ca834b006a298c0c5801b0b56298457180c3064100f652d8711025100de01a802f0006062c00d8bcd14b100d6530802594be298c3a58983116e201c52e88df0ec626540568781036608bc02289e70102136c3f58a428043298c5e2802114c21a0c6e78e430316378467d8085190600d401283ed0152366400580011976360c1698c6d178e19bc4718040804b062c0428035023a01446418cd100420e5c53086831b9e00ec2148441006e00bc04d8de119f629742dc84ff0bbe00a46388c050c2e0b045fd885303a618fc10782af135e0cdc3b4813f077200941c1803c808333ec33984850eda04fc1a1877d00ba015c6f2817b170a2d7c4878a87015602bc059403d80ce0bc41724035808e02146418673072e00f465d82d318da33ec5e3836114b610f40c581e703de00ec214844100822b2401a8a610d0637846e7802f017e301442980ab0ed204fc012804f0a7a0a4456d808f06be0ce2012c6831bc2296c01d8e43031600043378a5f11c60d0c02d8e03015e009202dca5b031633ec00580011976360c055805a808f296c21e818b03ce07bc01d81ad036a00bc04d801114c202242148a63072e1de40208a5d07da2b04625800106be297c0608213119e011c59780f2817f0e5c2d440b781aa060c19f870912f902d60e18ab9039901562a58054816731c416086170dfd027672a8a631c8614c404e40ad94c6297c3c0874b015902c61d7860b09521fbc31c40af8006380a055ca5b19a20ec2054c3b51ca9029e2c2876312b6137c031891c813b1df404e408594c602142d88a60813b05dc02b4085805e001c52c802f17661d1454a8085000101be05980af0161002e17f800a80af01bc02b82ce813322dc0ce4097829a298203dc20d00f50256574802e8127150c2668a66800300040174031806200ba048c25d042d0236320807a8013062c0048b7a80fb01f403d408b83ba01ea044c3130ad9) (ReplayFast.packedGroup 4 0x1845fd853d0ed22f9c09f805f001a298c014853113ce021c007800318e2320c6028bfb19f6006465d8061005e296404d80070076297430e8a611b9e062c00280d701be004c52c802f000a001c04d80d7073a09c40738617100e006465d8cfb03be11b42fd8d851b06005c058843e80272a4432c400f844e3794471807e801b0f0c016400b99f6006465d800318e20b041638a5d14c200ac6288689178e10dc30b8c83100e1a0c6e78007005e3784002800b14be3614481813f1c8600340078015080a0d2c1a48a59180a013c048806117f614f42a588e30686004c504801f0cf61daa00ac00b14be00bc5e68a5880272964017823d000e062c65d800919f6079c236806b0bf60f0c17d8029013a19c4033400f801a002c52f802f08022f3452c400d803200bc003818b001200140068013001e0e8c02f802d003a2f9c1a5834903b2005429e400d8032001c005802f14be0da40048a5d14c200ac0c580030b5e0014011800b003200bc52f823d06d2002452e8a610056001c0c58003000a10ec21a8025005e002c52f823d001a002401480a3004e001c21d802f047a062c20683490e020f5c0334027979a2962012c3c302a200cc01681530742027c034828900de08dc13f82e880470074024873107420f14583821d004e0b2c5d582ed04fe))) (q (q (ReplayFast.packedGroup 3 0x3c0318003001a320c65d86231b9e2984004805f1bc233ec0178b2f078631c4133861705821f5c37f8aa1178e004c01c401591262962009c2c10dfe33ec52e8b1f0155003e00786f914b9003e001800714c2115c017800f00760cb452f8c5714b1003e0078009165e115c2d7859f000600bc52f8c5714b1003e0048cbb02ae33ec001800d19060b4c01788931806214c3448bc70c46373c5308de118e2018401c400d94ba00ac530400b81ea15d407540038032001c00585a30076395467d8cbb000631c416082c700122974530802b18a21a245e384370c2e320c3418dcf031600bc6f0800514b2301402780310706) (ReplayFast.packedGroup 2 0x168c4f68c74801729843a588d5001216bc52e802f0d3e01943f086a5075e008419f82b500161c2405a401194c2373c001800d1906004c63882c10c2e1bfc30f8cfb101a00bc4498c0317f6083c5e38de1000e022c65d818b01b6004401c4013800600240178b2f11262962007ca610116298c001802f002a)) (q (ReplayFast.packedGroup 1 0x1c0c5800114be298453189830e961a32001ca63002229840418013001e000c00680090b5e001c0028a5d005e29640278b55152a297c4c1801b0016) (ReplayFast.packedGroup 0 0xa5d14c629841e98a650006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x480008080000000a0006000000004000010085004000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480008080000000a0006000000004000010085004000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x480008080000000a0006000000004000010085004000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 74, 84, 86, 91, 100, 122, 157, 158, 173, 175, 207, 215, 231, 234] 0x480008080000000a0006000000004000010085004000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
