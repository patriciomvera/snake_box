import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e434859) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446684d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21bc3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c456831) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x2022043f879) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3184b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1d434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1e61cc31853) (leaf 0x125643274))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb6d66234)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21642b849) (leaf 0xced96242))) (.fork (.fork (leaf 0x105133) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c63857)) (.fork (leaf 0x1d21c434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be344678c7)) (.fork (leaf 0xd619431823) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3945a875)) (.fork (leaf 0x16a2644a893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021c437831) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19e3346588b)) (.fork (leaf 0xc21742681d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15226444809) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6989b)) (.fork (leaf 0xe21b43584d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x104147) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45582b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3344684d)) (.fork (leaf 0x1021842e851) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10613d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1be35c678c7)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0xc21742d855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x114a27)) (.fork (leaf 0x14622c41803) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646a899)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc7e881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbbd702de)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xc21642a849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da394668ad)) (.fork (leaf 0x1021f43d85d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61bc3686b) (leaf 0x132834))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc5388f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722644b889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c4684d)) (.fork (leaf 0xc217c2b81f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b634c6585b)) (.fork (leaf 0xda1ac2682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c457831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x102145) (leaf 0x5b036)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a631461883)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x120810))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ba3544a855)) (.fork (leaf 0xd219c32829) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19a3144684d)) (.fork (leaf 0xfe17c2781f) (leaf 0x128820))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14224446889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1de1bc35867) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de39c6786f)) (.fork (leaf 0x2022043c861) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0xf61ac3184b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10314b) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c234467891)) (.fork (leaf 0x1ca1d432845) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x110a1f)) (.fork (leaf 0x1c629c51883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da39471865)) (.fork (leaf 0xf21d439865) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb8d6a236)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1b21642b849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x102a03) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d21a432849) (leaf 0x106605262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0xd619c31843) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb0d5a2b2)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1742681d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13623445883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6985b)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc54831) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635469893)) (.fork (leaf 0x1ce19c31847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x87)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce38c63867)) (.fork (leaf 0xee1cc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334628c3)) (.fork (leaf 0xb215c2a849) (leaf 0x121892))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xce19431843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13625c49883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10416f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c678cb)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d236464889)) (.fork (leaf 0xba16c2681d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x18628c41803) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1101d9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0xba15422815) (leaf 0xbdd742e6)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e31c61847)) (.fork (leaf 0x1b61742d853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3345686d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac3184b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc4782f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1b434865) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722844c889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb4d62234)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da374688cd)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1942682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c456891) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x73066)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x106a0b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ae15c29817) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e42c839) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12223c46889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xde1ac3384f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762d459893) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1101c7)) (.fork (leaf 0x1b616c2984b) (leaf 0x124818))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x2022043e879) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646b859)) (.fork (leaf 0xf61bc3582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ca1a432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x14e29451883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d2394718c5)) (.fork (leaf 0x1e61cc29833) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb7d68236)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa33462845)) (.fork (leaf 0x1b21842c857) (leaf 0x122814))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d239464869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21a432829) (leaf 0x105e04262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee15c1b817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3446788f)) (.fork (leaf 0xe619431823) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021c434831) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1742a81d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1922a444809) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c4578a9) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xca15426845) (leaf 0x85)) (.fork (leaf 0x1ca2d452825) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa212423809) (leaf 0x19222424809)) (.fork (leaf 0x1762bc5588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd619c32863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12e25449883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1a233c668cb)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b234464889)) (.fork (leaf 0xba16c2a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c234466851)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc70881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1d432855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbcd722e2)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b21642a849) (leaf 0x123816))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1b43582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2c45788f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea19431825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1722644a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11a804)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a23346288d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2444688b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c4568a9) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x105145) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc4581300)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c631c61883)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x104131) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x18620c21803)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da3746684d)) (.fork (leaf 0x1021842f851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a224446889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba354668c5)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232463889)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc678af)) (.fork (leaf 0x20220438841) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23646a8c9)) (.fork (leaf 0xd618c2582b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467891)) (.fork (leaf 0x1ca19422825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239452865)) (.fork (leaf 0xfa1d439865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb9d6c236)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19e324638c3)) (.fork (leaf 0x1b21e42c857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10617b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c4b857)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x107607262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xda19416825)) (.fork (leaf 0x1622bc5588f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1c61ac33863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x114197) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61ec3a873) (leaf 0x139842))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32c6288d)) (.fork (leaf 0x10615d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15623c45883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c457891) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1dc33857) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc2d7e23c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xb215c2a819) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0xe21a432849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2b44682d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac32863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16626c49883) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021c437869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e334658c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15224444809) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc39837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11d88a)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10f1ed)) (.fork (leaf 0x1021fc3783f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61b43582b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2fc578ab) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ca1b434865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb5d64234)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e2444788b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e22c456891) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1722c454889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021e43a859) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc658523e)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e434839) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235462895)) (.fork (leaf 0xe21a433865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a23344684d)) (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1bc35867) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc678af)) (.fork (leaf 0x2022043f841) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c64859)) (.fork (leaf 0xf61bc3584b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219422825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1131e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11b806)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21642b819) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f23a472869)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21a432849) (leaf 0x105603262))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1c61ac32863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021c434851) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6334658c3)) (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19226444809) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6589b)) (.fork (leaf 0xe21b43582d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5)) (.fork (leaf 0x16a2b452825) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21dc2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19a324628c3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x15222414809)) (.fork (leaf 0x1762bc558a3) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021842c821) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de39c678c7)) (leaf 0x17a2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0xc21742d81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023c4768e9)) (.fork (leaf 0x18622c41803) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1f23646a859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233464851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21d432855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbc5712e0)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21642a849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1da3946686d)) (.fork (leaf 0x1021f43d83d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde1b43584b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5382f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22644b889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb355f2bc)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba344668c5)) (.fork (leaf 0xc217c2781f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2444688b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822c4568a9) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x103145) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee39c53867)) (.fork (leaf 0xee19c2b837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c631461883)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x120890))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21a433865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x14620c11803)) (.fork (leaf 0x15e2b45582b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3746688d)) (.fork (leaf 0x1021842f85d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16224446889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232463889)) (.fork (leaf 0x1b616c2581b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de39c5786f)) (.fork (leaf 0x2022043c841) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23646a859)) (.fork (leaf 0xf61ac3182b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10c14b) (leaf 0xde19c27847)) (.fork (leaf 0x1de2fc5788f) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c234467851)) (.fork (leaf 0x1ca1d432825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1662ac51883) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21d439855) (leaf 0x13b846))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb956b236)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10f1c5)) (.fork (leaf 0xf21642b819) (leaf 0xd159b244))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x104a07) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21a432829) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x2023846c8d1)) (.fork (leaf 0xf61d439853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b633c6584b)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13623c45883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1da1b435865) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce38c53867)) (.fork (leaf 0xee1cc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e88c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21642b855) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf61cc3583b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3646b897)) (.fork (leaf 0x1d21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2b45288d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xce19431823) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021c43786d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1742d81d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3d479873)) (.fork (leaf 0x13224444809) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1622bc568a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1a233448851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e478881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39857) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11d80a)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b61742d84b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61b43584b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2c45782f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1a432825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639471863)) (.fork (leaf 0x1e61ec39853) (leaf 0x13a844))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb5563234)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xe21bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1822c456831) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e636c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e43a869) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x11f88e)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18e31461883)) (.fork (leaf 0x1ae17c2b847) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ba35462895)) (.fork (leaf 0xd219c32849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ba3346284d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac3382f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1b61ec2d853) (leaf 0x124898))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de39c678af)) (.fork (leaf 0x2022043e841) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac2582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10114b) (leaf 0xea1942a845)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1a432825) (leaf 0x12c828))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c629451883) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239471865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xb8569236)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca33462845)) (.fork (leaf 0xf21642b849) (leaf 0x122894))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1d239454869)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d21e434865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3446784f)) (.fork (leaf 0xe61ac33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ee3cc738e3)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12689c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x11e23445883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c6989b)) (.fork (leaf 0xda1ac3284d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c71867)) (.fork (leaf 0xee1cc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc157b2f4)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21642b855) (leaf 0x121812))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc5582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe619c32863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13625449883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x10116f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ba36c668cb)) (leaf 0x1722d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1d234464889)) (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d432855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbd5732e4)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x123896))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61b435863) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2fc588af) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca19431825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0xee1cc31833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb4561234)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xfe17c2d857) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1622b454831) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x72064)) (.fork (leaf 0x1622a452889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc4d82302)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a632c61883)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xca58d240))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x101147) (leaf 0x12222408809)) (.fork (leaf 0x1762b45588b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021842e859) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a228448889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1da394668c5)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235464859)) (.fork (leaf 0xf61ac2582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e234467851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d439855) (leaf 0x128649276))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba56d236)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b21642b819) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021f43d875) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c63897)) (.fork (leaf 0x102169) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x15a29416825)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe619c31823) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13225c4a889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1cc29833) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb255d2b8)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3346584d)) (.fork (leaf 0xc217c2d81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc71873)) (.fork (leaf 0x15626c45883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1b43582d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc48831) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1bc33847) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x5a034)) (.fork (leaf 0x1ce2bc53827) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfe1dc33837) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc357f23c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b21642b855) (leaf 0xce595242))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0xe21a432829) (leaf 0x131832))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619431843) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021c437851) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b633c668cb)) (.fork (leaf 0xc21742a81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19224444809) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21b435865) (leaf 0x110619430))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc56891) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21dc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea15422815) (leaf 0xbf57723a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1b617c2d853) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61bc35863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c66891)) (.fork (leaf 0xea1a432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e639c718a3)) (.fork (leaf 0xe618c29833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb6565234)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1da3446688d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21bc3582f) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622b448831) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e636c69853)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22c454889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43a839) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc6d8623e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d1c1f642ed8eba1d8458242e9831e0ba2175cefd0a163bfa174c55f0a0615ec2d342df9e8a175c7a342d7916a2dcc45941919eaa06447ab42d590c623ec409881085a71e443c7817c859f22f45168896859b217c15b42cb95e6084c15d42c9917622f458242c790822be2162caed0e422e0438f42c3954e2ab458242c189aa2d1c26b42bf9aae091c6ac42bd915a2e54455427584ea2bca15dc27115e50ae627d8b4d09f90ade47989a1130d0ad647d817c85670644303427b84f62bca158c4950aad0abe196832702f50aae0c08261106222ca150c08315e90a6e57b84d109b201cc283817e845b0cd4116429780fa2bd214acaed0cf21d7c3944293830e1e2c36a86cc852305b427a428f883a10640bf428d8e0a089a145cab9151e28dc565428980122afc5228aab159d0a1e5458aa504c90a063d9826084db1fdc3fc8b0484d322bc5c988b284cb2a045d08a7c84c726f44df817c84c322fc45c818084bb2bcc30d821b034a09c2129c679117e2262119c4970b8d08be4ce89a3160908b6198817a844f1bb44df86cc844b046408d817e84470ec41d7817a84432bc411f8b350475087e1d283a302f508367bb8f86836f06dc6dc420b836e36da104c1b71b69081e0db8db2840b06dc6d84105820a334a101c10519a108060828cce83ff041466641fd820a332a0ccc199198907ee0cc8cc283df066466041ed833232fa0f5c199197906a60d48ca683d306a465241e78352328a0f1c1a9194107860d48c9e83bf070462741dd838231320edc1c1189507660e08c4883af06cc61641b9837230720eac1b9183506ee0dd8c0e838706ec60641af97fe070c0d78bf083a7070c5f641d195d2210a0e7cae51051073657182ec82a72b8c0a941cb92fe2e644c141c98136120c08541c791e626844be41c58eb61b6c39341bd9b9621046e641b79b5a00046d741b599521b8c655402d821600b408841b180fa01e20d4cc9b030e32720ccccb9197605be3778af102de2be20cbccd519ae06563858aec820b331c0c58cc88017002c63b8c868017071408281c118a206fc62181bd186606e46118199032e06a40d881b5032a002c7c28f831765002e0058bc0832b06545e741b5836a2f620d8c1b117cd06a60d48bf6832f065c6034199836e3052082c1c1037e06cc0dc81bb18c631946298c55189e30fc6208c35185e30746078105035e06645f78bf117d62f7c0838bdc820b2ffc0828bf8838b319c63a41c383862f6c0c18bdc838706645ef41c1988a062462341bf836606f461841b3837e07040d981af033230046018bfb17de2fc45f58bdf02062f720e0c1bb182106fe0dc8c1e837b06f40dd81b7182506f60dc8c20837730240018c0a8373305c0c28c18836f065c0d98c04832f06a40cb8bf4835306c40d48be4836306d40d88bd6836b06d40db8f831f022ec20dbc00b177d06d60ca8bcc8367065c0d78bf2832f06a40cb8be2835306c40d48bd4836306c40d98f811efe2eba0d9c00b177906c60ca8bca835f065c0cc8be0832f06a40cb8bd2835306a40d78f7f1efa2eb20d7c00b177506a60ca8bc88333065c5e8819903523dec7bc8ba88353002c5db4199832a2f120cbc19703323df47bd8baa8333002c5dc4197978e06565738bc280172b8c5da400980122dbc005419380122db4005419180122dac005418f80122da4005418d80122d74005400780122d140054005800a2c54003418b800a2c4c0034189800a2c440034003800a2c3c003400180022c34001418780022c2c001418580022c24001418380022c1c001418195d22b94580417f95ce2b8c57f417d95ca2ba457e417b95c62b9c57d417980162b5c004417780162b54004417580162b4c004417380162b440044171959a002a0afc9a70015056e42b800682a3214c003414f909a001a0a5c847000d05264068002828b20240014141900e000a09fc701000d04f637d800682771bdc00341398d92000a09bc6c7000504d6362800282671ad4003412d8d2e000a093c68b000d048e3378002821319ac00141078cd2000a081c667000504060038665000903fe0038663000903b6003866100090396003865f0009037e003865d00090376003865b0009036e001865900010366001865700010356001865300010326001865100010316001864f00010306004864d001502c6004864b001502be31d8008815b18e400440ab8c060022054c59d0011029e2498008814b0c8c00240a3863e0012050c31b0009027e18c8004811b0c5c002408b862a0012044c3130009021e1668000810b0aec004407f8572002203dc2b3001101de0c1800480eb0604002407382fa0012038c17b000901be0bb800480d705d4002406982e20012033c1410001019609f800080c704ec0004061826e000202fc13500010176058800480b702bc0024059815a001202bc0ab000901560548004808f028c002404581420012021c069000900fe033800480770194002403580c60012019c061000900c602f8004805f0174002402d80b60012015c059000900a601a8000804f00c40004025805a0002011c027000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x7fe1e48de083df0f146f741ed83da07bc0de8dd083df0f246ef41ed878a37b20dbc1b703da0fd46ce41ed879636aa0f1c20b03c60fd46cd41e3879636a20ecc20903b20fd46cc41d98796369a0eac20703aa0fd46cb41d5879636920e9c1d3040206ec65881ee83a7065c66e41c3838607fc0f681e3195d070e0cb8cda813b076404e83bd03aa070c0e983cc894712b457c84a3136a2bda273cf2707be3ca2272c9b90db21e2c23444d98002219c41b881087b32a4c57b8a9907b213621eecaf90bce0f721d9c0010765138e0c280b5012a01e210dca9304351266069820f053e18840d2827c85b7061404c807885a3000416d849905a1066e0c2807d073201e20a1c187033605a40a142d580020b520e2c1c515d9138654989b714f5089e0c38226851b061c14644df881e2d342084045808a016c20644db88262c8c20643138626044a160c2c115ed0c164df83048167062405944d789ea2be226ac7ab15dd134e3d78aee800f001c40244d18e522bb21f3c3e715e9133e0008810899b063c52a44c993a62bda261c9ff15f112fe4fc8af8897327d457c44b7832618d207ac0f515d512d63ef8af28513269414444b380020b42257c4d115ed12960c3814287cb0f9457a43e987d22bd21f5c3eb15e90fbe1f78af487db0fb457a449383161c0a248c18500f103be0778aea81f303e457540f181e22baa079c0f315d503de07b8aea891f060c01b4325800a0c92246c4d915ed122e26a8af68903134c57b447b89ae2bda23bc4ff15f111be27e8af888db13ec57c446b831e169a036c00300d911a60c386cc847308e4578423b84762bc211bc23715e108f611e8af088c3275c57b445d8e4a2bb222dc71f15d911563938aec88a71c84576445193b22bda226c193159510f63f28af288731e9c5774435939e2bda13bc27715e509e613c8af288671f9c5794009801218fa218c50d0a262c0a0f3caf714620dfc1b441db8cf62bb20ddc1e70376324c6458c8902422baa0ddc1db15d6319c63581bb18a602f462a442d853e09f219dce6d067639ba19ecaf30fbe2e143f140d1866e0cf40bd40cd81a203340bd442b92fa2e5c4c144298552013c08544279a121d8c6854425894205ea211c0090c2e18fa210c18310c21a04338441f8ab22d4c2ab43cd879a2ff216fc2df1e950fe616f8f4883b7076c64043bd877a30a204ec09d18710e16578809b055208d2173ce1d070a387a0e7caf515ee0b9c0a0814b039d0fd66c981bf1b210fce6b38d451a990fc670e88c11c3d0f8e57580f1164e03ba1f0c7ef0fbd0f7e524858915f10f7618484fe87b705b427e43d985ca2bd21ebcaf1047a08d427e804706ed0f5657a828f07a10f4e4cf897c87a32bd41c9845507dd0a9e0b58af0843b2a3c5458b0484372bdc54c8af505ca13420eec559169e15420ebcaf705c2141c26a41c195e2026c2f98234837f20041538af28367087410d817a83532bdc24e856709a1066627c8af8820b060c33840fd821e2c8c08a40d78836105c581400b87a20f4c0828199037232dc0d481dd03ae002c0d981bf0382325c64c8c6701fa314c6448c2501ae2baa07ecc2d18820f546298c8901fa30d21eacc4f187a31346308c7118ee320a0ebc1d718ba319c63741dd98ce07746388c85001632621e9c19719c10f466798ce283d3065c66f41b983d20f440ed8c850372077463943d1992a076c63b8c7e83b706e46338c6e837706bc62c41b9835e075c62f41af83b60f441e981b903760f340d743d3877a30aa1e8c09d18750f365fc868317f50f2e6cf80071b410f266ec80051bb50f166f3886b1bd10f0e75484871d4d0f061e08af71e3e28cc78e43c19e3a15ac78f42df85be3d1c1bf8f4485bf0b7c57b43bf9ece064c7b441df9ede00247b841dd83ae31840ef809d037e30fa0ebc1dd077e0ef40eb43bf813a30f21decc25184e0a8457541bd9b9a06f457c830b1b9508d611a8af087770ad40be886712f90ee657b849505350ed65778a930dc21e9a04ecc35013a30da1d9c303066e0b421d8caf7029e052c4e743af912e227433c814b03010eb657786e115de2a4c3fd87ac87571eb457743a78dc21eb21d1cefd0a423bfa1cfc8c903010e4677e85111dfd0e3e1c687b505910e363dc87bd04c108fe11f8af087171024046840e87031c8c576437f95422bba138caf3041e0694310829f04e10df60b5823486ef141c284817e818702fc061817a86e712cc258817a86db234c46d818086d7174424e85c686d3274457b43679dfa282c77f4365930a2ddc4c3435f8ab22d442a9435b95f20c0428384ff166613e21accaf102ca0d5e125823686ab267c4d28b0486a72b0c47e86bf12f90d366ab82511ab10d2e3bd878116090ad647e82b48693218c0be403980722baa19fcf4d0bee3d3a16fc2df15e90cee4a3894303010cb66878d24865320fc52382bc864f161c2a8427384e62bca191c52716050c8638686d70d990c7e2a88b610aa90bde2c282f6863b3cc40c78f3286372d041394319853e045218bce6d083e39ba18ac2a902290c4e590810e8623390472a430f9d6a063475b430d9ea20c320c8c1911eb50c360c88f5885df0bbc57a43058e0a1bb414942fb95562a9458242f993f62be217ac2e705e90bde24a855085eb209c57b413b95da1c8c09d872085e71e0c36642ef87d6)) (q (ReplayFast.packedGroup 6 0x2bb43ad86db038a2dc426846698abe2c0a318caf3053a18c2333c75b030119967838f0905d63ba477846639de23c0a330caf902c6142415c42b38ba60aca32fce4d0c77398473b41af98ce06ba106c1db01e103d631d8aee813b08340ed809c808b37f4708403381ea03c4022803302fd197677e8a271dfd196e07a803301e1196657a8081083a0bba217ce6d085e39ba32bcaf903322d2c23746559dba3bc2329c09b021519460e981fa8c9f2104209464d82260e2c112464b854609d2324c20f042205ea323c08f016519164578b911161190e6dd82f51b79182e16e817a8b273a5c2c98e988a0b14143054641850609fc581463f8d9e11a2314c53f0b1215047478543041218a231ecb71113518ee3708aec874f2bb414283a715dd18e6577828507561b6c576463788d205f209ec13d075518d67328e7a8c6739ec7474631833e0aea317c29f059518b61308181106222d2093c453024e1152315cb79070118a62a58ecf0c3a3b84313cef51e0d18762b183c3032213f40e9830d03f5182e2818b028c0f20c416b45818b022be2302c7050e1205f2301cd391a99180643982d68b03140c2c0846e870b2bc42f9816d0709034e06985ff853e042a1bfc37f15e904ce21c81330755114657b85b708a117f657b8aed0dc228d4230439f873e1eec3df85fc873f1edc3df87c10f760e7c58245fd919a06022fdc219042e16422fcc30b126210222f6c7ef0e0e1fa22d4c5d10b51179657a82e308320fba2f0c3df0b0a22aa2efc7150e2605f22eec4790176113a2edc70f0e1a05f22ebc6770209173e0c08261106622d2228caf708a2118440f86df03010546230815106d117364d889b302f9172640c84ce8b83067c57687ef032a10ca2d3c5670b4d16fe1bf85d114fd00fe01a803f01ed07d62f585f714f107c60f881f5051d16de5038a09030116c62518495094e2bdc2d7ca9314f516ae40c84d88107020c57543d595ea2bdc17284af091a01cc1ea423f95e208f4592823e8b530dfc53d45a78aa62ce42ad4425893e10922d2c2d90965168e10c821702f5168616e84b28b3f17442e3459d910e22341b4437f86fe175c57b459b807a06842474599895615da2c9c46715e916461a0834302f5163e4db89b902f9162e4db8835099d162673d8e7d062e39847218e4c8af32bcc38387ef08790a2e57c85050bbe11da0c9c99303261fe414540f995d603e458f80f28aef2be42f9857582d6135a2b9c08101e915c676c8ef28adf3b6477642079d923a7410345699ce63a1a27dc2051cc513e67248e6289ef392472e44f59c4638e20dec1bd1c1913ce6fc8e0c879737e470943c587960f12278cd5d1ae113be6ae8d7689d734d46a444e99a6a353a0fec1fd1a49065e0cb8d00895b33a468043f5832e33ea1f0cce919f50f261e084fb1ce90f0610284f91cbd081610284f71c9508160f684f51c7507b60ea83f51c4907560de83c91c1d06f60de81d503da08146e141bd837a37ea0eac3c103aa13cc6c443c1877e13c46b943bf877e13bc6af43bf855e13ac6a542af855e13a469b42af83fa12b469341fd83d607f468841eb832e07ac67e41b1830a004c10f81b0832f07840cb8cea817f067c57981a307c22bb201bc00f001a060c02882af006d01e60c280bf00fa084403c42f38e2626cc0c386ed0db20bca190c18713721e3c190431d959221120acc5f902b10bc63158598838718a417841558c5205520d7c1af18f6070c1e08c9083c306bc0f083bf18f90b7e18e82de879b0f3416f44ff863a13fa2b1c3cd09fd157677d8f0c8a9f3be4786454d9df63c2a2a5cef91e15151e7688ee68a873b4477245419d26082a29fce6b1d0114e67348e808a6f39ac73f45359cd239fa299ce411cad14be70c8e2e8a5b386c71745219c3638c228fc2011c0906de6be81b68a2735fc0db45119aaa35a2101cd2d1a81002e0058d1c835f080c0d78c5a8407315c63641df9ebe077a0fdcf5d03bd07a67af8f6283a73d747b141b983723412005c1b90016341a0ddc1d319d906e628881e9040607ec0dd81b9196914460e98cf08a1b074c67741df9ec2077a0c8cf5303210b7e7a182de89ff3d0416f43f99e7e0fe227ecf3d07f10c7678d831c879b3c6418e43c39e2a0f321decf110779082e752820a84133a8c104430f9d420c3c1e18eae861f0c3c75e44fb9cb613e672384f79c6e13d671083f59c160f260de8df68403372410041ff9b8e07fa0f7cdc503dd0f166e081ec837b08141e283c91b7e06f46e743c9879237721e2c3c51bd506de6c781b683c736340f141d99b1607621e5cd8703a908162798205079636141fa8d9487970f2c6d144f39ade13c66ad84ef9a8e13ae69984e99a4612b668681fd99f207ae0cb8ce683c3323c0e141978782065c0fe81eb195a32340f04197832e33621e0cc79077f315c634409d97d60272106cbe90139077e10681df077e3db20efc1df1ee9083610683c1077e3daa1e0c1df1ee50c7618e8f2f07823c9218ec31d1e710f361e68f2d07823c8a1e6c31d1e6d0ef61de8f2b07823c821dec31d1e69082e10583c31d65082e1878ec0841308241e18eb084130c3c75f4207840e0f0c7564207861e3aea100c201040e06f46eb420787923792100c3c51be507fe0ff8201037a3752100c3c91bc507fe1e28df083df07bc0ff81bd1ba5) (q (ReplayFast.packedGroup 6 0xc0c0402b8c362bcc56386090c2616b42dc85b50b7a1c44015803f15e61b040c386bf02fa1bdc031805f05aa1c0403d80c115de1e1c3698aec80f701ec2c780d70af616ac57c407b88f602a406b406395e62bb45778787029a15e201fc61b15e62b1c577871915d900ee41d84ce80672a4c542402f838e268443483ba80571c4404186190c362bcc56386090c2616b42dc85b50b7a16ec031802b06a20d3c1f2402b80c62bb437e802f051e1064435818715e60ff437b86c30d821afc380817d0386073414787010d7e1b0436184191462206431482c700f600fc01980f7005600ec37d846b098a0f920e6c1cd078e0bd438086bf0d821b0c01f865b01ee00ac01d86fb05d22be413184d8839b2bcc57684af00be2bbc3c3871b0af1070e0c3817d10d6005c0078af714622064314807b01ee076c44c83e5039a070c1a388a306890ff6576871915dd01ee4ca836511422272017c28f10d62bcc017886b15e601ec36081c680f723cc0c38af3038e1afc2c7817d0e3e15d4578402f95ee071c1fe83f70d861c0401783f707fa044c088802b00f603e2017c11301ae00bc02680310d060ba457c872393420ca238ec6c30e021c7211ec9b70e3d08e6578823d164208e234cc6990af11bf65778af30f0e1bf438d85788e43277c4ed4575907620f42ba8af88e3f218c2e4471d95d6010423180f68e332bcc3c387ef0679018e38c80630aad1c665798aed029a1c643c38aee8e3315e4577414d837e0532388c61b15e62b1c30486130b6a16f457687110e321c6c2bc8aee8e3706fc0a6c14d15e11c663c38aee8e232bbc57686fd051e2bcc3f78787030e15ac57587110abe2bdc54986e10e321b0435f867595ee05f42c786748e332bcc3c387ef06791c5e15a8a848e1705f4131883b10c6133a01fc6c3007d1bf60ae8af085ab1c2c147414d813608d2041c14d0a7a186c5798ac70c12184c2d685b90b7a2bcc5768693079e020c37e83b515ee157c16a8aed15de1c4457542d5876a0b541da8af7028e0a3a16ac4a50902029416a46f98df22bba38ac70708a91c4606b812f067a1b4e57986c301ae1b4c01580f9010a01ec57882170bd6026c11d46d381fa06fc2bc42d580de05fa0a6c3cf0106186c57985ad0b721bf4369861b15e62b1c2d685b90b6a16f40a6869315d9053657986fd079e020c57683b515ee12bc0a6843914ba0f3c16a8aec8da72bb434983b515ee12bc24681470da51c2e0ae8af08e0726bc5578a848e03046c57542d581060ed42578af7029a134c02f8aef0006061c579833d0af21b0435f869902fa1acc41682d48dff1fbc57646fd8f0e2bba37dc0fd00f6035a37cc78707691bde36082b48de71bcc016838b02fd1bd61f88e26842b085457846f38232024408844758726031c23a844e8de3120c377c09b08111bb61728af68dd3047408f8b028dcb0e5418385a48da702940bf46d18132066a233c45708ce217c1b241e18cfa078234cc1bf0479079e57b881903cd0f9657a83e516ae0f9a21bc995090e10dc4c34697887a06fc0e04691887a2ddc21946298b1e17222c9c2f50d32133a1faca43117a19120fec1b519ee027463383f5065a1a440fe44e789ce164c34b8e2d1c7e389c314461d89ce18721e6c4e7079915062c98540840f1a5c2c98206877b139c1de430f8b260c3a286c1b50a190f1632183c483df190c0f743bf836a02741df8d7683ff190c0ff451f8c86147a0ddc1b50375065e04e81b5032d06e60da81b8840b027432181b5040a39720eac1b50c8602740ea41bd813a06d432181bc8783027432181b5078107b604e81b50c8607b471c46cf813a06d41fa46cd813a06d41df8d708d9706d404e81fc83d706d404e81ea83c306d404e81e0835f06d404e81ae855f06d404e82af1a9d080e005820289f706d4321809d09f5158e273856285bf139c16f44ff89ce13fa1e1c4e70785151e34b85468a871a5c2a142098b260822105c5931d2a082a364c6971d991b1e34b8ece85eb0bd457a447f8bde160c23f82ad0c2a0022362c16b09491af618384088d772bdc0bf837705c6120235cc1a5034e05ea35bc5571676156a35ac3f31a6234e2359c7bf0f76060217ccaf9030216dc41982f8821f120c088810f012e01440bd430b94921542163c30b058d1ac605d81108cbf2bd472283170cbd1abe57885f302da08da356c9af0b6e1182355caf3033e0a7413c46a99e0e3c241b38eeb1de11a9e77e868b1dfd1a96579829f017209da351c09d036a07ac213832c8aab154c5b285548d4321a44d089888d3f1e1c5788215053a09ea34ec2e71c2237d46fe466589ce3bdc332855d09fe0f0c34dc19109fa0c3434a469990ba21840be451b9416146c57c46938fde2bba005c1b519c61a4c00546979d86128c76241b595da06d457746438c862bd22c9c59315d51a567b281de8d2706ec0dc4691884e3392347caf90612161426b468d850a03d421c468b944e28940c046898cb217940bf46878602106426d4685902620bc267467d99160484644467b95d614242838377044a00e407c444f88ae113a33ac81906d1041e096810702f919ce4ca8457130915ae519856a8ce32bb451886e1058915ae2b58af6846311b411884768cdf0ddc15c46299c7a394c73286288c7b18f444e466d87be22ba335c5e90b8d025604a8078838b) (ReplayFast.packedGroup 6 0xb940d447e789e613c627883c480f302641cc80788fcb05ec061822305b508fe0378077047d1f8e020835c882713dc2b4441188222c9420947e19aae092c6ac4631842a2e2c57986250c611f763dc8c770cfa07aa392c17d0e4a133a0f0c1e10f73314c05e8c548f1334ec6a687b8842b08543c48af28f5b026c3d647858d9238523c1c7830f0a05f2377c5f30ddd0d3e1a7828f0fba05fa3efc3090be61bc23eec37706490cf6579878706791f6e04d87d48fb307646b08d74872b0e540bd406580ca08d23eac7d508111d3e04d8e090e9e1bc43eacb5708151f4e02c817e8fa30a3c343840f012205fa089c04302251f3e34180511161015e1f3805707dd0c3e363830f036a190c04e83c91d19076636381d8878b1b1c1e241e38d8e078a289c6c70a2506de36381b683ab1b1c0ea41bd8d8e06f20f6c6c703d91f3623c83930136137c016828e8f970c2416b47c98da6083c578466d8b0a19b23e3caf3053a0aea26bcaf906120f7403784d68f8b026c098439b87362bd23dec4c902a204fc0c0450182da14023ddc2b5030e1a4228dcac311e629e2153c2a70a3605fa3b4c67f0ed11aae3598aee8c632bcc3558b290c611ee66b18d3109d5070e28d81c28ca321a434088aa8adf1b1c7748af909d235846ba81d91bfa38447138e3d1c9a398473b87530f2a3bd42ae84eb09e20f1427984f509ee15a476f8ef11e120f0c16f81910ca20c341fc83bd1e063c141b38ed50add13462688b7108a9142e2858aee8f6b2b0c06480c50d8200ba117c75d0ec208ba0e1c2a703851ece578829f047601ac11a47b18b0a14023d7caf70352159c039c07309191eb614f82348c532be40b686288f57023c3ac47a98dbe10f23d3c7eb0ffa10f23d2c78b0f1a05f21b6ce1d06da387a3d1c09b08f21022363cd830dbe36020dcc6c703721e8467f41b98372345a3d0cd091a162cfc67b479f9c6a38cc1cd8af4807f3bf401f8efe8f3b2bbc549843886d3163c31b4345886a2e8c1b4408d88ae0d12044c089011a0fb23cdc995097e02841f3429195f217a4148400d816a0032264caf709922e3c23047898f122bba18dc479005909d6579831b04e918be3178af28f3302f415a897c83ef0e6c57a41f383e607dc14745118a2235146a8479795ee2a4c1b446a595de2a4c099454784261a922a1c0bd09690f5e1eb8af88a8315042a3420b8416151a0f7c20b0a8507660ec81ee8d8f06e468c45478d8e151a3cac6c71dc508061878e731d1907fe0ff86430402381a388c1ff1c051b260ff8e00861f0c3c36442099d22082236fcaed0ff62bba323c0df0dbd008601086468d5b2bac08d80b501ed1a46068817b084a1c422fec6ad15ed0a163488af281eb0a1407a84548bf30a1407a84528beb17d42fc45a78ace17f22c5c8f70b15166e19a859a87b70ccc2d341b195f217a41ed400d801a06c2372c33109521b9211ec8fb04791b8e33b86e28a2f3bf477f83910a2d00fe295803e8f23127c1ca82dd076509e613c8af288d31e0c36a870d08d11e0610a81950fa20aea256c50d095915ce2b98aea8eff189453f477d811e0442373c6e715e11dee14f8af08eef2abc541411382262cac08647758f0e29ea3b9caaf04c91dc611685538ace154a3b7ce8f04111b7e36f8af68edb076c07b46df8b6e1b7c264476b8db211a23b4c75f0ea91b9e14f82208c7f1b9c31f466b842619aa077c0f7165203ba065c0cb019e05ea05ec0bd15d51d9e0888b1b02251d962a08542835b0d9c57c415982b206b23acc111163a04523abce770ea71b24745830e8ea3023c57846a9943a3bfa1a5cd090696342a202c4051cb1199e3af86668d2b2bdc7698edd1dee15742b181910d2a0c3427e86a9078518ce31982088e9f0dd470440af9c3a230470f40ad815e02b408847499c3a2d5470f45698ad2081a3a1c4011cb11cc61cb8af4869321941a4461f8c3e2b1c579472d95f214240b2865682630a7c088412b8a0a04ac09883768147028c0bf472995f2161c2368b4d0a3107865758c6703c11c9e1a682bf1605191e1128646813f135c04f846e8e4b23c447a817c8df7069c0068335007a1bea218c11d023e10c411246698aca19a238dc3970bd60daa13cc27916520aea388c303072a168237ec0cf091d1bee0bd80c3091d145e28b8b028dc71c2421046d395e217cc1be46c381961242191cefd1dfe0e8c19146979aae1acc6ac450b8dc62bb2248c097092102d605a80b702f500fe285852915f205fc50b803e8cb739ec7838e8f1dea0824327c6c71dc111363f88a2f089918a657c858709ad146657c858708dd0a9e28c8a0b15f100ae01582a715d916e636086bf02f916ae57a82e306a10a9e53a861b0b7a2bbc5798ac7054e1afc38c457582162c9c08644bf932a0faa060caf30d820302153caf3158e1fbc19e87070d82098c57c82a70d2d00ae2dd85b50056186c5798187097e1bdc36086bf02fa16b42ba8867099e20d441c84da8aeb2bac17a83508987103c5a4840c897f186c5798ac715de1c6457643fd85fa05fa1a8caf507de2c7c1f4434f85c605fa1a3c83b0c9d030606a80c501822bca1a2c99512fd0ba657c84c316fe12fa16ac09b081d0a860268312839b0a8457541c38d16000c0bf40c18fde176c25a408395de1c64576402b80562bd203dc04d0225018e04d8af0807f)))) (q (q (ReplayFast.packedGroup 6 0x53209ec133027a0602048c24f0041007e0b782348033007c00c8091051e103a1f4c05d00aa0fa246dcaeb0c8203e2059c41d01220464059477f8c361dfa46cc1e10a1a33fc41383be91af2be418384a90e092356783869b87861a6a469caed0e0e0712468cc670789233e77489e31dd5166e08c859a8d9b351436646cf98ee19f436748cd892a161c2ac46c79bea1b1a34dc4ff0d360c3c56381d2919720dc2e448c9884e2bb2037c07700de08da463c5f715e2026c1c5451b955e146a456c1f708320d42454c28f06a1229e2078487115507e60fc8380914b22f452188b09147072c4c388a190ce16e2009ceeb00262be244fc2d303e9227628e85230dd101ce03984ae80eb01d403781e4891f02dc247489b95e20aa4029886f15d522664d78af8806b00d40f2489585a629ea449c3110a6922463f786e108a90e1e1c3846a91171d7c22e47a985fe05fa28ccaf902da14622e0c1bf0f510ea60cf83a90b81198e57c8eeb05d6198a0cec1a10339135e57c85e709ad221e02982a910dd220e78783c282c7058c28c46a98d523bf23c1c7ef0f0612d2440c4ad084e209a3d5c1190f5521fe05a82a090df120c045419d833a05ea430ca7f174e29ea42dc1190ef9216605d82a9013611e4379454384de150a37dc6c90df5215e5758c670fb92156715838e813b081404e46c79c120fc436342079c120fc42978e151c560e3c29a8765040d0ea65bb843c83bf0ccc1d441918322077a429c219042e1dc2103c809040d07666a281d890a30b1c41f87a289230d042488590909b39dc10448338e223852271c21909c50cfe1b9833e8e3f0984316867f0c8918de179817c8b9b177c31b42d58b9a1c7c0be41fb8bd60b520e9c1d303f513d619684eb09e91d9e0d783e08df73854313ce2b101115764198f0680db013403645339cce39ea214c09b0ecd0336066842883870f2c1f88822802b3bf40e18efe80271e5434a8ef505d63c1c2ae8626801b004c00a800c8a27004400786fa83ff144c0ff41b7836e07fa28fc5130a3d07a60db851e832306440f441d38322074a1c7c38f0a65206e1c78e5290130e3c72841b9837220220f1cd7b03c5201e68a88068bef17dc57847e583362bd23bac6490fc9190e3c386428dbb1b7457647058eea2be22a3c54715e5191e07686468043007c010459381b2036c2c94037816e00da31fc7050c7d0ae615c8af882a7142c0a940a380ba028a1e2c84d07890a8608d82a08d9b1b341e2478990363bf2277cd6109dd0efe6a2878883b30efc0ec452b8a9614aa427c32d09d1213669886cc9097099c13582348c7718ec1044849809205fa405ce291015211e1128766908b08541c241d1858e0742421c17b0c921b12420c30102fd062e20486f3058e062c13088b08f9f1f3c085483d9aae356427ec24b09f920ee04d82a90ae90be608080e501fe0be2400cef50cca157476e8ed506ce200241cc7951de920ce77a82090c9d20c616387d48deb1bd4405482f9c22208a273ce0907e2139a097c12f025520a66bc81e2854f3bf41538efe8d7b179c0bd82230d79209e6898806904b0a7c13d48239c4e202a410c3e106592076243844306c9206e2948efe8923033424847e7865a34ea1fcc32d09d50c361fc830c89eb1f9c27a48179bfe384240ac7531bfa39dc70888139cc22046713880b1c9918ce17d8a84840f3994319820689cf3844273480f9cc21d5a406cd7503b120161968d3b1a99200e04d87b290033c1c313c3c30d35187604d84288a57189c30e45298a5214ac0bf47f5853204423dccefd10023bfa36ec75b0dba11722cdc0910ecd0e3602780b70b350a061c68280867f0cfc0bd47ad800216e201bc03d006d022e04d857480b7121c4d08111044a016c045440b890e04c2045c08b08151e7e11287588ef70b9c6fa435586aa261a363c4f309e9194e6ab824f1ab1190e57982150ef60aea2b7c7ad15e10ea61d484590bb9122e246848b06fe200a2b4c5350ec90416340810489fb093c0bf43c988f2194a1d9c039100906f60de84f4813b15a404e83171c850cfe11183b2861f13f41864207867e1e7c2b741b58f3e1fd43dc830e813b1e7c3dc87f50d8e081c321809d036a0f247434695867e1a52332c33f0cc9139e3cf833f09cd07f63dc87f503f91a8e3fa87b90d45187619f861c89eb1e7c27a43bf8f721fd41df45338f3e14ca188c79f0621065e3dc8196840b1e7c3dc87f50d8e08120dec7b90fea06f21e0c79f0fea1ee436383c08d9f1ee436746cd8f721fd436646cb8f721fd436541eb8f7207aa0d7c7b9035d0cb63fa832c855f1fd43dc82ae84071fd4101400b8fea002c6968d4289f71e7c3fa87b90d8e13ea0c8c33f03210c3619f830c90171e7c71e48098fea34aa403c7f51a510e3e3cf8e3e85030e3c14082c8900b012424748038a1610e20f6c15d094907563fa879f0f72075427a83f303d91a6e19f84ff0d35200615381890d151fee5498aee8eeb17cc31442f781a20bda277c4ef03b11d265498774814b0c1c20640a3814a01dc0bf405b80b6010c05143f38e92382219fc33f15e107ce6a983f283e307c40f980d6827f17441bf85a9174e29fa09ec13f0279093e1278af08feb347c10a8d208d6b35146a886b48fe7193c77a47f190ce21a40be47eb95e60a7c06582768fc7118c3f141a995ee) (ReplayFast.packedGroup 6 0x5e18b8e7a8023005c00882230bd6102203bc7b302fd01ae413842715d901a667b8aed19c6109c410405d8af6160c374403b903200ea02ac21504260992023c2c7107e103201cc11f08e20442006c61b15da187c006871915dd00ae3c78226801b186c57986190d821afc006826315d602f41498aed0b7616b42da86090c262d9c30f8af5008e2bc402a885f0a16265422f8437056e07ec1e3806308361f54163802b15ee12bc2af80390cd1015630d85ad15da2bcc36086bf001a098c57a8085008e16ec1f382f511c21b5457740398dd21fd2015c6d705a900361498aed0b7616d42de861b0c3e003457a8af90c362bcc57586bf017a0a4c57685b50c12184c5b3861f1342119c02e802b15de1e1c3f7816315e206fc3ff8039039a021403e809714ba2bdc21c84d50daa16e43f881930502000441a82d702f61614396806900a20dc40518476801b003457a8af915e62bac2338487029a2bba006c05d00aa00ac2de8af50c362bcc575800d017a2bb42dd85ad0b6a187c0e68693010a1be452e8a7515de2bdc578843900d61b54046405595de00e630d8aed15e22bcc02e802b15ea2be457586bf0d8216ec2d685b50b7a2d9c1f3813500aa059411c807708de14c40c6858f0dc200e209acaed0c362bcc00082dd0b722bdc09a832080bb2bd457585bb0b5a02041f5805d0a7508ae57b817f05c20a6a0c6caf715e214240b2847b00e208e20b1caf30f0e15e20a7c38b109219320a6caf315d602f43c3857915e206fc0a6809b02ca1bca09cc8d9101904d609c8135008d028e21880fc81432be40bf837702c502363d6817a810b011c1498aed0b7616b42da85bd0c362bcc30c861f039a2bac03e8b1f01022bbc04b802b0f0e1b54060885f010a121c21587990b7200040bd8af715da01ac57840858c3e186430d8aed05262bcc0e68aeb15de1e1c02386d5010200ac04b807d0d26142c2dd85ad0b6a16f45b387070af21c64034854315e206fc2dc808503f6026c1e786f3047e1202035caf30f0e15e40df85e5029a026c3cb806b02fe089402480fc810b217c4d082cd106a1804267406995e61e1c57585790e322bc40df85b9000205ec028808a808f011c57685bb0b5a16d42de861b15e62d9c30f8aeb00720734349808100fa00ac57780970f0e030426987070af21c642a18af1037e1afc29e817b0d320284125809b0f2d00e6575829315da16ec2d6861b0c3e14ec578803915e61c1c08c805d15de1e1c3f785790a8606fc3be88e907d500e601c8aef15da28c457987070f0e1fbc2bc87191526030414a84550d7e1cbc1b48819047a276c0a7813c807300e457b8aeb0b76187c30d85ad15da011c57884e30a762bcc38386090c262d9c0158aef0f0e1fbc2bc87190182150c3ff87fd0d7e14f40bd808515ee2bc4576856b00d2115435d87610496092412183ab0cd2063410e408588f60ddc33d8085076900e629d8aeb05262bb42dd85ad0b6a186c30c861f15f200e4579805d097e023406d80d901aa218c40e80190e060bd41f4408d851a1b04432897e807300e42718af08073187c30d85ad0b762bb4149804715d62bdc57c803915e6000416e828d0d82219404640398a762d9c015817b0072060c03b828d0902036c06c82f50e1500e60158af90a76186c5798aed15d6011c14985bb0b5a16d42de86190c3e02d40bd8183051a00e45358af10146218c114822b050a1e6c40e82cd0715028e0a6857915dd00e6015817b15d602d414985bb0b5a16d430d8af316ce187c431803910c62be457b801d0f360b8c40e8481014614a41a382e8807305fc1128039081e03da29ecaf715da1c1c00082dd0b9a12bc397856b08a90ed657b8aeb02f600e403486ad076a11ea046c08d07cd0a36579870705a60a342dc878315dd0a16575817f044a012401c8285022d14ee30d8aed0b6a16f430f8aef0f2e026c578440f886e103a142c43701ed01a601c80490a7a14ec24740338f0e00ca023caeb050a011c01580b50c3e186c2d685bb15da01a45798aef0f0e15e457881bf0ea22bc4142804700d216ec58f84e30c32265401580b50526186c579861f08ce0b3424381fb0832103a3a8c055039a0a5c04b817b15ee179405046998d3210641a840a182fe089402480fc80ab138c1f583e702f602840bf80390d59011e30f861b0b5a16ec576829315e62bbc3f787870ea20174023805900aa0fac57587070af2150c0df88e902211d46576861b15de16d42de861f0ea123a624384668ea31d443cbcaf30f0e15e40df823a8d330bd417188e90f2d01a62da80690c362bb457785bd0c3e01c457987870d311ebe57b82e50f5d103e112802b02fe05ec024831315e10f8e5758463007a0f8a142c61f0c362bcc576870711d600042da85bd11da0a1425a86c10d7e103c2e648ed8f0e2bba475caed0c362bcc3f78aee85272bb430d8af305261fbc57742938c3e186c53b88fb11fa2bcc57685db14e616d42de8285096a053437b816f05262bba474ca3115ed22b657a82e31159239e05a817b009e03f2472c16d05520902471c6831155238636086bf0e15237e37087968e17098c0be82b509b11c0e479870a876b117c282424d9526163c54240978f0e1fbc1da400d812e0032122ca930e0500860108245049a2c0a46ec78702fa163c36c85cc8e0723cc381440f82de)) (q (ReplayFast.packedGroup 6 0xa5c52383e915ee2bcc14f809b017221a441f89a1030603140648aed0cee0fbc59d86250c2e09ec01789870dbe09fc0848123116e22ac57a88c110f21d64229811f0236142c43783eb06f20dd41b784a1094a155c0ae8669051e0894291832487df2bac0818af301720a5c14f83e915ee26840c18279034a1a0419483eb15e90c96171832487d71b4434843e995e60a7c05c88f3135e2bbc5768a930cee28c41f4827904ee06542fc43e98c3618943bb429782062bcc557829715ee083c10889a103061a04194869115e90f9e3a983d7862e39da14bc29715dd0ce64d083e706720f5a1f3c10315e618845758af513421a0423a832887af1a0419441038d820f5c2108ac311e61b043508869107e268443d8103148e22da1ebc0d5018a177a1e3c70f0bad0ee657685db08a50ed62558550874b0ad40fa436b95f20c242bb406983c201a21a7c6a315d90d0e2c185048683277c4ee82bc864f1a0c14f810a852f2a4c4d7805484e300341b54241837206ec67141ab832a06aa11fc23f15e508c636588d882731b2c09c40a38d26028a04bc09715ed087655788c6833726c4465403b936200ea0c7c3df0b29062e5408b9f14f504d61d2813480571c4c01540b3810202ca0b8c88115d904de4c6813681e3076c07840d395f217cc1ad40a78602089203fc95f0c7901c6575827115de01c43f78aec80e31114220833900e201fc04d80d30d06062c15e818f04e20d0c1a086490896029c36086bf02fa061c2c886d115e9029e1388aef0f0e029c45e88bb00fe0a7c04d8ac306860d04324844915ea01e42c8818715da234c37185ed04c20ad43ff87fd029a1b4c10e8af702e22be20c7c2c7106e20d43778af88317029c45e88bb00fe026c14f827115860d0c1a08649089226944b4896d0316126436f8aed15de1e1c46985ed04c21ff4369814d043a2be457b817115e9062e2c88343068201fc324844b15d61b4457a41718e362182038c44b00fe0a7c18d8441013604c41a183410c920f7c5238af90be601c42c88aeb0fc901c657c81a5095605ac3628241013e01c43e940a780fe110404d80d30d06112c098827106860d043248339089211144358297085a2bb40c582d30922066c2228343068201fc324844b0882026c0988449052e10b41698491058e029c1ef8a470b322be2053c2c700fe112c220809b026209c4576870708920d0c1a08649052e10b436f80d30d062b0c19c844510d622bc322899f134a25a44b687a308222bac2fb85eb0be2178c053864102e22bbc0c787e914fe1ff410e419b91620f7c5238231029a2bda0c5c44b089201fc1a183410c920a5c21686df0882026c098827106660ce4222886b15da1c1c1698491030e2bac57781c5031625944b685b90c7a050416b418b8f0e061c04d80d30d060a7c56186e30bda0ad436987ff0ffa2be4523819b04d2062c458899f12be17dc2f583af14fe28b410e42d381c62baa14bc343068201fc324844b0d722bac3688af484e30d0c1a0807f0c9211042248445089609c404d84910fd604c40718aea84632be424a81a502d61b1420f84bb0571066e4d083290d06026c2ff407f80fe2bcc5618aed0e322bba0b8c78715dd04de10e863280ff2bcc225844112da0ce403f8a47088a2b0c36089750d7e098c09b82bd0d06026c08581bf15de058c5764137906e227c428407f95de21ac225844115e625b4575807f09461afc360858f15ee04dc0a481711586058c576417195f217cc04d81bf06360444085885b0d060ddc2f0823107ae11dc0b28840826f2bcc35f86c100fe163c57b84a315d625b4561833908821114225886b0bbe16e41698187026e1644577817103361bfc57c809b052e10f416d81bf06360444085885b0d0619b4118419b95e62b0c5758aef068e25d445d88bd03360a5c21e84e30ffe087453f419b95de1bfa0b8caf30d7e1b042c784a315f2026c4b68a570bea0b5c45c88c1117e2bd45798aeb15de2bdc57c85f301362b0c0cd86ff087a0eac0df86ab06b20c6c088885b046e0d3c276823080ff2be42f98af3013625b44ba86bf0d822b0c19c844108921114435817115f217cc222807f058e20d43d1407f95e62be423f85f301362bac4b689751586110421d8445089621ac2c985c915ee2bd432c849515de1e1c2d483ef0486106c20b859102d601fc34185e10aee0ae41fd85090de606fc0b18aec80ff2bdc189810b0e0201fc33483b882e3177c2dc82d3030e164457785b1064e17d416b8af515e62b0c169834715d604d444a8a8b151e0b240b8816315d90d1e3d38af2864f093453c8af715ea08642cf423195f20ddc11882b906430c040b282248637026c18d430795ee26bc549845085d3159c35b42e190c229ec57c84a3064d019e4d7877680cb019c03242dd95e61fbc3c384b485a31e0c57942bb8fde02f419e429395f211dc59a846c851b1e1c5498a80825f2bdc0e6808106ee122a095c6d706421cbc22a4129825604bc0948376850b076c229424b823215ca121caf508ae01f41f3423f853e192415d423d844a0924374423980fa1b0a113c30705a107ee57b86e1152605420c6caf315861e1c0608782829b2bbc3c38aef0dc21fbc352413580fa138a051c1cd0df1025e3708a9308c102365638af2810b399c29f87650a96158c0c8830f07863c1c77a864f0ede) (q (ReplayFast.packedGroup 6 0x38b41c745c59c56206a290c7110a4116ce3888e168b571b2429045938d92385a0f1cd6303c514366b1880c8483090469e44eb848234fa005c241001506e60dc8d3c89d306e469f44cf8372002a1a7c34f09d112b61a784ea88eb0d3c69d41e183c212b2237c1e10a1906be0d784ac88b715ac1ef855a875303b422d42318462133a0d1c1a3075101be5788af900de11ba20fc7f1083d076611881d8889b1c1c3fe87ed0fd10e6e578809b0dcd0a96479839a83fb0e4c0fe4233872e08ca125c24b15d50876152821c88772a74226410982122bda064c0c9087503be0778aea8767033c19a81a707650af61ef82bc833721740cd41b781be11d20cbc88f111a114a035cd6b03c214340dc819700d606da157cc770cfa0aba01dc86311e200ea22dc6670db61caa0dbc45b036d077e30c81de89332bb43f784988aeb11e441d45518a2215d20dbc1b70aa220a21dfc5d71ada116c69f81b70d6a20a2196c829036d05c65768d31040631dc0d7850d037234f4288842719c605c435a81ff03c60efc42b832c8aeb15d40db45519a7e1ad229dc483023d13460d7850c81f7046404080fa88b7002c69f8510832f31dc33e8196886f116c57642ff95f2125417f436589da17cc44c40538552014a1a8c4d115d9081e436888506c9012657a84190b5500ce57a8aef009200cc5788397001a2bac0fe8af70bfe081c42f8af104261afc360826315861e1c523809b009202f406d800111f620dc2d18a850b262a2c576870702c60d1c0df87ff0a521f3a103c5b9060a2bb2019c6bf0d82098c56182f30dee00ca0fec4570a75053e025831480932bac33785b9009222845788a69033619fa08fcaf101360a7c29e86f280932bc42e2800d017a012423c85fb089e2bd2024c66f017a2abc5328af115de16e400085a3174e29a42e185b30b8a085c10c83510c66238417a88a118ee06bc28681b91a6234f433e8c67032e01ac35a843703fa1544388800b0a2207fc69c82131ad6003404d8d4514d6296c2fb8e830b26012408f8f0f071634c45778e591bea1a140cd844915ee3b5457a8e45062e00645768647040e053c3f785090bba04ca319c21300a22bb42288162823f159c08f404985ea026c1c5819b00e62bd400c80488b2716e424384831142238441b88a310e60b5a1a8c5b90002026c05e82a911ce187401c8701023a121445088370336164c57a863306a22bdc039841b0cd119fe57b85ff15e919be576830515dd01260bf822500920c4a230caf70ed61b644f084608cd72bc414f80630475001e3fb80068ca302e414f87aa8c9b02e415045239586148a323caed0cce1c1c3f781c5030219e414a83810a1615ac257463395ea0e5c454461f9cb2197a309c1db08a510ce21e8b7708650f5e7228af509f20f5a304caf7152626bc1838181171e191a300c85f0e3d17fe006871a8bdf217c47d819a8bcb00c40218312863302e411283188bbf003425385c689e7208c40583f309e51776285848088b7116c22e45cf84c209a4523867f0b9d175e0dc81e10a19172616388370e09066657c81650a120662234caf3031a11a437b45bd860a1b8c0be45bb95da03540628a310cee0ee22dac6df0fde09da2cac1d30c4a0642244c479022111d608086aa88470a7c2c284890bde108a208c64f08e90df657885e906f90026156800887370e6c2ca84108b5b33dc21385568aeb1ad441443798bee16d453c42bd8d060de415e405380a6238c2ba45a98af6160c581459f890e15d2034c06909d5166605c8aea8b2b106457a45918bee15ba089c11306f515de41f8a470ca114b64d7803285ff2be417f8507052508e647981f70fbd06ce1cb817b036608e2290c5210a5a0fcc70a40118906026c181801087c307841f0405380a611f42ba455799fe209a21bc829086e35aa2a8c3bf101a2bc41098d6a8a872bd406b83508a7b200c57844b3866212ca29dc0710bb914c654985f315f226bc2764497892e19aa1a2c34515ed14a60c982c88a4716e40e345159c120fc4417450f8faa2bd2281caf10bd615ba08fcaed0ad62bbc0fd811e89db17dc2f58a8089c70d4c38544d595de1e1c1d544d38dc21caa267cd3103b112fe3f78aee8467174411943d185ca0f4225bcaf507261792081c263020507b605c8aea828f051c0f644ab95da1fbc33840138ede1d4c1058012886310c428785150dd1129657a85d10d11126637083b889230a0c13e418d91f623f457985db031911ee57a837f15261bb41f2446f82ca11ba23bc51b15f11126329844888eb3bd42a688d48563159c158445b9706116a236caf90af6140c149445f817602f44be43dd95f2161425383dc882b0e5c147841488a306fc0e48af08467179c119416982d20ae2225c9af0e91112634b8af100061f840bf443b818a0d241e340e98d06014439140e181d203841f2443991e6040a21bc21315e1108614184b6883f05f441a8724882f0a7c045440f8b1e1d22204c2630a350fbe2f383970d0d0fa61cb8a7a86eb163c549818a86df098416b433995f212542c3866106b602841128325809603f2084ca3102110876242842280ef17dc10e801900ed0a5e16387ca82bb2be424a866e82470a7c3cf411f95da1c1c57787ef0ace15ac57b814d0dc2199c22a410991be2bda081caaf0eee2e2453c402f95e2040c479833915d6) (ReplayFast.packedGroup 6 0x319c57b8aed084e35ac67181390a4202141cc8dff0b6603440218ce315da109c6338d6b02722bcc1cc8dff1d0623cc5618af715f20bac7758ed51c12268470883f108560b344118af50f860a642eb85d11cce3c3c29f80170eca1dbc2a5864f1dea3c1c1e182df03220c341de86631dba1d4c1eb86c7032e142c0d4408587122bba014c1a715e62b0c0ca8aed004e00941bd8aee8027069c5798ac307fa065421684b5087a004c2dc8029010a069c579819507fa2b0c21684b5002616e46b58aed0342338c0dd85ad09d21ad4414832d19ee31dc2138c6715d619f409c8521073237fc2d980d1087a06fc79d8f0f014e0c1457740a79daa2bdc7418af1004e00940ca8af91dd60bac24a80a715ee2be41758ed51d062bb41668e45024637d40cb86d515dd029e72c81c9013617cc07e84e7023604642a2837700de029c1494085834e2bcc0ca83fd158610b45758af1087a06fc012808a80532bb4518812a8027069c6b58aed0342338c0dd85ad09d22bcc56183fd0d6a20a41968cf7032a31dc213842d18ce2bac33e81390a422bc41cc8dff0b66034421e8027004a008c01480db137a26dc0a48af71daa3c3c43381bf08a20fc457c82eb1dd62b0c79d8e091c22208c2eb801313420b5c4608e45010a2bd472284571c9a399c29f820908da1b1a042ce4d1d06021206dc86701b6069c6b58aed0342338c0dd85ad09d22bcc56183fd0d6a20a41968cf7032a31dc213842d18ce2bac33e81390a422bc41cc8dff0b66034425a86bf087a06fc79d8027004a060c2208e091c220fc478788230b8a050443388fb01b62bcc561843d037e136441b809b0216167c23c82d710e6228a0a0c013083e08a457b8af905d63b5477581411c8a393473380850a7e3a0c104896d0d8e21dc16b408b88f2022a236c56705ca0d72009ce590116399423c853f0b123a0c30f801288832bcc5618451087910b60d38af30f0e2bba104c4f907ae39f410481ef08210bfe57c858505fd0ff60d38af315da1fbc57743eb8946125423b43cb86262bc21c5c4871342026c1c543c990d6121c220897c874b37f42c9439995d619f46338c771ad62bb42138ce31a8a0f12138c39704e10e56306849087132bcc5618162870f0c04149437b95e61fbc21e81bf07910cde23c884685670acc57642e99e1e35ac1f88df515f20bac7758e0919c61d9c3f38d4d0fb237f470888231c9a398473b82090c9e3bd478383c305be074c18683bd0cc63b7410084f70d8e2bac63382d38cfa0f12159c7ef11a5066e2b588cc828b23241e240d99bfe0f2a041c0d9028a020a06cc0d501b2036c3854145828a2bc40cd8af5016a2bda041caf300662b0c04142ad88c611ea14cce4d1c890a2e1cc839484f72bcc05c864a84ef2bcc13d8b3b04ed039e07580e706b908762f8821c84e72bac37480b911b509262c38500845320642c542119dfa288c77f40d190aa03441c741c383c216b46724185861217cc24187da82470f2c0e185dd1c9a0212089ccf70aa10216775808515e9043631385dd01a30fcc70840ab88fa0a8202cc05915e900b604d802c80b3016413582670b32032c05583eb15d502ae5768059167609ac241809b0b32034425081470c4a010c575812305fa02ac152813e8157016459d826b0942051c2cc809b0c36099c0688aef0e0e2bac09182e30eb2047401c8043097e184430b8625115a112c055850b00be0d442b787630bc61ba4334857d0a3a0e1a055c0ab0bc614c408640ab847612bc24080ab0cd1043633484ae81a31e1c57740598b3201641078b4104222bd434880cb80a2072202ccaf515de166402180b515861e1c06886bf0d822bac131840915da032c04d829f060a1d641d2805881a3010c577878715861e442cc848301360a7c085802d0eb21a0c02880d1021a128c4df8263056a0614575813f0d721a44328842d028e0b4c075817f05c60f92086c59909060a7c04d810b0d06010c57780b5005a1d6406887870a360164577878709060a7c2cc809b0216014456181f50f7601e457540d181922bb202cc4830cd61ecc3ea805907f9032e241864c8133092429282b281271b7c3f7827280872be41848585092a19bc049837700860264241804d0136044a04ccaf90612161424a836b0cde024c1bb8043066e034404c8483053e032c016404395e62be418484950cde024c1bb85f30b0a0a2c1b5846d0906013404d8043066e21fc575404386f6010c1c485e5021a02f414c82ad0d562b0c42f81c70a1d02d610985fe816712542c2832b05d1024e5758af50232120c0498af90b0a12541b585f30d1e1e4405980b504520442356c08107c91aae3348b030c1e156a351c50b0dc22bdc2e881a8864b046c19246a194f608541c241e183c2209c40387a107c11a66698850d1a8a0fe234ac6b30f6e1f044618b04867b00cc19e469399c606ba342c79510021a5233fcce3095919be57c858505250df610b837c8a5b2bb4518852c8c8f2244576463389d21ad2300c6df0cee19c22fdc3e107f1002624280088a5b19dc24c42fb8c3207f20bcc9a111ea25f20bbc9a10c0105d62438479085505ce560817702ea05cc0bc82fb0a5906be0d78827100e1e843b3455189a233fc40385ad19ca1d9a101c2030aa10cb626784e90a221ad41964077955e01da2eece2d1011175e716881a871f))))) (q (q (q (ReplayFast.packedGroup 6 0x107404083ff02220bba056c78715da1fbc561801b015a128c2d8846911fa23ec2ed8745087902b657a8aed15e2006400d816d0be6161c57580ad15261b84051806e815b2bc400d85f302da006457b85810b0e198404f8aeb044a02b4575801b0b0e006457b866115e205b42f9809f044a18a45768ac307fe10a405e8718815b2bb45788ac30552006400d85f315d602b405e871880df026c04f87ef15860aa4037809105760c92048c28f02fe024426a40ad81362bd419c8039015a196420e8081022311940104071872601c4227407f8552026c05d84790862044200cc07f15da2bc45758887003101fe5618aed0fde2bc400d8af7028212543c38aeb15ea01fc2b3812b01820aa438c80bd0d7e098c57b82e501361abc192812f09fa0ab41d586a10daa0ad203fcaf100fe0aa47418df515ea0c5c7228af71daa2bac6b58e5918ee221c33e84d11c121a4c26783f109d214440f4852f062214d43b2811d1e76319c671885708ea07cc41484bd1cca39ec3b784b50ea6197c28a8dfd041235146a6411d95e22bac04d8aed15ee006c0068033026a08cc208821708ed01fe57a8aed15e2006c3c38aeb07262bdc24a85f30b0e221c2ba81390552026c23f80bb08f221440fe86830a121ac401c84df097e217c307811d083604fc06b81f10cd2123423588c105ea01fc4594141892a17cc1808507049104e61c9885881b7002c2888d310481006e5768af115d6221c57c801915ea2bb4561878701822be400d83050569006e18b8ac30f0e338c42b8aed18ee1344575869315ee036c57c812b0c6604e40d08af1110e39146b5814100363a0c0b88ed51e76026c1548861055a0204121401995861e1c5788531135e1b84549809b055208dc57a83e910be2b0c3f78af101360aa43c38aeb001a00cc0fe818d12fa05d42cf838b0032012c0bf8161075508de1bd885f14622b0c3c38531135e1b8454987ef0896048c0c684691556259c0b789e113de27b411b89db116a0eac40f839e82c305841ab424395863ba472c885f1e1e008c3c4804b064a167c22f401b8726006a095caf10f0e00cc05f812a80372bdc1728567071a026c00d84bf027e0f5412184248257003409540db95ea2bc4575888707e238246b58df518ee1344267869309d214440f4852f15f22bb47878ed5158619f47748e59062e036c7228f3b062214d423e8e830eca319c671885708ea07cc41484bd1cca39ec3b786850ea6197c28a80851bf911f657684bf15e22bac04d80bb15ee11e42cd801b0f120e4c18b8e59110e0fc47048d6b1bea31dc26884cf0d2613a428881e90a5e2be472283110a6a036c79d8f0f1daa2b0c7748787027e012441e8d450c6634c44148d39097a353473287d91cf637f40f7847c81b72be45768ac30fde036a25fc975031912f66fa8e0907e21bea23ec54b0a2a11f225ac64f1dba3c3c332437b957a0dea24dcaf714621c343878674892322e441688b0890313f4357433f85b20cfa108c6a904222c12011c52105d20c440114087810e05ea23ec69b0cbe1572066c09b08f2033223bc4870b3e013c35e42e99c1220cc1744047808e229a134c2691162121c418433781760cda236c649070905a657c849b02d10fa60fb83e8888337fc70886f4837b0fc40de443b872611e43e842e19a6213d20dbcd59036e355a0d1c2e115da1fbc3c3874d034510b6189847f0861107e57c88cd092a12f428c441391f20dd21e4c65902b90ba61f8862685c30ba45788aeb15862a4c3c3868310761d1c39f868109ca0ad417084e10b720f22208cac3031a10aa1fecce303c10ba657687ef15e20ba410982150e0e1d3421943d7810200821decaf51c8a0c5c209437b932610ea174caf106f60e1457c8aeb0d06217c41d84870bde0d4c17443898fde28c4269437b95d61a0c2ba8af082f31afc0bc41518992054409e433d95860ad44bf432f903e276a196c4f31c990c365168380804b351401242e98d0218da16fc7871586091214ccaed0e721c520a7c7e7029d0a3641185d684e3174c2464229865e16920f1c20908ea35320a7cd451a9a053c0f140a79066029a104c8c90d3105066a28140821b37f408640258fce00920d4c7e7109d04362d9810c828334c43018140834335146a681e31192053e69883f882831a6446441399a6234e2014c54b0c4e00a2095c49d10a61c6a091c9af051904561868f0f0779042e06f80ed0202182207cc0331e75023e0478119022900764ca8457130d006e00e801b044a02ec0a740d190ba08a200bcaef034e2bb4068801700262bcc3f780db867a2bca068c1a715862bca053c6270d3a1772042c4270fce009a014ce650cb61a6a013c4271ad63514012cd4d0d31008e73285371cf61d943b78410802f069c5798ac315f22bdc0098027004a008c0ca8aeb002e179c57a8271042a0fbc01481a7034233dc0098af7002e2be457a8d6b19c606ec57685ad09d2109c63383e10fce07cc414800b0a2207fc63b8aeb0cfa04e429083f1062e174472c800d05d63bac24e8ed50a121ebc1ee8df51c1237f43c28e1101a2208c29a85d71cca39ec0f7854b15e235143f08e4505d100a611280f90b8203f200bcaf119c606ec57681a10b5a13a42138cf707c21f9c0f9800b0a22069c6b5882903fe2bac0098195002e069c57980290f0e2bba00bcc770cfa) (ReplayFast.packedGroup 6 0x2bca050c37d15e1025605382e88123078423a408987420252043cc7719c606bc633885703c501fe08d804b01f901de04d80d3066d01c62db832f03010196188853680372bc400d8065001218643c386231526062c4d78af90946183c30a8aed0fde1b842dd841314fe17dc03f851880cb2bc400d81fd15e900762dc82d08037226c5618aed0fde1b842dd8a310012268442f817900321c1c14c832906a22be439d8587094e22ac163829115e100663c383748013006c0048787158616c447d8aed11fa176c24a8af70dc21fbc2dd83510e660da2004caf500e22bdc5768aeb01461e1c00d84a315262b0c1f4801903462be40048af10a6201dc1518af10136019405c819f0962170c3ba801d04f901de1328091089501c600d8aeb00122bc403c842503da1874250849f019a2be40c1805915da121c42f835315860c1415a84e302fa261c439883705ad0066576878715f2006c25180090c4a186c133826b04de2bac00c8af715261b84051812308960fa457882db11fa23ec2ed85f715e20c9404d85910a7a01940b7828f06d2136c0c18086803300243108aed15d6006c2a48af915e201e442f819f04de10940c18f0f0c4a187402784870dfa0d4c0ed8071003228c42f7849880e3217c1a9830507750076578807901860a7419288e7013614f4027828f01c603ac18c840d0111006e004801b15da1fbc3708aeb152601c42c380b9003a2bc414e816d0be6027c26a8af1064a026c240401d80e2161c561801b15da01dc00e8009033e26bc050807100122bc414e816d04260702050c12313c6025c2b5855880e32b0c00d8aed00ee007457c81a301422bd4576801b15e201dc0a680710f0e2b0c298800904260e5c2e38af9006626bc0d18a930dc21fbc00e8a3110be0dec18380c90992079c33c8a03024e10dc1dc870d0ef223f419e8173026d0286091844b012323ec47e85db135e2a4c3c38a3108c205f437b80c880e3002457580c700ee2bd4578847900e101de004826b00ee0e1457c40778012006c30d8a930f0e189400e8123089626bc47e88fb15da1b84518849b08c21bdc0be8349078e19dc39c8388803b2bd400d8009033e2bc43c38a93003a2b0c1b2841f0036002457880b50896048c47e88fb15da176c0048af100b2006c370801d10be26bc5498787146214b424c8369034627b44f789e1116221d44ed401d803600245788a930f0e2bac03c829d0c4a09ac30b861106ca00740048af1016a189400d844b11f623f4091878704d62bb437085db0a5a0da40b78590803b2be446b85190b0e04a400e88e68043157c2bf8558803b2be40b484c70285006e0048af1053a2bdc0f68aeb064a01bc00e8af700122bc442f801b15d63c3c57a80190046008200ecaf90e0a034c2f9816d0142160408c811080332bac004878715ea1afc36080f918ee13442678ce30d2613a42888c670cfa11d40f9829d03da0c940f58aed003209ac35f86c104c600cc14e8aeb064a026c561848712ce187453c83791096024403b401980320c1437b401980121884741826b04be1e1c57a83171c8a098c04d8aeb15862bdc02c8e0903da396400e813f06f2092c1c281a1109614f4774816700321a246fa838d051502460b3828a80333b5428f85ab0f0a0c442b4801880372bd40048af715d6006c011802080df163410e40238aca1754232842080432bdc0048af100b23c3c1f880b51c8a067c6988c7709a2319c1fe8d3903721ad4267851103fa3a0c79d8317053a07b433e83251586382476a8e5900423ba42c3814103ba20f46718df510ae0d3c28f81a10a5e12f41888e650a6a39ec3b2876f0c9e199476e87530cbe14546fe84ef1a8a19fa010caf700122bc402c8f0f07e202d4722819f1a6231dc26883fd1a7206e435a8f3b053a026c0f68039064a3b5472c80210ab215fc2c6802915ee00245788059033e396476a81ed053a0c9405a8f3b1a6231dc26881b918ce0ff435a8d391c8a0fc478780210ab215fc04d80390b1a1c9c267851103fa3a0c18b867d0f12338c42b834f034207fc01184ef1a8a19fa010cc7709a2133c0dc851103fa3a0c18b809b007238242b3855f1bea338c28f88570a5e068418884bd0a6a39943b28e7b0ede193c295878910b6020420e84850041006e00d88fb11fa2bb45758af715e2002414e81ed064a026c01c86170c2216f4037401b95da2bdc5788009016a1e1c575829d03da0c9404d80390c2e18440378e4504d601e4561819f10c204fc5478a8b0122157c00d8ee902ea17cc0a088e5047a10a200dc00915ee07b412f862100b2072c4ca824b18ee13442678c6707fa13a42888e83016a3cec18b829d0cfa0c947048ed51cb2159c42f8df519c625f41e98f0f07e2215c23a89a503e60d2c28f852f062214d40a7801a812305d457b861d085202441128073028e182a048caf705c62274246406f95f2034c2f9816d01421604014c081083a008200dc7650f0a006676a8af707e21e24014400995d61e1c578801b0be62bb43f78ac30552002424a85b115ee07dc0c68a930dc22bd405e80a3064a026c343809106b21352004caed15e2006400d816d0be6161c575800915261b8457a80a300dd002600d8587015a2bc42f98009003205b404f862915da2b0c1548aeb15ee19842c08225022202f438c411195ea026c19c80390852)) (q (ReplayFast.packedGroup 6 0xb6a191c49d0aa50c7e3c2804502810c4625186b6817f1fcc09b80be861f205c0a0c3171cb20a340fb876f041620440a041b5827206d2186ce0910660a72185c29905090c0e3b2830285b7152c16d4307825e06d2181c54b03ee0b6e08e876f05b616520a0ce610eae0b8c046827c8223050405fc26f022202fa0dac2e302ce3ba417581b484fb20e42a7811d04fa0642180c0af10210bd63b78e610eae0bbe10582e282cf05040b342e39072153c08e81d304fb0404098c26f04fa04c432a42db85a204020b3c11d04de059a168c7f304dd04c60988ed480170ae400542cb8482002a15dc4eb00150ae604784ea855f1a4c27541a983521a62156ce59062e0a720f1c4f9028e078a154cd3103450a964d0857681970a7c065429d87e2090a14cce09102e0a6203fc03b00fd0926181864881cb092408688c9004900d66ab8d590892039401a423181b20cb20f5c7d910290636704818c801307ac0b98025046235b40048cf685330fc414642919c8a20420f9c31703e50a3e36680d8850b07dc3b7427d9e12220a088cf07022109be783888284d73b742b842699bfe16ca08ecf0f0239099e78783cc825321540944249862204a2121c8550a6907ce1c78536812302440f9423d8fce07ca11bc4f30bad089e2798e4e8433208c727419d833a2bb20d0c73d034103561578c770cfa0242062c0d5018907fe0ff81608407080c0b042178432085c11684a715ee214c00b85a30446089a114c7a50c7d08162368af084032b0c07940a58be6026c02780a483f326bc3b941f79cb20c5c31a41e79cb20ef20e5c1cb14f1078e18b884c83972e9453f4125853e04920e3ce450359070e2e585d90bbd06f672c83170c7506d61b38af68363051c3b7413182623b4a0d6c4f907cd051e18b8532811b18940464143828e081472183170285033e17e82a48197033c06541a38372048a0d0c45b0e6e0e020cec2ed061a2c120cdccf715da338c21385fa831b1104726418b834a0ed209ccedf0271057e70481bc82630bac0d6412581360c8c2388131005a04943c4413b88de070a079c8fb09c103ae27586b4814b05ec14580a4817f04042ca40bb95e6083c3e340ab8a0a0dc4149408f99c6078203fc7a5048901de33b85f880a7038c07582ee8097006c57980b90c36067c15182cb15e100d634a88c50d65009e05d80aa80372bb400d888715e1006e00488f31586268442f8af1004e006c01780770c4207f457a401b804e067c3c38ac30fde2bc41548009134223cc42f845f15ea119c00d8af7018e2be402580350312020442d81190ae6023c077843f04be1a0c0e381db03361f5c229813b0daa098429185c9116500d65788af902da161c00d8af5004e067c56182a900122684479885f08be119c029825f006a2be40b6858702ba2bda029cc7709a219f40048c6702e613a4013885f158623cc4d0801b15ee1e1c063845f15e22bd4011804b00a625f4671809103e61f743eb8e8315f2161c0c6807f15f22bd400685d1036a125a03fc2eb1dd6067c09184671c8a3b540cd81a103fe0584188807f0e02062c29a8f0f03ba057a03fcaf902da161c00d815d15ed01de0bc897d0066040a029caf9087e014c0d8837680a72be40b685870571012e42f8ac3001223cc4d0801b15ea119c22f8af10552009c57c816d0b0e067c025825f006a2be40b6858707922bda025c02710be2b0c00488f31342006c57b8787018e2bd42338af10fde0aa4029897d0fae0b3457c816d0b0e067c0cd8077009607943b181f906a221ec035407795f205b42c383c8806b1c04025803501e501ae36a82d7106a148a029caf90b0e01da013caf110be00244d0801b15ee1e1c06388f3158603040d18027107e026c39881030d7e0d4c05f8445087e111c02940278346391470483f10012319c561806b0a5e0c446b5878718ee134433e817309d22684479885f08be2bd400d8af7018e3b5457c8eeb05d6161c0c681b5033a3a0c787807f085e14d4671876510ae02442a581f3023a20a40c8810107863c1c3f9876f0c6a009c174407f95f22bc400d8af70b0e05b403f815c80a70c2c02941c18ace0f620cecaf90b0e006c57b839d088a111c1d0819d063d06d61cb8af483471e1c56180c115e2217c00489a111e6068c0da883f0206026c1a981c10886291c02941c1801226845788787158606d40d188f30182040c42f835303fa2bd20dac00915f2006c57b8af515e205b42c389a111e6119c1e4807f95860aa400489a111e6217c22f807e8363012c21641a380122b0c3c38af105522684479885f08be2bd4233801b15ee031c0d1897d00662be42c381b10a1201fc25241a3801a2bc40fe8af4831b10143a1840306b6198442340278122009a0c5c0030fde39b419d83b70db60a1407b4173835e338a0b4c1bf014d057e3b284bd0a9618d408e876f0fe6057a0b3c10103a504be76e812e82c338241f8852e80ef198403b415f9e0e074c1e18100828f0f0473c81b4828739dc10041418f2a153209cc7951ded04de327854c825f193c77b412b9cce39f2094ce650a71049e7328e7c8247133c288400b8016144208ecf3b0ac5044679d84fe82033cec18740fd92fa057c4bf40f98c8a09a2023c4c3008d033608083a881930f4457a40c7893a0faa062c0c50a59008e3088022815b0e7411440a78866) (q (ReplayFast.packedGroup 6 0x36c0f48317152628c4370842719c611740dd87090b5a0ae41f087a50d6a053c0128a7d0b56233c04840d795ea02340cf811715e2068c06b40d59ada002c0f485ab11260f8463b80d50cfa0824698810d0d9a18d411882f481af2be424a8a3101ae05dc42f89a104c20f7c5b982d7052e0aac1d782930006265426284c10d5a0dda0d1ca9314621b8404689af155e01c402a86790ebe02e4049419f95ea39641b68ac31ada2bc400384271bea3a0c67b80b5062e036c0f4819f15862bc408b8a9314621b8404689af00e219e4081816c833f3bac0218e0908de14bc2d68e4518ce13ac35a889310521e140a080450d9e00920b9c679111505b642f82610b9e256c44b409394621b84338845d032a024a0adc181103e0ec421a868b02b60f7416b4129856602e414f82130c5e16d40ca81c4821f06c405240e387e20a32008c0cb01720a7c2a3801104ba043c0718774824f39641468129014a1dbc0fb81271c86204a08bcac3000e2bc408b8c770cfa02e46988e830c4a0fc46b68cf7055e044c35a82031c8a20a425e8e091bea1e14576842719c61d9c0d4804502da35b457a8ed515ee02d40b5416d853e391457a8ed515ee2be477582eb065e18bc12e81a701c905ae7418af51c8a33dc15781130d6a20a425e83f11bea3824576842719c61d9c0d480451022051c3b782030f0a07cc3b28307035a1b1c63386cc825b396418b880e824334c40d4411795e2189457a8af700b2040e3c880790d72040a088c3f11021040e05c80cb047d03962e8821f092d035e24a879100f217cc18486b905ee0d7c107816b0d8a12ec3d840d3834e06940d940bb822633dc5768ce3084e1d9c40240a58eca02fa003c00715e9024672c8893021a0c0a03acaf715da28c4549805509a234c40dc83171cb23b4c15481e91a8a2bb46718097035e233c35a8603105216ac4498765017e1dbc0fb810d0a1a319c25640538c4e0a12025ce45028100a613e812f1dd20bac08840219c120b2c1208e83062e39646fa83f108de07a4297855711261ad43b28829017e12f4142400795da01d40108029054a2bc402588f30172001c025809b003618943188091033e09ec05c87230d060c9c18a83f70802014a048c07715ed001e081878d10c22a2c547809b107e2684391885f0d061d3439c831505ae0a240908281000e0b2203bca9303f100a64438af0804301d40148a4700960084578809b152626bc37083050172064c518885f0bde01dc42f8075148e012c5788a93135e067c00d862517422afc318827b14fa0e9c2fb828101f21cfc39c80f480ef0244518819f0f1a1a7c03b87a48123218413284ed00de0ad434086e301f2259c43b834113b501de302807680df217c0c98a47060a2184143826509da0ad455586810dc619dc07c8961059e22ec140826d0755013e31081fc8053221c57840218042221c578402195ee396402584271c8a19f400d8d6d1c122bc403c8d31004212542128ee9071a013c6fa83f100521884741846f034606e463b8c6719c607a40d787dd00120244297814f01ca0c7a014cd31013601bc57b80231daa0c5c72c82a3033e35b413d81fd19c63a0c23781e103721ad41018829112612f43b281f70ede02fc77e8eff0746149c08b40218036012c05c8af1014a0e3405d8ee902e2391403a80210c423a0c698809b00de382457b80231daa0c5c72c842705460fc4237852f03720c9401c889300521d9405f876f03ee31dc6988d6d02e61ad441482e90352215c67140bb8dca0812052c01b0096391403a8af1004218847418d31013601bc7048af700463b5418b8e5901720a8c6b68df507e211bc0d181b903d214bc449876518ee0c9401c80a5009601d400d8e4515e200843108e831daa396418b83f11c1237d46b68d3108de068c0f4852f11261d940dc842715ee0bac63b83f11bea382476a83171cb205cc35a8829097a07dc3b78137023a1654080826f025e1d5c7308811008a06a442b8ce2814b3ba401480bf0ede07dc25e88290d6a05ca014c3a300521e22010cd3100f201bc7048af700463b5418b8e590172067c6b6827b017607f4010827f19c61dc474181bb1bea068c0dc83f103c207a429786b5112620a43b284bd03ee1dbc09681fd1d063b5472c83170376068c0f48e0907e214bc449876504fe2bdc011806f01ae01e404d82a3014a045c1a68d4501a504b67748125017d045e05c86e906721902069c3f11c123a0c0f0876f0c0607ac18340ab911e21c44c3409f95f211cc055407595da2bc404d8af902da235c02588450b0e02e4151819f003601d442f809b15f205b4037884501721b7c141809f04fe0a0c04d8af902da01bc05c82a3092a1ca401c8504813f2bdc549868d0ce205440e681db0cee128c2c789b9056a1ca4096843101ee102c339407584f609dc31286110c92013c0f2876300ea01bc0cf8af90b0e05b4151804f03ca07c404d85f30172125433080d30b021ca4112811708e20f5c33d407595ee1b8451880f300ea15242d8848f11fa076c1a5407595f217cc0b68587033e1ca404f807506310d2e302845c82a32bdc3708671146219e40a84349854a040a19cc471022d0cde06c832f83e61d9440881b1017d0b6e704818d102e051c0f982da846b2bc414f809b04690cb63c688f914f90ca61f8852e815b02b435c42db8eca) (ReplayFast.packedGroup 6 0x20440228c67001101be0058ed515ee2bc4008800719ee35b463b867d022601bc05a8d311d060c5c72c83f11bea0aec0f48e090a5e0abc35a88290f0a090c3b28aed19c6109c3b381a9008a0a340fb876f00521d5c73082190d8e319c366406f9bea35b40038cf718ee044c15d81e9055e2bc405c867d00163b5457b8e830ca2061424182a11dd21e2405a8d3115da338c35a80af084e1d9c41481a90b56319c1d2828f024d002e0488011001626bc03782f30e920ad4062406f9ada024400589af15260d9c5788079002237d47418aed0dc228c4182802103061c2433b8c770bf219f405c829f0136391413b8215041e01d4348806e804326bc54982b510c22a0c3c687a505aa2064390400b81222bc454980b515da1b845188345060a002c01980c5095621b4442833c8017001c0488aed1d06396457883670c3602d44d78cf719c606ec21385571c8a319c1f08a9314621b841a28819057208f46fa800b0a3e0c140108ed3062e00446b688290b56224c3b280bf013a233c6a280250a9604340fb876f0fe609bc1338191022a3c0c32a87571cc208c463b82d2817f28c438486770bf2151a04ec7a50e2d02460038eeb013a0244576846f0b5a33dc67183e10572109c11e83f11c1237d4091851f0a5e19f463b83171cb23a0c633814f0f0a090c004804502823912048caf1016a3b4c57b8af904260e5c2f985df06fe34c40e1861b013a11bc0038cf70572048c42f83f11c123bac18b8e59002237d47418aed19c6109c2d686e114620f84633823d0a3e053c297878504861d9463b867d01720a7c04d83ef0252076401c85b5008a19c414681db0cf207dc3b787f30a9e351429e811f044a121c24288db02b60e4407f814d089235b4048409d95e2061457c409795ee3b5417580a48123391418b8e59008a20447308757025e09bc1338191022a3c0c13582e103cd00460088aec804302d454989af09910046008802102163bac08b8af51da62b0c6b68af10cba001c213808d1bea3a0c67b8c770cfa04a408982af1a620efc67186b50ece319c41481a90d9a16ac1d280d901c63914016c0d9046207cc0874021958635b40108af10022001c2138117011a37d467b802d1dd6024404b8e0907e204ec27582bb03d214bc63b867d1a62338c35a83e118ce20a40d486cd0f0a0114363829919ee338c2138c670d9a37d411381b71d06351427d812b0ede02fa049ca31013a024a05fcaf503e6071c177409d8c0a19dc36e409795e2045c0088021005a010a049c22902f902460468128805b2a4c5d0875b01da037c51886e1135e1bac557803b0b6e124c0168a7d065a1e943c986050cee0332010caf1022e004432e800719ee2b0c0108af5022e0044578802d158635b472c865d000e109c0468df51d0633dc18b8c77020619f408982af1c1234c41df83f119c61ad429783e118ce20a40d486cd0f0a0a7402282370d8e07dc113876f1cc2082c3ab81670272079a010c10b15ea3bac04880210216061457c40219c8a35b476984271a620082048ca93158603b406f8a310dc202345378a710f7a18e42a3402d811a04a2008c007084e045c0468df51d0633dc5788ac31ada004406e867d15ea024419d8e4500aa3bac0498ed301720a7c04b8d3119c6090416581bb18ce07a42d683e10d6a06a44148521021a01943b28c770d9a08c40a3876f017e0b8c3dc81ad005a120c3634093822e2bc4008809100aa391406e833b15ea19f45618d6d000e109c0468df51d0633dc05c829f012e34c46718241059606ec63381e90b5a0f8435a81a9105214840868065012631dc36640939dd637d411881470ede082c17181ad00861b1a02aca93011a26bc557803b00aa02e414f80970b6a01dc33886770f49024608b801115ea2b0c578800701262be477580b9053e061404b8e090121024e0498ed3022e004457a83171cb219f45618d6d15e2001c213808d1bea3a0c67b8e4518ee02e414f8d31012e044c15786b502d6338c414818518ce3ba406a40978dc2023453882130b6a1a92049caf515862bc400380b5012637d45618d6d000e33dc0088af515e202d406d81e91a8a0c5c72c80ff01ba1a5c33e8427011a3a0c67181bb18ce16b415c83e10d6a053c01285ab074a34c40cd84f101b208dc0f981f70ede082c63b810303aa382411383f11cc202743ab81b481273bac0218e0901230fc46fa8d6d19ee11bc2d682bb03d214bc2758af5062e39642138e8319c60f8411e88290f0a090c69881a9008a050472240119586023408b8af100221d7c33c8a310dc219c422e86df032a02e413a4011811a045c5788ac301ae2bd400880911dd63b4c1b68d6d1462001c2138df51d0633dc0c086a703f629bc7228c6702760ae400581e90d6a31dc36788290cfa00942d58d31074a043467186cd066d02465498a310dc226bc55785fd00aa19e43af80b90125004600881170ebe19e45618af114621b84046867108ba1b7c0ca80b904e9004604b80111dd6035c7698ac3022e37d474186a71c8a338c6b6800719ee002c0f482b902760c5c21383e1047a20a42d581210121025e57880d7022e28c40468a6f042607ec0c086670cf202e4049401181ae3b4c5618d6d022e2a4c5d08af114621b847418007135e0d9c2fe8345012e19e43af8e45103205b40cf8ac3011a00420cfcdf519ee)))) (q (q (ReplayFast.packedGroup 6 0x17c0048af70046095413f8af10ace0b9424a82b1007200fa02fcaf90872218409f84a30622070410d80730152063c2cb815502a6017c11a84030a8500e604d803880bb023467181bb15da109c2ab80eb105235144798e091d061e3463b808718ce20cc0a28817053207cc7228301028e1dbc1a480908003017430d80010a8e2bc202ec0011526002457a8af1053e09dc10a81f915f200545768af100ba00043fb87f915260a7c13b821511e609d43bf885f155a2a9c4d0893105920b5a02eca9300022bc414f8277042a07e457c800915ea00540008af1053e09dc10a8aed0dc21e7454981f915f2002457a81cd07c61b9404e401580f21b9435c40019526002457a846315e2000430d80150d1a073414f862f026a09740d386b906e6087c16c84b307f60fb2017c6e501a5005657880010c362bb457a80090f1a00bc57c8643026a1b9435c40019ada001c67b8ce303762bb4213855709d634c435a88290dbe1b84549802900122bd42318001042a096412b868d03f2073457c85550ad60b140ed80f707c206a400a82e91c890056704800719ee338c0dd8aed084e155c2758d310d6a20a454982150dc21b7c12b825903f22be42aa8c6707c206a441980090ace3b4c77586a504063a0c33e8119002a31dc36682db1c8900065788a9300122bd403c805d00ce017457880790012190c35c80010dca1e941528af880cf07e457c86e50d720a7c13c405d95e201e41418a9311e60024231808d0c2e09540338af90dca17cc02e88f3011a002457686df0dc226843c5878d0fe2027c15b405d8b621a341d381cd01360e6c29e87c9049e09440bd803d076603dc0bf843100ba0e1a01fcaf7068609c42d44029801200a40468331066a2bd4578823f00f21ae201ac0350c0e1122014c00906622bd401486b900f22bc2014c02900120cc419a8af5007e2bc404e86df15da2bc414f80090dc201e404d822d030e1f2457c8a310ce219dc010403f8c3618bc578402980120cc457a80290d7201e457840299daa2bdc00481711ada001c576842719ee338c0dd855709d631dc3b3823d1052058433e8331066a21ac7048af51d06020c04b861715e23514036809d106634c405d89a118ce1b3414c881703e61d94722818d028e1dbc01481ad02be355c6ac81b70ca60fc43df85cf007e02aa05dc27f1c12338c0dd855709d631dc3b3823d105220cc578829f066a0cc43248d4515ee008c76a867d1d061b4404d8125015e08b43e48ee9024e205c63383c481573bac197409f81562234162409d8c92209204bc00906620cd411f8af08123024457c408380120cc419a861b047e2bc2017c305010600bc0be40919dd6025a03fc0510a2501b66a28cf719c602ec3b382088083046c020838300d900260048af480df2be41bb849502ba0c84149402d817214ea008c29f04ed002e57686790ebe18ac005400980220024479802d0f0e01bc03f851b137e26f42dc89a1085501fe57c800700220024016806f00fe2bdc1758ed51bea33dc63b81130576338c3b382af15da109c11e851f1dd619f4741809115e200b4008800900de01fc02c8af6812338241f8852f1c8a319c0a78785097a0cbc0228d3103b101fe57681930fde1c1c3c388f304021d240e586e113722a9c1a885b9045e10aa037caf1016a2bb401687ef0e0e1e1c00488f300222bdc3708a31018a12ac22a806f032623cc5538a67045e081c084406f849a1afc4d0842a805b37d46b6800719ee01bc004801100fe31dc08982bb03d20abc69886b5105216ac33e8439135e3b5457b8e8315da338c213876703520e94048885f1bea001c0378009002201fc63b811315e234c467b8ce30ece35b4576842703520abc35a88291c8a043432883a5057607a42d5829f0cfa10e44d78ed515ee3a0c63386cd01b208c40f981470eca1dbc01481ad1a8a07546ab8d59036e1efc01f802d1dd2279c4f489a104c221bc34188b6812338241f880451c8a319c14681f310221b343b281470d8e1dbc0d6802880ff2bc4109861b001201bc0088aed00fe17fc57b407f817e01fa037c09d15f22bc40488d6d1a62001c67b8ce303762bb4213855718ee1d9c0d48df50cfa319c36680d909d608f441483a5057607a42d5823703e600446a28af9092a008c05c8eeb1d06391408881470ede082c037827c813b2be457880911bea35b40038cf719c606ec57684270aae0aec0f484eb18ee1d9c11e88290b5634c40d483a5053e02e433e8af715261b845188c670d9a027410a878b0f1a09dc3008674813b37d406c823715ee28c43708a931da6064c775800911e6004474181cb0b5e2ab442f82cd1c8a263401682111dfa3bfc3fb8a25138a094c09e4091853e02e45768193001223cc008861b042604d4094825d0a8e18bc2da8195034e1ae4072800115ee2a4c3708a31017e03d42fc800b0f4a1a343528151030226e440f8107086a10ac50f822e80df06b436381d508460bfc2c282bf107a027c150400b82e62bb2004c011000e33dc578800b15ee3b5403780b500b231dc33e8113001101d604d8a4710be1e1c38381930bda113437187ff056a21840ba80fd15160c9c1768b050a521d5451688a513ca1332004c46f0572048c1f88e451c120c5c72c8df51d062bb4671842707c208f428f814f065212f444981f70eca1dbc01487571cc2) (ReplayFast.packedGroup 6 0x19540d686c7006a13c2011cac30045010630c81fd15e9008e42f817906f61ff406888f3056e008c4c683f50f0e1ed4161824c807f1b7c0b4402d800200b40b1403795e61e1c56180c1006e102201dcaf30f0e2b0c060840f006f1afc38c4017802e00da01cc03d002e123a017c1d3011a0642016c1bf0f5500ae0a98159035500a602880b708a1008e340874111b9008640b82310ef6204200fc50b026500561998552801f199c1a84009811202b2000caf10002013c57a400795ea391440881e280032bc40038001001e1e1c5618af50012001c02c800080132bdc16f8a93135e14c41f48af1005a032c12486f0800f2bd4007802315ee26bc0008ac30f0e2a4c01083e90012118c578836505e6026c5238aed0e0e028c05c800711fa1bdc15a87f10d02011c082841901e21db412d8028800f2bc4003800115da0a7c0118af70dc21fbc3838a930f0e2b0c1b2800f135e026c523844b0426005400f823b0ed20be435984d480531ecc11240238002008c0038af515e202d40f6800f15862bb418286f700e9008e5788af50012000404d800f148e1e1c561802300f20b9423185670946128421281f5045a00f4289835d0d06217c46080f880472bd40048aed00022bc43f787071586003c05a878710c22a2c54785670436142c576885f06a2065c3b0875d06a90086000800f00122b0c3c3824515ee159c06389a1155e23cc57a82e50b7e12bc285802b11462bb43f7809e801f2be40078af515e2005630d8213004200040048aed0d462a4c3f78014804308cc57b4015853e084c253861b01720e5c01c802f0736070c26a81dd072a091c2d4400f90be002457a846300022bb43f7870715f21e1c561800f01660cac2c28af701461b845788651047214c421185b10d6e15ac2b686470c261d8c020802101dd003e578800115da008c0078af70f0e2bd40518af90012118c05c829f0136005401c84ab11120834084825b04be0a0c13f83ad094608840ee82510b5100862188020801f2bc47228af5062e39640b8800719ee338c0dd8aed084e155c2758c770ece08f4698814f02c2224c57c867d1d06003c048876f03ee0ba463381d8801f002457a801500f20b9424a86e508c6000457680b901460f942658843001e1dc4255825f0419008e000800900232b0c15b89a115da1fbc383819710fa01aa000caf100122bd4008861b000202e409a862f034e069419f86b880432be432b866f02ca1ea2008c00900022bd4578801115ee0a7c05c85670906072401087c4802335b40038cf719c606ec57684270aae03ac4148d4515e20044004800105ce2bd40b88e8306ce19f405c829f00462bc414f80b9002226bc57686e1152601dc21c82150f1a02342da8781146200ec02a8093052a01c2011c18509063ba463b81c90f8a01b42908c67078a09a415680230ace0082011ced3014a3914029402180f201fc05c832b05ca1e4421286b90d6e02741b180e68023000457c858500120cac008818b004212a406184a315e22bb40598af715ea042444486710dbe005413a402180222bc4004800115f2161457a801503b90046578800115f22bd40c2808d15da00240008af901662bdc3708a930022128c2ce82cc80230024578800100fe2bd457c85850dca01e41b5817a800302e457a8001072e186c003801115f2291c0148aed00122bc403c80b50bd6084c57b8a93135e18bc2818547053e026c0ca81a701a605bc11d876906e6169417c86b3058e0e9c53584b880032bd400083171cb205c46b6800719ee338c0dd8aed084e155c075882902c238240088c7700da20cc14e867d1a8a3ba474180af1c8a0504468881680232bd40048af1002a004430d862e802300240b88d6d000e33dc67181bb15da109c2ab80eb1052058457a800115e201e400a8d450dca0c5c72c8e0908c63a0c0118af71da600442b6856118ee0a7c04d876700da34c401c87c907f220cc14e817b030600f41d9802115263bac4d783050b4e0ad446782651506023432140218042160c10e40218e4e0084278830b0149008628b82a704fe03ea008c0231ada2bd4000802918ee2bc403c80090dca0a7c04d87c902f6060c18b8e5902e2001c67b8ce303762bb4213855701d620a40b08e0900da20cc14e867d002a15540468af70dc23a0c51880111dd60c14010402395ea00a40048af1002a0ac42c1857b0ace008c17280790be61b94231829f013600e43e4817b007a144c1ae8683007e09cc02d841b013100fe2b382e508c600f41ae885f118219b2008ce0919ee338c0dd8aed084e155c075882900da20cc6a283f118ce39141e2830e800300240008af70ace00a400881a715ea2bc401f800915e2004400a8af4807f2be401f86b7034e20fc01f81a513420a2c03c86b90b42101c15e8416807f01e4212401180022bdc01480090022186c19140118012000457b856700522bc402f800715e200240008af70ace2bd417288f3005235b4046861700ba004414f8277041e019c57880090052000457b8d6d15ea017430b82b10af62bdc24a829f0ace008c17286e50072027401f803d016209ca033caf90872218409f84a30622070410d80730152054c0c782f102ad017e2a98555093e2be411f80e90a25004610a801080bb185c046800902e2001c67b816115ee159c01182e511e609fc12c867d00ba)) (q (ReplayFast.packedGroup 6 0xf2c070835c803f005c576401b95de2b0c4df89bd0b72005c576401995de001c0218af0802b00cc5774005800a0062008c44b000b001457740099072153c0988008801b051c57a4007800e2bd2005c00115e60bcc2f785b8800f00045798aed000e2b0c00b4007800a2bb4019800115e61e1c67b8ce30376109c2ab82bb09d20f8411e8d6b105207fc3f7870715d638240068ac311e6000c042885f014e009400d802107323a0c00888330ffe39140058ed50532205c03280070eca3b5457b8af91dd60bac015400d806633dc67181bb15da109c2ab82bb09d2000457983e1047a35ac41481ff1c121e1c014808d001a20cc72c8317053a005438383f115d6000c36086bf07323a0c14c88170c6a00bc3b78541004e28c43708647003e163c39785cc80530c5c72c8aed0066000467b8ce30376109c2ab82bb09d20f8411e8d6b105207fc5758e09000602141cc8e8310660a7414c88170c6a1dbc7228aeb00063a0c2a0800115e61afc36083f1102205040968eeb060e0c1438580291da9009e57b8ed505d6009c097812d0521009e09b8026805f3ba4025402d85fa033c0fa87d48057152c1688008804f09bc004400b838a002a012c001000a00da010c005000200ea006c00100660092004c00d0012047200fc00501e500760028438803700041a3401780021c6200ac0010af1004e010818c801b0034017400180022baa007cd3104810036080800995de00160068aea8007000c002878715dd001601a8af2800725d44bd80bd19c606ec57680090bee000c6fa8aef1a6200d400d800d018206e45798d6b19ee16b402481230d7e103c0f484270d6a058c1cc8c7710ae319c57b8ed5029e2bc46a281bf04d2036411b867d0b562bd422b81f3001e25ec4bc897515de003401a8af30d7e0024576816315ea06fc57880c1081e2bdc4b680bd000a25d4577897b001a2bb401a80c115e61afc2078af712f200240b18af508ae06fc578870712da02f401b84790136022c18d8931007e122434185e100dd00160c284790136022c18d83930bea122434180051155003e57c8ee9155e04fc72c81f71c8a12dc23c808b063607bc118883d0e9e39840de827d015e050a002c11907be291c037400392ea25ec0ef800315f2218400281df00062be40048ba700262bc4576856712ea25ec430837f017a2bbc01a85af07aa058c0df831a800b1fec57b40038026077c578897512f225ec4b680bd15da2bbc01a80c115e61afc20782b30fde058c57b8567002a001400781cd091614240018aed12f6058c0df80bd03120c6c0bf400395ea06fc04087cd02fe000c013862d0e960aaa007c1df00262bbc01a8af312ea25ec57680c10d7e103c57b80150ace1fbc57a871d001e062414d837706fe007c160400f95ea00242fb81df15e2004c577803515e625d44bd8aed01821afc2078af7002a159c159897912da003c039813f002d003e01a8af315ea1c740ef801315de25d44bd8aed01821afc207800502c61c1c3f782b300122bc422c83330bee02f4112843b02fe03dc016803f03b605dc22181a0800b2bdc2b3803515e62bb43838aef0fde00140eb85070a160704099800e802f1cb40cc82c706dd00561728af4802700240ef897512f6128c53d80130b5e2bba009c37f15e2116419985f712f225b457b8567092a127c2508af9155e2bbc23d8af5019201f41e7839302f61e8c01e801700720b1c1ae8683118222ca004caf1008a2bd417d86c10d7e2bd400e833312ea25ec05e8a7f14f2072c131837f09462bdc57c856705ca1234257807300122bd457b82e500e61234283822508b2111c2218057062608ac01887e2801300542ad801309ba0f6c004802a808b00d457940078d8e0fc4003401d92f625d402281cb14f229fc4bc896512da011c00e8aee80932bb42138cf719c631dc633867d03b10076576800102c603045458af30ffa2e143ff87c30d7e14a413182d70c7a05240e7814b003a20ac36a831d06a2074439b87350c89011e01a897b12ea01140e58af714f22bcc35f86c104c6010c578403f849600fc42d4045801a2bba020c11b00f500d6577800115d500ce575801b8002006c579402b80c200aa012caed19c606ec2d6842719ee35ac1f08024801b00345784029903216e2006c00d00022bcc57687070fde1e1c053401d803a2bca011c09507e6189a005caed1cda39bc19d8941128a002c33c8a37033900360008af3001a2b0c019871915d900360df8af90046026c050800d0fbe00a4111400d95ea0004579801b1a8a31dc089802315f234c4301831701b635ac075882903fe38241f88e591dd600340fe8e8300d214341868833006a000442f8af315862e1457682b3018a12ac51882dd029a19e432386bf03021cdc39787350922237201acaf71daa0bac2ff8765042e152c6fa8045051a07dc3b787f304de099c01781151e06195409688111c89008e57c80230b0a129c57c85e9037e135c241809b10de0c24026841515e9008e0008af30036351463b811315f2010457a8d310c060c5c1cb8e451d06036c6b580eb105207fc7048eeb0ffe00d40008af30082008a01acaf71daa0bac2e88ac3009201a4286809500ca1d942a58af70bfe2be41758ed51d06217c4d083f11c123bac00682b7042e264c6fa80451022051c3b787f304de099c01781151e06) (q (ReplayFast.packedGroup 3 0x5c57640099a8a2bbc00c8009004a2bb2004caeb15de05c40008d6b1a62003c00a808f0d6a20a430180690a1a148400c80631586006c0088ed515e2001c241801315ea0c5c3c38e451cb204b40c288931dd21d9400e80bd0d821afc0208263005a20f42788269004600343b78008803b2b0c00b8aec80372bbc561801b00322bbc37b830515d9006e00b8aec80272bbc561801300361bdc1828aec8037005c576401395de2b0c00f8aeb15de2bc45618787003607d400e8d31002a023c0038af51a8a180c09f8483000235ac72280bd0542018c034802d0faa143441e84f10462004c6fa874f0ace0b94231832b06c2) (ReplayFast.packedGroup 1 0x315e60004577400395de000c57b8ac3000e2bd457880090d821afc0058005030a2be2004cac3002e2bb2001caef00122bac5618e830006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000810a000004080005000000000000800008000000010100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000810a000004080005000000000000800008000000010100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000810a000004080005000000000000800008000000010100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 52, 87, 107, 156, 158, 175, 182, 205, 207, 212, 219, 234, 243] 0x804000810a000004080005000000000000800008000000010100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
