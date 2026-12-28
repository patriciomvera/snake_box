import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e6f52a6)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x11e23445883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2844f81f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xea1a432825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x117197) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1d439865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622a452889) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e639c718a3)) (.fork (leaf 0x16224447889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3746688d)) (.fork (leaf 0xf61dc3a873) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822844e821) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219c32849) (leaf 0x122894))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2c45682d) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 58 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x18bf102ae)) (leaf 0x1822c457891)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846f8a1)) (.fork (leaf 0x15a2744680d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xde1a433863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2744d81b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45582b) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xce19431823) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2744a893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x124898))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3945686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1857032aa)) (leaf 0x1622bc568a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2444688b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b232463889)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca19422825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x19222424809)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1021842e859) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da394628a5)) (.fork (leaf 0x16625449883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1662ac51883) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023045f8a1)) (.fork (leaf 0xf21a432829) (leaf 0x123896))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2844e81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 60 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2bd)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc217c2781f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d636c6584b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844f891) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e434859) (leaf 0x130830))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822e45a839)) (.fork (leaf 0xe619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2644b893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x6704e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e2844f89b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23746d89d)) (.fork (leaf 0x18624c41803) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x181efc2a8)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15626c45883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe21b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be27c4b88f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22644b889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x18620c21803)) (.fork (leaf 0x1d22c454889) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1be17c2781f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16228448889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61d439863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1101a1) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2744d81d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 59 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2b5)) (leaf 0x1e22c457831)) (.fork (leaf 0x10915d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ce394718c3)) (.fork (leaf 0x10f18d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1a433827) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b62744d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e43b869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc5588b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xe619431843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61cc31853) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x5602c)) (.fork (leaf 0x1ca2b452825) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc758af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12622c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2c45782f) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(start h 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1887092ac)) (leaf 0x1622bc56831)) (.fork (leaf 0xc21742a84d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x13e2744d893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xda1341680d)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc39853) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc7c881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x18e31461883)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be36c6985b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xda19426845)) (.fork (leaf 0x1622bc558a7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d639c718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19a32c4684d)) (.fork (leaf 0x1021c437869) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422744c821) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b4558a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1722d44c839)) (.fork (leaf 0xd219431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c638a7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x10f1c5)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2844f88f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19224444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2023c440871)) (.fork (leaf 0x17e2bc5382f) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1548f8)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19623445883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x17e27c4d897) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x17e2ec5983b)) (.fork (leaf 0xea1b432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422644b889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3646b897)) (.fork (leaf 0xea1cc32855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12620c09803)) (.fork (leaf 0x1d22a452889) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1111b3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16224446889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xee1d439853) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10ea1b)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d21a433865) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422744d88d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1ec3585b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15a2944682d) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 59 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(bitC h 24 1 2 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x18ff1862e)) (leaf 0x1e22c457891)) (.fork (leaf 0xfa1742681d) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d639c728e3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433827) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1b62744d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xd619431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1161ed)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2022043c841) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2fc588af) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15687c)) (leaf 0x1622bc56891)) (.fork (leaf 0xba16c2681d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x107131) (leaf 0x10d1df)) (.fork (leaf 0x19a2744688b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1dc39857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1021842c851) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da39452865)) (.fork (leaf 0x16626c49883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635469853)) (.fork (leaf 0x1e61d439833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21a432849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x104a07) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x20230440841)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x63e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfe17c2d857) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a32c6288d)) (.fork (leaf 0x108a0f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d638c6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e42c839) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac31823) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x72064)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e2844f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13224444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xea1cc32863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(finish h)⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1558fa)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742d84d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1d432845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3646b897)) (.fork (leaf 0x10c175) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1322240c809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722d459895)) (.fork (leaf 0x1021842f85d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3a472865)) (.fork (leaf 0x340580a012223846010) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15629c51883) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x118a2f)) (.fork (leaf 0x1d21c434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1101d9)) (.fork (leaf 0xf61cc3583b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b9)) (leaf 0x1822c456891)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11718d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d636c658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde19c31827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1762744d81b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43a859) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61cc29833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x5b036)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12581a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18622c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1b23542c855)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15787e)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023846f8dd)) (.fork (leaf 0x19a2744888d) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c63857)) (.fork (leaf 0xee1cc2b837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b45588b) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xe619c32863) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc31833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61b435863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d639c71863)) (.fork (leaf 0x12223c46889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3346284d)) (.fork (leaf 0x1021c437831) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c22844e891) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21a433865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x15a29416825)) (.fork (leaf 0x1da2c45688d) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1ca19431825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10d197) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a453889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1151c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x154878)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xf616c2581b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13623445883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ca1d434865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1d439855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11620c05803)) (.fork (leaf 0x1722a452889) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14224446889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3746684d)) (.fork (leaf 0xee1d439863) (leaf 0x129822))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e821) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c32829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744d895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235464859)) (.fork (leaf 0xfe1ec3983b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x620bc1682b)) (.fork (leaf 0x1da2b45288d) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 59 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18c7112ae)) (leaf 0x1822c457831)) (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744680d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xde1a433847) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c54869)) (.fork (leaf 0x1762744d893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c4b857)) (.fork (leaf 0xee19c2b837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe61ac32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043e841) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2c45788f) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x185703604)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x102131) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x15a2744688b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4781f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22844c889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be35c69857)) (.fork (leaf 0xf21dc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d459895)) (.fork (leaf 0x1021842e851) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da39462865)) (.fork (leaf 0x16625c49883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1c62cc51883) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d21e434865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c698cb)) (.fork (leaf 0x102a03) (leaf 0x106605408))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2bf)) (leaf 0x1762d459893)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba334658c5)) (.fork (leaf 0x10116f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e434839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x6a054)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ca35462845)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14227c4b88f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc5582f) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15587a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19626c45883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1101c7)) (.fork (leaf 0xfa1b43284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea19422825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c63857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12222408809)) (.fork (leaf 0x1d22e454889) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1722d4598a5)) (.fork (leaf 0x10aa13) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1a228448889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61d439853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023f4768bd)) (.fork (leaf 0x16629451883) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21a432829) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422744a88d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf61cc3585b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 60 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b7)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc217c2d857) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0x11218d) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1bc33863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe619431823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5a034)) (.fork (leaf 0x1ca2d452825) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61ec35863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2bc558a7) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x188f0a2ac)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21742681d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1181df)) (.fork (leaf 0x15a2744888d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c63897)) (.fork (leaf 0xee1cc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1722d452895)) (.fork (leaf 0xd619c32863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x19631461883)) (.fork (leaf 0xda1ac3182b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17a2744681d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c4578ab) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e62d459893)) (.fork (leaf 0xbe16c2781f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d639c718a3)) (.fork (leaf 0x11018f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3346288d)) (.fork (leaf 0x1021c437851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x1822844e891) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xda19416825)) (.fork (leaf 0x15a2ac5288d) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f22e45a839)) (.fork (leaf 0x1ca1a432863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2402803004003004)) (.fork (leaf 0x15229c52889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1111c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4781f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023e440879)) (.fork (leaf 0x1de2fc5788f) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1816fb2a8)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1b616c2581b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15623c45883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e634c59873)) (.fork (leaf 0x1be27c4d897) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xea1b432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722644b889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be3646b857)) (.fork (leaf 0x1ea1d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x14620c11803)) (.fork (leaf 0x1722c454889) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1141b3)) (.fork (leaf 0xfe17c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da39471865)) (.fork (leaf 0x1a224446889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x110a1f)) (.fork (leaf 0x10e1a1) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe21a433849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3583b) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2f45682d) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 59 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 24 1 3 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2b3)) (leaf 0x1622bc48831)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e639c728e3)) (.fork (leaf 0x10e18d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844f89d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x106a0b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xd619431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1d239c71867)) (.fork (leaf 0x16a2744c895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec39853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4f01e)) (.fork (leaf 0x16a2b452825) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x20220430841) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2c45782f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1568fc)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xfa1742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1101df)) (.fork (leaf 0x13a2344580d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1dc39837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x16a2cc52895)) (.fork (leaf 0x1021842c821) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ca31452865)) (.fork (leaf 0x1a62cc49883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61dc39863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc7e881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21a432829) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2744a81d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021f43a85d) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762d459833)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15e27c4780f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3346588d)) (.fork (leaf 0x1021c43786d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844e899) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1422741081d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1a432863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe21b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x114a27)) (.fork (leaf 0x1be2844f897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15224444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2bc5582f) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x184f022aa)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xba16c2a84d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13a2444688b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a232463889)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca1d432825) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10613d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc39857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x15222414809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0x1021842f851) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3b472865)) (.fork (leaf 0x12e25449883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc31833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629c51883) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a432849) (leaf 0x123816))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61cc2d83b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 60 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2bb)) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d6394718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62744d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43a839) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822e45a899)) (.fork (leaf 0xe619c31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a815) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5d03a)) (.fork (leaf 0x1131a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12589a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4d897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14624c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1578fe)) (leaf 0x1622bc54831)) (.fork (leaf 0xba1542681d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a473869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1dc33837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xba1540e815)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xce19431843) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x124818))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3946686d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021fc3783f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc5388f) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e62ec59893)) (.fork (leaf 0xbe15c2781f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e639c718c3)) (.fork (leaf 0x14224447889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19a3144684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14227448821) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622b44682d) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1101b9)) (.fork (leaf 0xda1a432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x110197) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a453889) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1181c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e2844f81f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x251c4f244dd86be0d9417344c9a04a40d21ffc3ff1cd5131e1ff8e6889770ffc73344b787fe3992257c3ff1cc50e261c48d7a895b0e246bc44ab871235da253c3891ae912961c48d72874f0e9c6b644a3874e35aa250c3a71ad112461d38d66891f0e9c6b243b7876e353a246c3b71a99122e1db8d4a89130edc6a44487876e351a241c00b1a7d12061e18ce888ff0f0c673447d8786339223dc3c319c511e61d48cc687770eec65b4477877632d21dec3bd19510f161de8ca6874b32641e283a51915115e1e28c8688ab2d8447a445396ca18e2228cb610c4905d65b1817485c70b8c5ba444f962e19b4435444d813a111621f812088870df416744358eea202a215c8110ebe1f4a211c007115a21c446b441185fa19944a98658880339f473f82f785ee2dc21ffce5f000239821facd510ece354a014c1210052049a1f8ca43148a0b820e2c1c50fa900be198802f06710efe65f8cc1077319bc5b5409f813e2db21dbcd4305fe35121d3cd610ef2358a1d0cd51177a354a1cdcd7d1afe067e0cf879716d10e266b783031ae1037635680dd16dd0d166978d2d176e340a089c1111a31002e0058d291a32062400583c1078634a40898cd919d233ec00583c3075234a40898d2b1a1e34446818cf719ce0fc466b418999da2ecc67741139a32333c5d38cd080170fd408983c319d60f0466e83bf199a0eec65e818907120e6c1d083a7068a002c81990311899002e0058c5a868b0d1463443a7876e31ca1d0c3a719010e6e1d08c9087130e246504189877232ba089c3c307820ea41dd83bd19fe34046768cef19d2336466d8ccf199232dc6548113074a0e6c6448c8b190a31e40c48c7682273264649811287eb0f0c1e083a91a26345468183cf19f633a466d83f1998e32fc5d08cc0879f340c6768baf19dd0f161e28c7505f631da1e2c39b18f10f0e66f830119c10f061d483bf19950ea61e083c307520e941cd8c9b193a32546448c8b190a31e40c38c7687870ef465543c1877632e21dfc3bf077a0ee465643bf877632ea1decca3000632921ddccb105fa32ca1dcc3890752327a1c4c3a10712323a1d0c3a7074231fa1d3c3b7074e31c21dbc3b7077240c48178c4a8773002c62c43b7868a319a1d4c389074a32321c4c3a1071231f21d0c3a7074231ba1d3c3a7075240bc8168c488753002c62b43a7868a31921d2c389073631ea1c4c3a1071231b21d0c3a1074a40b48158c46874b002c62a43a1868a318a1cdc38918d60e6c1d09029204e310a1d0c00b18a10e6e1a28c5e87130e241cd902b205231121cdc00b18a50e26630834596c63172005cb5f189d00260048bff00150cae0048bfd00150c9e0048bfb00150c1e0048bf900150c160048bf10015001e0048bd5001500160028b91000d0c0e0028b8f000d0c060028b8d000d000e0028b8b000d00060008b8900050bfe0008b8700050bf60008b8500050bee0008b8300050be65b28b6116f90b9e5b18b5f16f50b865b08b6516f10b3e5af8b6316ed0b2e0058b5d00110b260058b5b00110b1e0058b5900110b160058b5700110b0e5a9800a85832d3400542bf9692002a15ecb4100150aee59f800a85732be400542b79442002a15aca1f00150ace50e800a8563247c00342af923a001a155c91b000d0aa648c80068547245c0034293922a001a144c913000d0a1e488800684cb243c003425b921a001a12bc8db0005092e46c800284932354005424391a6002a11ec8d1001508ae467800a84531e2c00342278f0a001a10ac783000d083e3bf800684131df400342038d2a001a100c693000d07fe348800683e71a2c00341ed8d12001a0f1c685000d0786341800683b7193c00141c78c96001a0e1c649000d06f632380068377191400341b98c86001a0dbc63f000d06ce31e80068333182c001418d8c12000a0c5c605000506263018002830f18040014185800e17fc0024183800e17f40024181800e17ec002417f800e17e4002417d800e17dc002417b800e17d40024179800617cc000416d800617c4000416b800617bc0004167800617b40004161800617ac000415f800617a400041598bbe00220a9c5dd0011053e2ed8008829b16d4004414b8b6600220a4c5b10011051e2d78008823f16ac004411d8b52002208ac53d0011043629d8008821314e400441078a6e0022081c457001103fe229800881fb114400440f1889a0022077c307000903b6182800481d70c0c00240e986020012073c2ff0009039617e800481c70bec00240b985f2001205bc2c7000102d6161800081670b0400040b1857a0022057c2bb001102b615c80088157062c00240a983120012053c185000902960c08004814705fc00240a182fa0012046c17b000902260bc800480ef053c0004075829a0002039c14b000101c60a3800080db02dc002406b816a0012034c0b30009019e058800480cb02bc0024063815a0012030c0ab0009017e054800480bb029c002405b80da001202cc06b000900ce0348004805f019c002402d80ca0012015c063000900a602f8004804f0174002402580560002011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x6241de40c399da030c67747cf853609ea327cf210c9e3c8a3e5cb6f111e308c44947c796d619b458b876710c1072e0e58b6881a7036406982ce8f77228c33686e68f7336c440c8db288cf119c16745c78012171c2f04435902210d23dbc5390412205417c47a395de1e865608c3315711d763ae8c9688fb11f469045878b0e3fe23cdc5871fed1e5e23e8d22877f0efc66147378e6e334a3c7cae715811e2e1868b708f132db404e82a70e951e1e294851b16fd1e167ea8af11fad1e0e76783671da11e0679089b31e451dfe4f082570d791df619880e706651dee413820d05f21dce00282e68edf391414f8e428edb385c6f98dfa8ed72304446476986722e5419a476581b6173c13d476382e22db23b0cb11161a2e02361c55d13c918364d789ab170116ae5ba82df0b0a1252241c525032a13ca23fc79b0f460b8214fc8c516de0a7c5b6447996de0a0432143ef844a088c16743cf95de16aa1e1c3ef13662dca1abc35716e10f063d987b505c10ede5ba846309f612521d4c2fb0c190e9e3d787a705c10e864a9894f05c10e260928ba50255044e1ec83d516fd043e4f18c3713bd002e1d0876107120e9c1dd8d5f076e11fc23c800b07520f041e18d3f1a5a350467683cf021e33bc69786c31981043e6638cdb022633b46968ccf021d044e6748cd719ce33f468781131a4911e623c8cf709060d14685447f89060d1423f8d0f1a4e002c6a04761873636221d0cd9d1b361d846c583a11b191d861dd8d5b094612b4246c39b1b0d0eee246876108fa349c1dd847f1a211d8669e847d1a42346469d8d2f177234b223ec3bb1a1a342c1e783bd874a33ca1ddc3a508f233e21d2c47d0ec21d8c1dd83bd0eba0e923b1c3bf19891d8639b8cd48ebb324c02b8c94800f39440038e528eb73a2c0028e8c8ea73a644988e9a8ea33d6c2208f5c8e9f2dd47e585111f99161e7fa85871fe51d3680a832b202d120680e8009203d11fe23c8cfd09021cdc1e08cd888f311fc3a683bf08f11d3639b8cd6873735f41cd8b6f0f6e35fa3a5c22d16d91cde667809f19a11cd66968d2f0e7e1ce417c47338c261b8a398c30105cd0c7e176831f05991cbe30d87d48e5b1dd4404431380020c4c16a82cc899b3eac2668fac8e431a6c309860c8e3f256433186588e3b1de404f822c8e371a6434d82e08e3316ac170423f90be2daa104c8030412201a11ccb6d046a08b404a82e7047e08e45bf4717812a0b9a383c20d03911c0e5b68233045a02840ba444386f2110a11bc23716d91bd655d8c251585161e2c38b748ddf0f1c07283cc8dbb1f3c5b4419f833e1e845b746db8e4a0be2076c339005e2dd424e849501da029c17344ff89ee13fc5bf46d582e208b2369c4c109860b9a367c0c501920b3a365c47508e60b3a0a5c005029a052c18446c789ba0cca138c27104f62f4c44c46bd92e22dca35dc58508c615ea356cad715b22dd416f83308d4315241e486959386272417c469389ba0d62348ca3d15711a3e5ba84c302b61262346cb7309de25c417184548d172dbc15086898322167a343c7c1039e2f140e445518aa2152c13740d58132035409343b186da0ec202bc05716e11a163a08743170117564b385d48bff17342ff88a916dd1a0e2e68b6f0d5622a43c888c5112119f649182e08cdf2594337467b9ff616947fe466f9246278232bc69f13d51956352896713c1194e4058c0510111946454888e8c9f26ec4db82f88c9728ec51c82e086ab0d545b846499b6e3732323c7270e5217ea322c97916e5190e1388b6e8c83134c5bf463f8eee29f231ecfdf060e3f8231ccbcd04e118de5b782990bcd18ae4838a7c87bb3c841ee8f228c4f3eac7d68aa115460be2312c2a70255185e17c88eb12f1183e1b685748c172e8c09246098f2a2afa303cef31e1118167b483051ed517f67ff85fc8c072f9c2bb460188c615c22ffc5cd16de1a743c885d68bd717ac80445fd8bd6401a1d7c3af16e511062208b708b5f1e3c3bb85ae8bf72cc45958b808bf317dc53e8a9d16622e022fbca7f18822a0a2fac6990cb10ec62c28572875f0ebc5ed83b08be71e4445d85f19026202a2f7c813102e2e02262cfab098a3eb22f6cb690fc61fc43e745eba0060c9c80245e98d4a1b8a2f3cb6f043609ba2f2c795158908560ff821505f1178e4018c1f1009177e10082f88bbb2da43e68c1f0f95176e24c8bdb093516f645485bc84e709cc5b7454f8a9e2dca137c26f16dd175e46088908bab259417045c996e20d645ef83548b8b249c55e435986b22dc213cc27916dd16d65b488a90f3e16d22dec9fb0d561b8a2dacb690c3e2b5c3e645b386220c2c16745b196ea125424e80a709820b9a2a1c31b0a8516be17f88390eb21d522d6c82b105a15222d5c777100516a617f87590f361d522cfc27917a209ca2c9c3db07ae0b9a2c6cb6f0b9a088c0d7826e8b1711b42cd856e8ad7281c5058b808a9326b42a4455d93ea27b45c04385870a0e1c167454f89de25d42a4c9b105f1151655388068a870c54167453d812e08b229dc77714821d5229cc80d183a201a29bc12f02620b9a29acb6d0b3a026c116452d96522c5c2bb45278b3a15ba291c949129a0b8228cc56f0a030e041bf82ce89e32db411b8bc1046513be5b98971054625d2276c2d3066113ae1bb8375059d112621d844909c3) (ReplayFast.packedGroup 6 0x234621b840a919f0b7c2878330919b11ac465c5850af5231614c8281032209ea2c4c58916e922e635885e090c724bc4ef485793f210845b948559e5e3cc41ee8f151dee3c02429cb7313e61af2428cb6f0f2222843eb484b9f163e7225bcf7d1ea212da424cf271e75211e77e8f16908b3bf478848439daa3baa3a9ceab1d7d12be25787528edf3834711475b9bc237da252cde11bf912462528dcc87370e6c6d444779b2236a2200cd911b45001e00388571e25001e00388551dfd001e00388531dd9001e003876f1dad001e003875b1d81001e20084770922001c73a440188023ab223bc84308ee214471d48438ef6212c712477b8e9e2124707474f8e9e211c6fc474f8e9e21146f1474f894a210c6e744a5891e12946dc448f8736123c6d2439b890e0e6c6c94031801e003417d80510b6600c23a6c441142501e617e80c500fe086403c4749903e08143bd45f592c6198417e883b0cee17d2340c8cd0d0118b6466862c8e8f286447e467f968e285a31ecb47139918ee5a387488ba72d1c33f45a7968e18ea225cb450e8d10a62258428810f112c04340858b4e0212109c5d304250e961d28862878b0e9468e83c50e9e34d2243c3a5090e1d3468f45878c7a161a3aec75d0b0d217e31e885e915b1d7442f48ab9f523eea453cfa71f75227e7d48fb8912f3e9c7dc48959f0a3e62449cf851f2d22467a384c6911f3c7c79a488d9e3a3cd2441cf1f1e65220678e8f3290ff3bcc785487d9d963b8243bcecd1dc121ce7668ee290e312ac75b43ff9c5e0ffa437ce3107fd21ae7018e1890d3381470d48679bb237ba005c00b1b8921960058dc290c7347424343a590c60e9467a486399e23422240d00d090112b6805848089474034808448da0164042061c0c31b59115e0618daa8017030c0058dae8777115c6ca40c390c6123425684a301860eec6ae486388ae3662430c4571b2d120680784808bd740042f545879fe2161a42fcfef0b0d1e6e7f6879a90bb3fac3cd463d9f9218f23aecfc70c791d467e1875c8e6f3efc39b44c79eb2131a25dcf57097518167aa86050ea23d8a302c6051ee1215e77d88559dd2214e769876f9d7a1d6e2008ea8895739ec25544a79cf2129a250ce7709411d4e73984908803001c3a9875b1ce21004740475b8eb63a3a3a9c7531d390ffe72083fe891338fc244447b9c7a11ea257ce3908ed001e42884af000e38dc3b78e46800f001c72a48519c42212e70588499bea211e6ef88459b96210e6da84a59b42123e1cd8d8e890f34cc1e2439b8e9e0e6c252848f1aaa34c4243439b873636023a7cd1b0e9b33c468243bf990a0efa264cc83077d120626484810e9a406a240c48120451326264874f0e9a40623a7c481204118f631e8fdd0e9e3f4a31ec63d1fcd1d763ae8fdb0e9e3f423aec63d1fc91cde39b8fd90e9e3f3a39bc63d1fc5131e26387511ecd131e3028f74897712ec3a88f64897718147b944b7896e1d447b044b78c0a3dba255c4ab096e100474444b78eb63a5a255c7531d49129e25384ab08023a1a255c75b1d29129e3a98ea28943128425384011d09129e3ad8e9289431d4c7504491892212842008e8289431d6c74844918ea63a7a1ffc3ff09221dbc7274491800e3972244c4c709121dbc7264489800e396a23dc4bb08f61dbc725447b800e396223bc4b708ee1dbc7244477800e395a22bc4570956030c6ac84a088af0e6c6c243c5878a129c24884891aad0f161cd8d82877f11ec39b83bf08ee0f1422b875c8a33166428c472d8b3a146232fcb6f033a11e232cc2fd0cbe1962230c8110e590c7e000831e82a30bfc230815702a11cbe5b488150e5d02ee17e80bb012e01e238fc2fd0e3d1a6617e86990e3d21061b6858507622f442bc472185f61c82383cb69007e1c1a416c2fd013601e2166c00105aa117c166442b88562da2116cb6d096a12e411643838706149a29dc2ff0a7520ae35f88330821208e1e88ba5079520863728c090dd520364f08c1513d109d65b78643178e09d2400cb6b10d2302c43347ff8aee2fac2b947f98af22f442b9460b8c1604a22edc5db16e916be52085ae8fef21945b547f590c62daa3f9c86916d51f563ea8b6887570eac5b947f1800223723f7c30715f51fb61938b428bb30014490432b865617623f5c89316dd1fa64478b6e8d2f0c0434b47e792ee2dca3f2c97316e505d63bc81748fc300041664679813e2d9433c47df92ea2dca326c0030c99125624a8b7488b30bfc0a843ad875a2dca1d9c3b316e50c1618284588f1b0c0c3c647dd85fa01e23edc2fb00610c260028308893b12745ba449389262dd224cc49916e9125e24b8b748937126c5ba453f860e14fa0e9c1d316d107360e68b6880df000c03741c983922da20e7c1cf16d107460e88b688eab0bfc3aa423184622db2119c23316d908be1178b6c846b08d45b6435386a62dc23e9c7d316d11f363e68b688fb30cac5a7435b86b62dc21a8c35116e100260048b548faf22545b747d190c22daa3cbc27516dd09de13b8b6e8b3f167c5b745e185fa1962245c89716dd11f64488b6e877b22345b7418980121782061c48b018634dc1a28d2d1a5e34e43958d191a3a341c1de8ced01ba33ba061c79708fa34640c4879701860ef46848cf108f61cdc1df8477078a1d7422b8c83172e32120c4cd031a0e))) (q (ReplayFast.packedGroup 6 0x732363c33517ae0cca105c4fb0d8d081e103820b16fd05760ae876716d12bb604c87dc951b13541738aa115192b8620d8b7e95bf215c4f24add949a3e4a56dc09d07952b6633482f895a31b0435f82e0959f04845d5812287970f345ee83ca959b2dcc1d98b9f07592b1e42b89e095032a1c60e8a80957f02741e64ab38096182a558c4dd066907865b981e10cb12ab6451866d0dc52a3e5b48503151d2a9e02582e6952720d458b8b089523000c1f382e6951f01040e546c7861e1b1a546c00305f12a2e5ba82df01d92a2648387f094f71aac53cc9fb13c1044e103820b022529ce5778921924e2482535c29f14d62db2538c7910bad29be2ea8b0894d702743a545bd8c3e16f2261c15b0986127a532c12500ba04820aec15d16e9298e52f802914c31bbc173421d843a2db252fc12f0126049a27ac4f50a2d297610d852694b736c46d98205041a0b9a52cc43f013a0f1a36dc7230db5295e16f84fb066102960e580a5039929564fd89e285b30b6419c4a53826604d45bf4a1781de0b9a4b2c8c111f918062c2860087e7215c22083f313d1175e35c85d691230c0c17c486196e62c5c4e9478596de1aac3e5477b96ea1e144b2448b8d3a122a3aec7850eb9132650b8890896f132450b84b68e6f1e1439b4605942e18121fac3f510c112be4b884ae894325c425043bf87ea0efc3bd8e28894f25c4253487192e221c222bc3f508ad0eee1fa83ba87370efc1fa839a81870fd4061474f87ea0efc3a74007877e25c41fa800694a30efc1fa877b1c4512461fa83bf0921123e1fa83bf091d121e1fa83bf090d0d161fa83bf0689219e0058866915b1e1445645878f0a161a42fc78510bd1d463c28750912b132444a48938992224a25dca170975131e50b8f49098d293e2648f80949b13247c146a38d461a9c17043f18d461a9c1f84a4b914628ca524c1a3034e0b3a3b5c76b16dd1a6e34d87af11e9291e0d781b1059d29163b68ddb1bc9290e43c887505f1290621f8127024a026402882ce947f28741828b7e946b2da4140819d039528ce46087ab113128c63f28c290fbd28be060812687c30f8407482e693a327dc4e843e9806e23b21f0c3e107d22dfa516c365007a0cda515cd2f0e5634b2514cb6f0352289e14c8276944b2dbc14d80bf0f2d288e1df83f5091e1ee43244a2193ee1aa44f04a1f866628761b0836316fd286e4948a1393e62782432c5cf0779002e1fa88651436367c50c8a130015286e22b800a943307f46c544c99eee28f47bc43f596ea35446a984c907ea2daa264c15d16d10efe50c83bf0c42132250ccb69099201141df4a179e9a06f47a54a138776030a48cc91916e528460ce851f8a3e13ca502c7b91b1925665828b0114f903f60cd803481e303f407883cc87af2dbc05f8958875f0ebc1eb82e694070b841d389ff8d6e18d41d4428985122a12067c0cf019a27824f7c2f508660f424eec6b30d6e0b824edc051006b00d43ed49d9980e1b924ebc7270e522e024e9cb7305c6274633686bc85570aac14987e492432b5c2f247718a222dd23abc2e1074e1dc43ab442196d622c449041c785de1f820dec421140a2dca047c1c7037a1b8203dc08f00f50a261448a7c8b1f163c4e6c57d0af5271603f80ba92df2dbc14c896e9383204417c49659f4a22ac4b28fb51f6e13147cd8f9e937b23843f849bb9e020f1678a8f2a874b2dac3fa8c170fed0d161d28345078926e676c89b79d5e3b0a01dcb69032200ea227c8b1089d0ebe5b9808107b60eba0fecdb103fa36ca4dacf2107da3c8a01dcb6905ce234c01d88fa92d325a436e499f8b460bd41e38bef07a51d5e1f8875693333e3c7cf4993891a12b234acdb1104e36ca340c681143507b679086951e4507860f681e10fbd0a9614a82a5097d0c8e191831d059d25fe10b8219059d25f63ac82e092f736c440f8db292c3000416744bf897e25824bcce0710ea382213fc28504fe2dfa4bbc75505c11d5e17087570ea925d6150812092e73c64797407b80f61f724b8ce6d05c639ba4b7c1a904dd0bc617887e08bcf0a6c2f3496b82122dfa4b4cacb15aa2e021e1c3c305cd259645687510bd6217424685fd095925664ac8b6e92c72bcc0044961897a2dfa4acc2810d15255e56b879515de2af249bcde51bf5248e33285e092431d7c3e8491f8cc2178248ecb6f04de2f143cb46118c220ea230bcb730a9e152433586169237187439286e89233152417c88eb0fcd120e27e84828a2f145c27949178cda22c4371491596de09fc1488796922716445bf49118f1224443bc8a7c92232db42d181730f11243e06d829b02411626594858916e5243639186670dcd032e2b7859d16d9031e06380cb059d242e2818041066124261188bbf0465231610d88c492032b2456148fd91421e4444c48fb96d207345dd81d287af2dcc16e83d7076523de0d781b1088523d630a83a88f4b1ea43d282e091e710dc060840a91e314e440b88130bf523be30c83a891db0ccc5ec833691a3034c46848e98cd21c8c37348e791421e7c44c420396e619ac3fb82030fbd231606688c4832b06a40ca8b69033e1942471cb6d046a2ea411b446788ca119a46fc74715c9237616987e091b716742b788d98442087c16748d78072233a3f5c8bd11361faa46ac16f08b111c6238846f059d234e0fa81f905cd) (q (ReplayFast.packedGroup 6 0x1d52616ca83185e2a12615c2e305be2742015c02d00b20cd2013c02b004e0cd2614c12f02722d2a5c8c6e90dce2d2c02288b7039510362068b9091230f9c4e18890984b0bd42d18a5898432dbc45187ca983f2dbc41a87ca983b05743f94c1b813a2f9260cc47b1c22389a2b6c56d0ace190a60bc0750e95081e5b482510b76170c10381cc97cb0f1c5f283c8982b2dd422e85aa93a327445b94c1182ae1252607c05116e130361d58067076530265b9866d17fd05460b8815088f725c423d44af92e212ba244c971091121be4b8886e87ff25c41ff4c0196ea161422e849c97ff2dcc58b86bc95e72bcc10b8b6c912322441734bfd817e04dc093446788ce13ec2794bfb885e04f4096477b89561dec7c78f8896c72dac3368b62809f036402787da8b07160c195499396de17344c94bf98a0215ca5f9c09d16490dc61b8895516e52fc605082e680c30f4403083c686d3103c1b4840a92eb01544ba4a3596d2010451a4bef8d3a228c44c45118a2228f424a4bad94862daa514c7751036202a4c9cb6f14522eb44b7482f9b6220bc6d948ab9c26376c3ad458792e23e6c2528e111c4e11ec7578ec31db23bbc7808f151e5618142558fa311561d6c3b784af0ea6210c42284b71f223e7c7db87510b0e17ac4c985fd0f361cdc7d98f891095276e7d58fad1546276a5f6c49502bb05745b54247848e08d256ccad916e5204e40988170ad52fa641a896497cf2db414d823301421d2a5f1ca1d0ed12f7e5ba83b709f6029e053849c95b32b642a74bdb85361d2a5ebc06904652f56048812a97a7005c0088500979b2f2c5844bc5925e2f125cdc92713e62032208c83b08211966339865886af2dc41ad8b9b06ad2f2e41c883b05c114ae5b8852b00aa0d42570c42515c1284e4938a12978f0a6c48e4bc58d6e2e325e1c50f16d12f062888b74977b2e3c60088e89773027421b83c6976f2cf45b585890b0a2c524b8ce35116e38ca061c97101862ed46d340c3818636fa5dacdb11b662f2c6cf4a8d9dce3b941b8895516e5276e7d58a8d1f5923d635388f4906f2dac41a8b170cda057445187d08d6b06844ed46b1906e2daa0fdc6b10d6a0b820fbc1fb03ee2dfa5d9c6630bc12ec65618c2115712ebe21b80289757103c16f802e96c72dac58b88b110722d8a31cc3ef16ae11620fecd8d08ee2da46dd8dbd03fa367c200427396de18e41394ba996e627e43ef4af987422be25d3c36d168a2be45b945e78bce2dba27cc4f90a2d2e96000897f16d92e8e1d3880297433cac79687811e1a21125cfcaef13821e5440745e395de178a5cbc04507511c860b38720972b08043704b9188262dfa5c7c6690e461ba25c6c95d141a277a390c47f0e412e2e26b849297132dbc3218bb104ed21a64348df31bfd2d265ab85850ff107ce37281f30dc5293610d8a24943f004400b844305da10cc1e3489581ba1fa227fc4ff143d224e4938b4884e309c43f444c7898e2252250c4c7112511ee23d84a088af115c6df49718186370244aca4d112912ae5268f94894f129c4b884ab1d712e1e2538eb496bf129c75944bb9e8a12ea5adc0df16b5071631081c4916f22dc5b541c7802a071a582c16702be24bc58f452382d6148a525c69d1495080e1018b6a89172dbc460848a93b702f44ed48c58b9e2312065c835106e032a3f5c7eb16dd22e6419866511711a6e495869a86eb11bc1ba4af78c6a2bda546c4d7151928c6232836b05ae0c7a22fcb0516dd0df65188b7281fb032407e42198432037c1be882c85e7117c1bc82f306251e6641887590f321d52041c3b916be020a22ac2e308a911de1fa8476970b27dc34f89e49707024409344f189e22db25bec92f125a0b82094c1291762048a59fc2a1167d2dee285850516fd2de60868b7e96ef03443ee4b678fc20b3a5b2c28316fd2d8e3ac87d096c3148413f4b5d9e8612ea283caef0411014e02987da88e3249c5bf85091691071e23881c6897b2dd428384bd09392d6e07082ce8c3f187c31083308d3718d434d44f1853613c23eccb230fb12d662e78b1896af11a423582ce96ab232c4668469059d2d4e21d840a89c327dc2704b5181a2035c16744c98992224a5a7c48f092219240fe8d9e969b27dc4f2412b824e2e6c0954a4f9e5618165278f3f0c0924264848b6c96971b9c60086e8938320544e04b4992620ce450e8b7094f734bc696813890932d144f089f714f512de42484b6968b25545a24b47821e2d161b68b72968724b41e04b4188fa0a7c1194a7b86da2dca494ca7b0cfb24a433e4b3f80aa048a59ec57117d215da59dc6c10d7e192a59cc7b314762ae2599c9f713d52cb65b481d3173207422c4c58916d52ca63d38aef14762b02593cb1305c224b44ef4b258536049a590c19703360b3a58fcaef074e2ae2291c52312452c6e07582e694f337ec70846af8d5e29e258cc9e91822277a4e8cb1713a12c564e88b729627256c4af82e0962324b44ad89e086eb0dd4169830b038d2c3e0d8800d063600dc57e4b0b806e0cc23bec0f901f61df429b4b0786da167435d4b0584ee2eb41374b0196e20d5c5ee835495ff035c3ed4a1392a2284a57ec2cf0d9e1f6a3c9c7930c260ea257dc95115f327dc4f04af78f261c82579cb6d0b461b522ebc5d716dd19067d58fad099a1902578ce07148638223b3cb690502) (ReplayFast.packedGroup 6 0x13a42728b6d0bce2d3c6258955023a249c3574c579e420f8c79141b7836e1b8254fca99153e2e02625c0d918962db262ac6a90c2a1b8a625cb6f09c6139452e4b4f81b22dbc5a7821b16d92d3e2728c7516d92a3e55082f88fb700e43ed8347066908561ee8ef6823b03645b7811d04362db20a9c501063d047606c84e909ca04742f38b6c823b037454780d916de138c26c84e909ca27dc0a9811d04fa09dc1488b6c82a705640a9845f04ee30c42bb8b6b116e25542c485850cda1b9c371880109de08543e8411d823a055c27184d909ce139459e857d0b022d3c19a80390e5a2db208ec9f701ba03645b784e309b2139c272811d189622dc141828116d619b4371836f16f1312e27280d909d22e2242ec85d0bf92d3e5468b70951f087406c8b6f09d21394547827d04ee0a445b64a8f969e055c10e84e309b2139c2728b3d0afa2a3c19a80390e5a2db25bcc331066a03fc5bc4b4f89ca03642748b4f13ee139410e84e3167a160426c811d01b22dac3368b6f09ce037462588b704fa0a04371836f066a2a345b84c4b89ca087406c84e917112d3e2f38b6c951f139410e84e3167a16045468b70823b15f424f811d0aed2a362908a1c946b15f42c88576906f15f42c08b7e849b162424a40f3928e28345c240d98d5603645b58b1701e628044518a130cda20d427184d909ce13944a8892713d620043e88441049a1eac3f4825305020da4658424d81b220dc5b588a301e619b449387ab140213642748aef151a2b5c51b8ac481e703cc5b5866d1146036441a8b17106e138c26c84e713ee254440087d1151e2bec55b87e9049a2db451a8281189528d64a889f70cda228c58b84d909ca28d45a74c4b8f8a1b8a5a7cb0719612a3e64b86e319620dbc207833081e72dac06c8837162e19b441a88a30fa2138c26c84e709d213944fb8a8d0f3e1f1424a8917121603cc2aa8270951b072c5478c568ef731e462a467b8cf61dea2c3c67b151a161a511cc7918962d3a4b8cc791896288a421ca8d10850efe6258c79077d21fe546887e8c0f2a34303439b98960e6a3a7cc4b18f21d3a003ca8d18f2312c4b8800694a3312c63c8a508923312c63c8490891f312c247434598960d12324cc790c91002e63c800b1bae37ba2f5c67b0bd517f633d85fc993b2a347774bed98f2375246dcc791ba123465468ef089170dbc3e481ca81b3122c06c46238c4632cc19c46239402188c371448b89c6139c27484e509f22dc206ccb6d01b2255427184e516d6032c4518a5d0915216e33688a310b606e4371485b91461eec65288208917254c355894f07821fa206ccb6d16e22fb427284e30b3a2dac33688a31942139c3d580d9195627dc355892f195a28ac636852d0fd21f443fb84ef0562216a06cc5210b3a2dac451837b18ea327452e80cb063e32dc10f834f0916236c2c0857d01b20274468844d01e20a5c5bf4bed96e21394271859d16d619b445184e919720dec18f88db17d932e64fb86ab13ca32b44c38c6d0a5a1f7a149c08f0a920be414987e6996f15e45e78570996b13bc63e4ba3918218d45d14cb3837a315a658c4ef10b5244e2cb8912995f1dd41148c2c995b087410d87ca99432dc46508cab06f613a427284e300022fb446d8b6c993b167464e4cab93ee1aac4f04ca9807200c2653c091024532961b78ca3837a0cc222cc15708b132860b6817916f92fb601c80d9006120063fb88010b122fb2027c039009d327e4fb84ee993b0dec5dc4c9b82ca116264cc775041e2a0c113823e92d71aac44c420f841e08a4541411f893225ac24a811f0931325e20a890a992b2dd42be8579023a1272649c76314d518be317861099231de44014c8f96d20104646cb6902ae322e28781ca991303bc05582e6990f13744764c85887a0622641c50f065d19ee33d8b6c90cf31e46ea88668edb38043b64c038dce300c3754c81848a2db242dc85b0f761b8c10ac1b9042931fe2e787e892fb184c4be4c7d8fa208543fb4b978c2a062c0c38b970a1e0cd246ac15711a931ee5b9894713ee1f7a63ccdc7043a3722522cdf31bfe291263bc58506e615c263ac37b0b3a30c2300c5cb06e61802618cc310add31ce09f812298e300fc1b286c698df2b747d14c6d88c631ae2ce83b098d30dbc1984c6794d62f6c23e4b0b883e2c2a304cad70c1131963d587a2876f2dd416f83b698c71dbc2574c6185ce00f41054c5d96ea0b7c62e436f8c4201145b4407981360dbc03c4c5f96de0a6c5a8891c98bb161424e4c5b88c60dfc16a831e98b30b3c36785011059315e02286e291c7028c05588e295030b7c19c42af908a12da132c265055e2a021dac59306da0ed262acc4b0f722da452d8a7b169d314e70382411c1129e61228ddb1c12379453c4c5196de0a6c06d891c85630a6c0ce8281017e173413d4287850e0ac45404963941e258a49ac6ab1269313e1708b130fe131362ce8788890f121c625cced19de0372624cde71bf622aa358c25b05522a0210ec21d0d622dba307c59d0c1d311e2ce836d169131164f983a110192f6e04e8bda98872d7c7634c4191862e0261ec58508c618045e785789877294c3054c37924a24ac1704c35859e30ce04d83c698632fd42ba4a2b906220cc1704487890e0d145158d188c8b2dcc4f98644926b22a423e4933926624d43714c2f8f66)))) (q (q (ReplayFast.packedGroup 6 0x19b457f836f0dd21c0257fcb7116d2143c5b78335067e0d1c287859d0e02296457f8b9102ae14023b7c4af0ede09167038e0915e2091412087729897381c7048245048213725b2c09d087e04ac226802900d20d3c1738be507920f9c3ef485593c22cec55c484389563e8a3b6c433061a210a210c40507f61084198874f86de1b8a13dc27d04f5085610d860e83e33a9c6c683bb0186219c5f68de910d2387c1ff88711d762dc43c1887d0eda38ac2448b5f1d8e3b74468887f1fd22dbc5b48a23094a3844713847b137232747838f19111e21545ae84c70cf6181410a84d9095e1dbc3ad8df10b3a086c618836d07020dfc77b8b211e022d3c78a8f2b1e423c8c4da8c4b18ae0fac52d874f1b3e07c4297851d16ca09da675c9f71572278451086a50c9502de14d859d016e1134028834f0a0229625fac49917ea124a3bdcd031b1a33ac32480050ef513667538b711d761e0c26c4afd808224c43b48b71068e33bc57e8d0b8a022a0a684c6950c91096e12d845481d703ac3714d0782b6047a682c92d074d3406235846916a2143c3d8892d16e21f6c5ab82fd074d33fe24383d71a0533f65b48281191511e65b786cf08f133ee4f9892713c1322e5b48041191507c60f88d9e99f30e9c3d04cf7852a09e267ace2b091122461f68890884301042104cf3814a137202dc05b163533c66dd88da867b0cf41984205840a1a1a677c0c90fb533b62878b7499d7340c6c68b690c92288c4bd8734986b065c0a84443888630d216cc35f05b133a65b789e101ba0a6c2cf4cd78702335a673cb7d1441339607087da99c71d246d94c33870230ca670ced919391d9e020876699bf0a9c226433d867a0cba563c421158e0cc266ec05f00da0f2a3edc3110fb5336e220834313ca215c19b4cd98d4a2be2184c35f0611335e04c83c699ab05bc3c44cd391aa3eb2668c0d315d9333e3248de6999b1e84288c5111579332e1ac82e6999319243ad4cc78b261c5a3cdcbc115791cde7908f23136a22422fec7370f3617f2662ceb11d8522464e488908e330e9c38c4c91992208c2661ced9193a3c0208ac107022a07422fdc5fb16110d665b882e906be0d6205bc59d16a202741bf8a83016e0f1a660cdb11b66296c18088928e2f0f441e682e90e2d32fe713847a997719246f38dfa80c30f440308a1699670bb41e34c9f807e0d9419a4ba1813a2f9a5cccbc115812d8e0a18b7e95272db42ce823895130b3c541c2ed0fc10ff61fe833092d326e464e433786722e6419b48d589aa135c17342159e063c545d082151e55232e10f88d482a7054c16748b980022b42018c0370061210e1bd8415019a102a3b5c60b0ed62b3a3e3c09d159d1dae0ac8a528dc32cec4f046198b1209342b88157070917b630c85ed11dd19de3bb87988aab27cc49389ea8a8f2c8c58e8b8083f707ec27344e98cee22e2273c8c10ed6309c23e44e3946e2cd454944d98ea6210a154c8e51511096e154825b1505108620a833084e314dc30542379c0e320470442038eee16a206cc0d909ca13a45b680dd1941002646180088387070c37040d993ee036208ec779046d042e5b485ef12d1036606c8b69021622c45b5410b823a03645b484e309b22dac3368b1716c61f1c5ba8495196603645b4811d16c6138c26c87c7092a139c27484e50f96036c4a8843716ea2dac58b866d08421e542aa837b0a8e232c2058c9f04060be4138861b0216245a659c95115f62da42108795155e161436e820319652d8e08e8b6b107603645b48b63197632f65be8afa99772dac08e8b6d106a2dbc10e84e909ca32e614d80db04dd26f65ed8b6c9043186c39288209207240c4de4cb389de0be23dbc43505f218cc3db452786f6149a652cb6f174f28ac6104b7996d220443af87d48c431dd45518c2c8bbb2dbc3cf87e88a2f0dec5d3411d96da145c5b7821b09ca138c1c1811d16ea27dc63a89e0823b13942718b6d0a2e2dbc10d8b75146a0e0c4fb80d916d2136427384e9156e2abc4938b710a422dac33688b108561b742ee859d167a14b42c087df09de0be410086ed023a188422f829116f117765b485ab194a057430f85dc8dbb2da440a861b0db932961c5839d196d145e5b680d916d2138c272879f1152328c1c18b750a2e31d46554ca3843a086c3f4451796d619b406c8b6911521e7c4fb84e309b2139c27484e5155e24bc493892d16e228ac28b85210fd2200410d842b146a328c42d87bb03fe31ac2ce82f90a5a13ba651c7e90ed202fc1b0827f04e1176655085d893372df44cd8bb299431aac2f340eb83721b9a071c0e301d526e675d8b711d4e1e0c4dc4c9793ee1b8a63ccc8105cd316e4da82e718973c841f38f2295233c8479189b5152207b2075c0eb07912f361f682e69127207c41382f88b1f2df450689ea89f3381c70840d981b22dd208ec82106de03c66018ca30dcd036606c80f109d213945b685e681e303645b78c7909c6136408e8b7101b22dbc62d80f10aa62d440ab849481e3139427480d9023a312c06e8afb156a24b449784e309ce13644a88b71179a148427c858f16d62c5c5e58b0916da16945a7857b0b022dfc44980f1013931e610d8b6c979b254459a8b6b162e2f32625c0d909d2139462585e716d9312e06c8b6f01b52d3e5a78b6e939b16444e64b4f84fa0a4413b411d81b2) (q (ReplayFast.packedGroup 6 0x1c6c3744563906e05222a9c649000a29e452d44d79a5e04fc696441b887e335a20bcb6f16da086c03084b90b322f6a19fcb21171105260a48b7482b305ac66c4149893a2eec24b40fd81ae32a2030c0fd16da105c19f8b6909ae018420d8b7505162dc41bd859d1772027421b834f159e05640a4854b947a319220bcb6d00c2106c26b80fd16d60dec4938aef1672105a286c5890b0a1af220bc7ab18ca28f451b8a3914ba07ea145c50d0b02105c145832a89af106c19f80fd16d62da426b8a3d147228ec5b685b90b9e053c3d581fb02922dc2299cb75026604d46838536829310cc2ce837b16ea030404e8bb915b61bbc1a7860b026604d429b815b023e041c52988370292125a298c8a30d4631fa26bc41b18ca018220dcb6f01fa106c51e8a3706f6173c52e8b6c88372bbc5b4806101fa0cfc5b785cf050203345b682730f62249c55c433f80c22dac500866d067e228c20d84d7147228ec35186e30c2a2e9a26bc33f18ca018226acd2d09a305045b144938b12161465a441b81fa106c51e8a3706f6173c52e8b6c88370cfc632806086932ecc170433f81fa018419f87a3146e0dec5b7892715de1a442e78a5d16d90cfe3d880fd16de036c2e785e716d903f603080fd19f62cec63241f19f563eb431384d709aa1cc20c6c0d101ae2d440ab863881fb01845b48b6d16e233ec06e89f3124e203404e89e908822dbc14d812115de01441a78ceb16de27cc493829b013a27a42208cfb031a03744938b6f0d4a0e9c3258ba5158624745e0859d078e02be5ba85630a963044280406196d207c40308b71082a010419e8cec80c302bc0308a3715de03f449887ab157103f65b88b6b015e018407e8b6903e2010441a8b6d067e0d245b48cec86930cd41a387ab0fd21f5c06e86b9053e113219fcb6b114601820f8c0af00c22da40f88b6b162e20d433688a30fee1f445b8866d11460c3435589f70dc632c4022840f119e2dd2162cb210c85090601f8c828427381c704824118f101865b68b6900c22dbc2e7821b18a101865b880af16da2dd421f806116d2143c5b7859d0436084c5b78b6d0436167405789f716d62bbc5c2880d125e24b45e58bdb0e2a1c3c38981ef0d321c62109c09d053608cc48e80dd01a2035c57d8b571262327c05b8157092a12642a9821280c302bc21f89f716d619b45b48b750a1e2c5c5b6859d0aca159c2a682c5193e125424e815b00c21c5c174859305ce0fb43ef42c5869229620c7c18f119504360ef874a815f02bc0868b69058a2dac33688a306f62db42ce8b750a1e1aac4fb8ca3084230c2164c2a702410b163d580ae83c7078c33c42c38436173c618410d858602bc5b481f100822bbc5b88b750a1e0cf44fc885516da02bc0f88b6900822dc45b580fd05862dd4287833d08361094498892f125a0cd421f8a2b021a0d7c1a382c511461fa2162c0dd0d72182c2268133013a14dc0ac88370ed6056c268849285871eac05740fd96e22da45b681f100822bbc3d58b750a1e03f419e8ab913f21b820f8cb6b16d2228c3368cab0d5627dc37386e3125e24b44f280450372114451586290cfe05943d5889882cb0adc16186fd0e9902be5b680af16de086c2e78c7516e902be0578b7516da2dc45b48b6f05020104287859d067a27e407e8ce9101a0fcc0cb819b0a0202dc1a48a5881fb2da414080410a1e16744988769087e0cfc1a38c3301fa2d5c2988c8d15f902be7538e1f1b1a0eec0618bed1bb637a4681848703fa236c5228e2b09122d7c6f289f716d619b45b48b750a1e3cdc057886710d20ffc4388b6d16de086c2ce8df31e1a2bbc7de8ceb126224bc5b88ebb0f0610fc64f8ec710fa3b74468887f1f1205945b48b6b16da2dbc0578b7515de33ac4988b71087e24b44fb866d0a1e086c2ce8bdb0ef207c44fb8b6f16d22e14389869f15fe1c540c8880283e302dc17f815708d62df41268c6b0d4a1f7c34689e511f21d1c15a867f15ca1d3416282c915c505965608a3d0c9631ac17e86a51dee27947828f19111e13242988aff1a3202dc5ed809d0536055c46581650466093424c84951b3e316c277821308023cbc2a5877b16ba07c42c389790e6914c60cb819b1a162c82109cadb19ba3222108c039066902be5b68b6f04361674057837b0b9e30c45ba41f196de086c2ce8c3106da3bdc6f28e1f1fd236345b481f11446381c7048979189209045488e271e5e11ec5ae89b9098e19ec64e89bb0c0904566f98e111156342457840af96d21ec45b68b6f16ea02bc0208281191a2dc45b782810082143c3d88cef067a27e46748d0505fa2d5c57e40af96d22dd43d88b6d16de086c2ce8b6b13ee02bc06e869f013a0a6c5f382330b3e2dc4336850f0b3a10fc3ed844d16ca0d1c1a7834d066a30cc0e08b57049902be7538e1f1b1a0eec0618bed1bb637a4681848703fa236c5228e2b09122d7c4fb8b6b0cda2da45ba850f1e6e1ec4433886907fe21c45b68b6f043616747f48df31e1a2bbc7de89e513c22dc475d844112621e0c7638c9f10ee3b74468887f15fe346468080b717b6027414d8c6b02ae232c0b282331dee2e441268d9f16ca316c78284ef0fbe10044408f1904021dec7978c4916ba389c263847b137232747808f151e56181433d814f04a204545968531112602bc29982130421343626a849c95ff) (ReplayFast.packedGroup 6 0x2c74028862b06f9047e5ba828b018228d463b87df0b121864607814902121daa083c43b01822dd40a785b917d6219414f8acf069604ac028834f026604d43f082cf043e055c08f810714a620dc2c88572841318bc1048ba30c6a302c3ba83a90a92250449d87e68c2318c430842098c6a18bc1d482091282185a311c0af18ca011230ac52309d2027c3118b6c826f185447a86ed00ae04dc30546298cda2daa311c43b059102a605786ab0151187654f8fac88f72804556861514550926025813f024902a6057804519f628040308aef0f561e8c51e8a37147628e45ba824915de2da405780450f561e8c51b8a39147628f40308b6b186e2db4331892b16ea1eac67d8a010c5a228c55687bb1456247c0548ca31266187444c8531047a230c63b89190d7a1f9c3ba8589131226343068a7f15320522124cabd17822b4c5648b6b114619b455687bb0c2a24ec5b68a2b194614c4400889918ee0924461847a89330b943f0447b8c1a1f9a18cc141106d013e18c804e83272944257404f8326013a1c3ccd31f55096e09c8ca684b30e1c12c42358e96017c11a4009966e002212cc38516ae063a054c6731245011605786ab16e201145b480af04b6010419e841500c227e44f080a900c201145b48041067a10545b689f913ca28344988335068e02fc14d844c81532dac20a89f913c22c444978ba6808b2dc40548b6904b202bc5b588a3147628e43518a37147a2db43d5806109ce1f2c23e8ba710660a7c3fb830d1146328c5ba843b05f6228c336850f13ee108442d8aad18ee18640228b970a9e0ff41a38303131d0fde311833484b302bc3558258805737cc6244027804e00ac3054259815202bc3d58aef15722dac610883310622df2054c0af0d5602bc0548b6916ea28dc51e8b6d0436018451d8a3904b2173c63a425996d6228c3368b750a1e32ac07989f7125e2df44988b7119b61eec556885b145620ac0228493013e0cd424a834702b604a409c84dc81532dac05480af04d209645b683f7149602bc5b489f704b62ab45b880450c51101e1818548815302a45b583f7815e1eac5778ab9106620c45be40a996d602a45b680af149602bc451866d00c2138c2e7821b0f562da44fb825b0f161eec556885b16e23394022843b11fe0cd41fb840f068e32d4487858916ea025c20343bf91c21f9a127c3bf08f507266188b748153018427089a1015e2dc403080f316da32ac496892f05362da44cd819b049e09a40548a2b16d502a65b489310f56096c64f89f7089224bc49689b9008a0cd41af834714ca0484173809f012e2ecc17087770eaa05740e48b7501522d5c24c499b815e32ac496892f133628ac5b5499b96d202bc5b88cab1262096c64f806109c22db4079829b13ee1124577899b137622dc1298b6b0cda1eec42d8aad008a2dd419a849306be0d1c53282e702b62e2a4ddc061015e32ac5b48b711262096c5b680f3053627dc22489b9008a0cd4052834709ba024409181390f762daa4dcc9f7155a2daa4cdcc2d150e1ddc4cd498f94ca13724c5ca0d13c925e62c48148880f2d5c2b843fd880e0ff247fcaef1572096c498833091bf1a9435482e09197161459e4877941a15521a6c46916e90d2e1a5834d0241219e61b82a905c118b65008ad30c5918ae2c28cb70c56125242ac9b10fcd192632484a48fef28ec673864a8fb72dbc14d821b12391dee3528b7c8caf376c528462d916a1f62315c15709d5163e31a880288a3249c5068656815f02bc2c78b68815f02bc0308aef08a1163e5b681b996de173c0dc4451924e33ec5108ceb0d4a0e9c32582a8873f27dc34f858e815f02bc0308aef146e2c145b78b6b166a2c5c5848b6d043a167459a8b1716122db45ed8bcb0ef218aa057cb6b015d096e2878b74815f2da4057804116de1dec05f8b750a1e2db414d862916e102be5b78b690ef602bc2e78b6d0373086c62840af96de01845b48aef13ee2db42ce821b053602bc4838a39125a2f6c3bc8a7d13422d6446589e6815f2dbc5b6821b0b3a2bbc0308b7513ee19b45b480af0536086c2ce850f06da210451e846b08d22d440dc850f05fa2d24590885483732c7c4988b710c52113401c834716920cdc1cf8aec815f096c1bf80af16de2da41bf83811642086c2ce8b750a1e27dc336815f0d4a21dc62f8b8908d6055c45b852d17221b8c34681b9008a18b422840af8fee0dfc1c08b2116ea143c05780d70fb62dc23fbcc5f05fe11ac44987f684b727dc336825b043616743528bdb13ca1de44d08987133a31ec53e858910cd096e1d38ceb125e2df432587771652096c4c5898f14f9232e06e891c912714b44c38c7a8c5b18b447f487786fe0e045908b750a1e02bc06b885484b730b415c8b6916ea143c4fb866d18f61f9c591825b11be2b8a433ca3d0ff121563ed8b708fef2df417086a913cd1dee5b7806101e60dec5b6859d05862dd21e2c3c5097507460e88b93039d07f60fe88da816f3b6c64e4061816e01845b6837b184a2dc23b6c69d09cd105e2e7876c816f02dc5b58731082d1d1e25f85628e631aac655892f125a2e9a05bc0b716e11c6e59087ce8e33066c39640b780c22db420b8b6b195624c4497892d1456086c3d585a3114610fc525896b192602da370cb690502065c647467b8d7e2df2314c44d068e0d3419a45878db6))) (q (q (ReplayFast.packedGroup 6 0x2b2c562435196da167404d8535168205a40f5ccdd05cd079e33e810f188a1c4447740b38166118c5ba40b596da08840f381eb0a6902ce5b580b30a4a2dac5ba8351043a20d40658b3d016a0e04242880109e50d4635c88a117b221ba059cb7510e206b40d280b30a02032a059c43f00aa14943cf88a10fae0a7c0598099024203745ec886e8167149440080b306a121c62928bd909e51f5e0d487d690df13cc0d485dc90cf283435c87ff021e20c45be45bd8cda16f2400c1ad10011fc636086bf15a20e845be87f090cb0154153882490ab2df44f545958b2a3212429c8a114561fa21aec4770f7233c2073c59d17f102e605c80e706b921360978bd4904b10fc3e3481b809a0d945804801834a0b3a205c43308151ffe3f48c130fad1fde13688948fd7228c3d0c6ab0fd11e6e51e8ab88edb121c3b6475794021d5a3c5cedd0a65011606c80448f0b2514561476d88ee33c23b3c76716d114462888ab8863b0c74541476b96de0894068891c8eaf31541d04211862208423aac549104a1832251ca011811120625184808e8f249c55e473191ca214a390c8a312d51c6e10e88350add1a9e2c48b17196d19a61bd866889ab1354697424f9be6093a334c4370c55195e0608b528b1f23042c74645970e3b1a25dcf2d097514e602b85388177088405d46398a022bb231ac6cb02a518c63d289768c5f19a442a462d9a5e1a14696462b8b3a2afa256cb6d0b3a087c66a438b87160e441e6448d891a12b2314cb6f106a228c3c246238eea29fa27cc59d1865045608a84f88c33206c40e8b808c2f015c4044615861a2d4a308c3450801182e76e852287e30dec1f84563812e1f722a9cb6f0322289a272c0f31a310fc62cc856e81fb139407e40ef81de0ba41e441378e8e2dd207fcf1b1e5d03f65b88b6b0ac6011407f80fd15de1eac3d08beb0b9e2dd422e8a01114619b42028b6d0876166c1f889270c22154c30586a7026d18463558c20826f030409b460b8cda28042a981670d4e11ea1f8c83507e230822b1c0ff01fa1aac67d4553843a28ac2b988e50a1910864f9864518161f9a07fc0fd01fe09b45b584090e6104566f98b6d022a154c45540ff81fe173c5b480fd16d619b457789f70f56228c35584210f360d0e355892f125a32920c0c18102f62b6207fc0fd008a01845b48cab01e627dc3558b7112622dac39885bb16ea117407f804106de2ab219ecce31b610a96590859e81ff2dd4287868f0a3614a419e833501fe0d0c1a384dd14ca0a9414a85628bd7005c009863882b3057c0ac45b98022003c58744a790de129a1ffc3ff094d16961ff8870894717ac251448d8bd61232299c8d110fd14c64688f068a472344782445788ae2fb2061c0c317d9122671684888a2b36f446d44e78b4a2db225ccc6716d912d63158b74840f099c103429385262dca08fc0bf023d12be4bf8c5889172df4501445397961d5a202c76d16dd100e2738b6e86ab0374650434f989a2db2158c21b05610d2e28a848a864f2dc4220805506a90c8e35c8be8860b29345b742e582be1c82146c15f0a45071e00881c6851722dc146418f88d6063a018c0bd006109c64648962838b05740e2425980ae114a083c06d191103f65b78b6d04362dbc02284b509722f6a057c391066d02a60cd80fc808b018457780af008a041c05441fb8cae12ba083c92716761b0435f8b3910cd031e5fa8b7481532dac5b68b71020e14742978b9d0c4628dc5ba8a39147628f4057804519f602a40308b6915de07ec325827105f62f04063825905163254172804510ee0182172c0c1087630ea104c9b30609031e57780af008a188c51d8a3900c202a467d8b71020e2e740fd827117822db428e852f16ea28f45b485b90412188c51b80af008a33ec5f5810716d202a45b688c5147a2bbc51d8a3900c22dc45ce81fb04e22b24569864b05f60f045ba818f06460874613847d118e22f430680c705c90c8e3118a37020e2da4057804519f602a45b688c5147a2bbc51d8a3900c22dc45ce81fb04e20f045f58ac915a6192c17d8b75031e21943f580c7118e18345ba8a3d16e20c8c11082e4864728f41918a83059d0826060843b0412182a172c59d18d61ffc2c4837d077220b41918a88818f33ec2018a83018d07ee41980c103f509c61e08c3715790826099813514a614cc41b84cf029107ee0af8614820f041c5b5414f82622aca08fc2810e35042645d8a28820f02bc3d58623146e2dd451c8a3b147a2dc40228cfb015201845b48aef020e192c61b82fb0c222af45e08b6d04120184057804519f6188c3d58a3b020e30dc325861115de2af45b68ac915a60bec51c85cf03f614c4613847d1176230c3068623015e011467d85cf184e11f414f8b71087602a40608beb0b72053c5778abd15922b4c5ba8a3d00c22da44f9840513d615ac1938b1d023e1614666814902ae0424529860b02560d3c04d8b66823f2cbc1be8617109a047a104c62b041231d421d80c10442087c5e7838506460b3c2bc89f30fc2162430b834f05ca0c0c13842098f5623041044137940218a409b411f953a1fb2083c0af0f562da405480af008a33ec5b88623147a28dc17e883300c213a40af8523013e2db4083843b0cca2dd457789f3124e27ac5038a0b157a26145e08ad31592047c10d8ca3077a226c14f8b81159e) (ReplayFast.packedGroup 6 0x2d2c0b2868103c520f641f883d16f905560aa8c9a90f336cc6d88e071c1208dc43c8748950305742d54a798a060c3c63845db96ea161446a82dd0bb6056c17342dd96ea0b74686465196de1e7c32843af96e616141d74a6585be09020b7cb6d02de0d3a1fdc3fb10ae2032001c2370005296e1b6859307a52966460829f089a2db252acb57059e1404528c2d5150529360ae87591915000e5788b6d0006314c1734439853a148421c46239546188a524c66b0d2d0aa651c82a89453249c5144053819200dc0294a298f3e0a2a23fca2908fe289c497828a945328e44968ac2944f11fc3258ac0944733ec75d8ea7188516562e1859494231e54501ca3715de2b024f3c79515de2b02195c2850655193e327800306b91f1e14d87c688b3088c22c408b80fa022c3ee41f583ea056c0ea41538b0a11740a949d186e62dca4ddcbc1051613ec5ba49b9881e2b7a302c60507ba3caa091c2f5087e0f4a02ec59d013a0a9c377812300ba0b9a221c5a308851c5e0348b688dd72dcc35589f7114619b44bb87ba8ce30dbc375465d8b3a1c5a2f0c65d0ce217824b8c97114462da24c4c2f5131104263c88435021231024dacba905c60cc24cdcb69007202924c7c30f18d11aee2ef86ba929322dc451864288af115c6d880c3077636346c58bc91b65109e5b989f9084d12460b08894873f251c1cf43bd877a2dba015c4910055014e0088052926720d452543c182be0f0247fc8ff16d1175e2eb8b7089ef0c3c27b47a18f422dba059c00f01651fae3f58b6e9037206c5b8462f8c5e2dca251c4a316e5002657a80088303060c0c042a992920aa2271c94b09c5180e301856e851f0a3c5b747ff86ee24ca166c30b05991ad61c08225018a01ea18fc37f063d02ae14f80aa89d31ffc5b74325864a1ad21e1c94d09d10d761e18f2083fb0d740fe498d96de086c5a7401980360064117498b8042007411749898b460f2248fc967123d24065e0828a8ec32b9c480442188422dca2fdc7610bf5196e1868b708473196c11c497781d632d203bc077182d258e45480ea92832dbc45080cb0fd1214e5b7879f10a524ee4298b6e925722dc454879691eb0bc431f487796de20d46104007800e12da1e1cf23136a0f0a3e6cb691152187c3e643c192560f0447a43bd853625fc137428f88fa309c1de428b90ee2af202dcc0d00b60eca042c28b010a0a3a499c07f0175248e21f8122924313ec54042cd85de0b3248cc37b0585223e78d888f0992225c456848110ba1d447da8fa315ba2d741ee8f2e921f005c00885010b3a0f1a334c441086e278a072c0db086e0dec5b6829b177219a404e802901ca2f9c17347ad833a1eb45b7463f94762bbc31f424186ca090247fc8b116f110be42b89fb067104d609a842f024d23be5778a371241236e1dc83aa8bbf236c5b543f781d6177a1abc76907ed0bae17384dd05d60d5a470cb7312a2274246dc5cd0c5123466088b74918f0eac19883b90e9d22f660680ec91571ddc33e489b9176230c30648958eee18c243fc59d14b117162e28877987e2aea438c2d30b662a0a18fc473063d01ae45b82810dc50176035805d07991a265b782810d1121be16785b300a5219e51e8aef1761014e52480528f3b249c52a42a596de0a0415247898ef21d2a386c01d0032024c2c983cc875b19b44fb86e680cb01b403283ac8ce71a7c4c5402b890e0fd46d38cf10055187641985e088a30ee403f837c832737cc0c944078c3a3eaa164c097059107460e88b6886a3101c3f342398ce61782117ca5b0f722da2055c09f0e1a0482051c0ab014608ba0f3cb6d02d21e220d6c9fb12ba11420d2c593159906562818a1080d30c3c03441538b3615ca034c19500d22dac4188153032a2dac5b68835043a2dd42e58c7482a727dc35589170c2628ac4968af880d301a44328b6c80d3054c0ca821d16ea118c0348525034a255435c837b16d62284418883316da06b427b84fb0f3e1da42798b7d06c20d941af85bf0b9a16dc2ac8ac708fa00dc14f850102de08e20d6c9f30cfa20320d2c195043a2dd4231806916d62284418883310e22db435c80cb0b9617342db81a50cfa31143ce81e6834b13dc27d879f0ed2219c23e836106ca0d7c14f859d047205a426e809519ba08ca0a9c1a5035a140443b886f00d22dd427d876906be0d940cf81a5035206b40ca821d08c61ae45b588a108fa0a7c0a981a9032a067c5b5883306a22dd40ca8b6b08c6172c06543519142219a0a9c35102a521de4328b6c90e32db42df85970e3521be0d281ad0a02067c0d4819516ea21bc0f3886516d9079e23186b908fa2dac418883303ce172c065486f91422daa0cacb7511521aac0ca879f08c614943f485cd09f613ca400c0a30112031a053c0a7092910e621c85970b8d1e8645487a0832b1aac0ca43798db62d2a18ec3790639175e1af85d68fef181c44047d78cc62d2a388c951070513de27b83630ed117ae59b89d6838f0dfc0e345d785d20d6a2d0c597088e062229ec5a11909058e0d485d109e502e6153853c80d30c3c03440b382aa058c2f540698f3e14942eb8055087e02e405985cd16d62284388821d069e2db45df81690b3a337c432809d024603745a0806913ee0b9c09f87ba8e23175c02a80b316d622843fb8cdf16d9175e3cf80b30b9a2dac45085d6890b)) (q (ReplayFast.packedGroup 6 0x148c6f28dfb1c2232fc4b48f0107ae3e6c1e784e70ab215042ab8271181a101c173888f02aa3e1a1e7ca0d107e0f3a076cb510b3e066c3d88b210a020bf404b808b0c962ae4498833716e213745f385410aae03b21ebcb6d0b361b521a6cb6d037203cc5b982df16e90cfe5b7876b067d0b4e5ba8b57096901f65b681b90d3e28344648b2916da06e40798b7316de1a7c5b88a0d015209a4339895f00fa034448588c905fe2d441698931168a0f3c273863f05e20d321e7cb7316922dd203ecb6d037203cc5b9869f04d224c4506879d16e22f045528aa90ce6256c4af83a706e22dbc05488c9168a0a6c45b868b0fb6167c1eb83cf0dd20dbc1f78777185a13b45b78b6d037203cc5b986730d3e09a4506879d16e224c43ed8c71168a086c04b807d01162f9c2ab85da89db2c8416984ed16922dd2276c4e70aae23d21f7c93116da086c2cd890b012e2f9c03e43d7980e2daa1e7c6ff0df60f3a1b8cb6d116e1b7c3648b6b11462dbc0dc829b017e167c0cb819b0a022dc415f80f3141a09a45b9879d126212645ba42bf817e2db414d821b10fe02742ce843f05d22f9c02f82bb05cd090e5b9824301b10aee098804b0259007e00f8d8d11622daa00fc01f05762dac5b488a303722db215dc8b116d5090e17186bc83fb1ebc49789fe836b0674139401f83fa0eec00f8cf11b4e367c2438d03036a2da41eb88a316d508be1f785cd0cbd06d64588b6a803f13b40da81fd1b66090c6d88b73090e340c36486d10dbe1b5c3dc897b0d2a20a45b4870d16e210fc117837113ca283c3878a091316007c411833d16da027435087df0d2e0afc15d8b8093171ee45b48db31b6220a41218b730dbe1b5c66084ef057e2e0458e8b6a845f08bc411887f16d9208e1748b70845f121c681870d0f722da4117809316e210fc1e382ed16d6228c5b780bf0d6a0a9414d8b6c8e1b16745b644ed836a07f41dd836d16d622c44518b6919fe367c6d38cf109da16745b644ed931600642c9882316e22f74174870d045d06d60da88b116d506d60fe84871a061b7c0798b7307761b2450688b716d2278c3ce89310082107c5768b6f07ae02fc6cf8da719e236c45b6829b0ffe167c15281b509d92bb64518b6a95cb16243ef4a9d9b3e1ee454e4ae38d56325a03ec3770d8e1f7403e84dc8aeb15d45fb8572852b0a5413d465b9262196c57d465593f6195256fc9670bc12b663da8af880bf2db404a805f046511be00b801108de1462566c90f11b1160e4838c4e8a270a0c2dd85130b0521ce4398ebb1d8d2b1e16785011965243e21f809d05da243a200c48708012b0e56187e6958b0b8c3f34ac385c6093255fc37b17712aee3558c20825f04bc049812c95672bbc3d58b98822b045465f4aa398422daa54fc94716652a766d38cf08faf27dc35287d695332e845b642e5925e0b92538cb7d0c961c4245fca7116dd17c645f85f086370c6c5854a918436154a544c90919212a1e51b8c6492972cd44a58b0895070a4414e8b7e945310dc5f949fd8b962364293497d910e277a4b1c59908ba2102485cb7d16e20bfc1ba82ce8a3f0c3c28f49018a120cba1cbc9fd04d102be4988397015d237640a864c919f37fc70a48c984d227944af8b7c903b249c13443cd917e23245c0405f80be01b41e6480f8eea2bac40e880e8ddb00fc0374543818a1b3c2a182d3121515c64fb866d0dd90fc61f885710b322dcc2b789f706e22792465c10f13ee24bc1d089e490b72db42ce89bc907f0dc41b68b8516e520f64a889f713c91d964f889e48ae31664301452f85da23720f1c1e316e914ae5e0850315810bbe5b882ef0a5509b62cd8602831314bc0c4426993c630e44f0424f9bb6093a131c775173d078e0f180d701a22d5a12ecb6b16e6254458b86ea84a7314c3b98af083c7094c06e826304d209b40f18931017e036c5b5825d0eca2dca12ec8a313ee2bec0ac866d13c22ab44aa894f06de15c42c480cb04b91d960f1893104da098c5b8830f119628dc388c7ab15de2ae2024c04918e51b9656b8a288a3f13ec28f46af924e1aba0f1c1e316e609b4131834b16d91a0616f833912422402338cbc109f62b0224cc41f0082233a1a5c58506da0d2a249c4fb0a4a13ca1a5c59d0af50c7619c81bd063903c633880f083970dbc3e181ca863b0cd41b787690dc90b5e16b831c83c7078c5b6425d8fa205744be8bc30395078e1a58b6904d209b405f826304ba094c3b280dd01ae03440f18b6b13ee2ab4309866d12c622a41d6849304c609b406b81e3002e1cb2249c2cf05fe2be41d0892d1456124c59e446789f6036427941e384c609a412e825309321d9405f80dd01ae03441a58b6913ee25444f28b710d022bec4548b6b155a184c52a879f125a25ac17f81e305c10d2e05f826304d20974129876513ee034406b826d01ba1c446558cfb16e224bc496850f14aa0bfc0ab82e10cc62e4441e8b6b0f5627dc556834b12a2119c06c8c2b16d50d2e1a58a02907b143c38889f718d62cf45db8b6b0b120b8c4518a2b10b632d224cc83d12662daa168c2d1093120f61368b6d107a098c63a483d96da02fc13689f704c603743888b85101a24bc496883d04c609b43888b8513ee037437e87bb16d520f65b588a3075a28ac44c86f710562d0a340c83d15f5080e4188a3b0405078e5d986631346) (ReplayFast.packedGroup 6 0x484095833f00a203e407d872d02aa33ec10541bd8b8e2dcc231834d0b3a2dac29681e30d72221c44583ef0d2a10fc04e829b05621f1c3c48b6900ae178a0a7c43f029d058e1af8526819b0334190843302c6078c2e88368819b2dac1908b7313ee1ea44a880cd16d2067427d886101b21dca0b1c5d1019a2da40ce821b1971033627d85d108c603342e38b73064213cc06c87a912a227dc4308b6a819b118c0d788f7019a2d6c1768312819b0a6c47b84630ba20c8427d81630f521964523821907720bf412784130b8e2dcc10d8aef019a27dc4a8819d0f6206f43cb892b16d62c5c2d784ef16fa0214514869f11d22d2c4f586fd0f6d021603180ad0109033620a83210ba203341bd840a837b174419081e3037a0dec20541bd8f52171c5b983210ba2254423184fb037a201420a88a90b72027414d81e3175e28a42e38b73064213ec23188f704c2208c2de8b6a9047196452382190772018c571836f0d3a0b9c2ce8a98900b13cc06c886116d51a761af82db066916e634e87a917d22daa1a3c3e9068e16e2042c08501051ebe17c89c10c36023c39f864c82c70c842928162888f111c4b747a98b3a24622e3c21b05b110f610e8b4084ff0a1413f8a83087a171a3b9c5cd08c613ca3b6cb7106c210b41ad476593f2105440643b782ba2dd42c283b68c470a7c14d847c8a2b29fc3118a8e87eb0fd46788515176a10023adcb6f0f56100a3aacddb0d7a37cc66447538d56307a399c5910b2e287238bc8170fde29a4536880a87bf234c1ef83e503ed1c5602a88028e2719f4259470f8b320bd420d4619935e18643aa43d7843e0f5a2c7c7a90b1d1c3635188a90e65030e0618a4484770a5c11d809104651bb65b787a908051bae2008cc8888b015422246e9813e2db414d821b0e951b7e24d8bd9092d1b6662e80a7142d0cb61968cf10a2a2ed4308425384a6369c28a8a9d1b1a184236bcb691b161ee43b643ff8016030c4348a4507fd0e6e129839a8a473b7c29145319dbe14c2299cedf0a651b565c388728da32e1c76446cb96be21ca364cb5f1d91122670984888d7b384c65f445788ae37aa061c0c31bd5002e061800a894b25c4252448792e21d6a23bc9711bcd0fd62438476868b121c1fa432d868a11da127c5d111ee102a015c02b049d0ca6194832c82a32c840a8411b801a046a34bc01510e1124e18784928d2b1bac5b546938b662952248c17909211a2e3c888bb113a2262339cb6d013a13c2160c30d05810b6616c8c6c8cc71acc56f465f95222dba0e5c15d039519661858a508caf0dec41f445988d61162029c31100a50d0e1a18b6e8c57253432c4513883a144a154c92505510f060b383c08167068c059413b82fa04ea2edca0d162627aa2bcc7ab0809158e6d3823719e114be49389fb0baa20320dac28103690ffe67a83fe873310fc1cc4253868a0fd211bc237003220bc129452785b61da20fac50f03e90dae1b5852e8a1320c44198a7089db28dc58244b393f61aac13444a788760b22071c2db01c60cd20dbc08b05cd06ce0d981b6865b137419680a6890713ec5ef8ab0888f120c38b42ad96ea2dcc16f8373117906261568447031110a616f8b0a85930154164442795961e3a203c55d0ad627a2010ca7b09ae1dcc39a401b8042006a1f7c05519bd0f3e02f82e681d30ba407483c887332db404e829b1532298a1b8ca3d146e149a1a6c95107050cfe05f829b1099053e05f814e834b2dcc1b681a485b3177c58342d386f6172c2bc426f81ba1aac137400f802e003c00986cb13f902de05b8ebb0ea50b0620a865684db2db410d862916d5084e167803910dd0836503876483fb0c3c0d48492830b00540098cd082eb1aac556415192fe0544167416f93b21ba20a6c4e7166a180a09dc1851759046e4bf856281db12cc3a5407d88da09b200fc01f11462daa02ccebb16e21e0c43e401b80360ba452d402d85b60b9a00fcb6d116e2dbc10d801f033a17345c4401f96da06e41b88b6f053622dc00f81fd0b76170c01685c30b762db410d859d1532216c14d80d701a2099c08d8b6d0b3a0274119877916e22b1c17f807100b20ba403e869f107e0db442489cf0e022dcc5be86631722143c5ba407d8c56017c0b782e715de046408880ed0d3e08340898b7311961c4c38a880480b3046408d859d013a1a7c43f83c9109201b403e402d8d16167c0cb819b0f6200b421f8b70805b2db40dc869f0a0216745b7829b04360274119885b0ef22a645b8862b0dde017c6128ac7029a0b9c0ba8b7700962fec5778177025a10a409d8059005a2dfc08b879d0a12084c49886c7084e0cca109c10f0d222dcc1cc80e683fb2dbc14d821b067e243c5b841178e261c5440140ed89ba1bb203ec9310d25007e00f850f16e9007e5b681b901e62dcc5b7829b043622dc1a680ed16da06e40798b73003e2f4c03e40ed8fb61dac5c4802505a501f6008801516da2dbc2ce8b4916e9007e03e834d16da06e442b80f316e62dbc4fd86d90536086c45b81fd15de03b403e86d916da06e40fe834d01e63be41b88d03090e0fd4061800b003e37ac4348a451c3e33d425389fb1d4e2d7c439860713e20b0442b8b73141a3ef479b8b6f0536086c6f98fe9116e0bfc009800f032e2c4c2cf8b59022e2dc475d89310f0631c45b58ec705b222bc1098edd1bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x217e1b98b469097212c191885e837b014c5b984eb0379217e5b88b6d054e015421f809d159d212e425885f16da228443485cd117d21a65b98b7506da30f242fcb7110ca2db242ec7310901212e5b9836d16ea2dcc42e86e5083e1ae43cf85d10d9201fc5b8884b17820a2c497892d1456259242ecb6d10ca2dc2425cb7505be107c2c2884b0db2213601e8365065d212e16f846b16ae16cc585439b865a28641cd4849914e1ff42628f9a8f6b3e3c3da482f90963eca255c4ab113d20162558fa48ffb2b7444f47b595ba3e923c2cf1911191d6e78c8f308017002c43547579fd222b23aacfe910bd1cc67f4885c8567277c15989e08b07160c1704639801a18e230cc9ab0c3113a62748b6e83eb06440fa46c98d922dca38ac75516d51b7e3c28b728a7b148429e45278a4e2db2348c6a5123d147e49a8b6e810b03d4042411b81a2046a22dc45b0a3d12460b584908cfb208c5b743f987f22dba11dc23b16d9129636f8b7487af0f5c5b6447788ee1292331c83b0cc50dae185836a88b3065c22c4053801a014a205c40b16e111de1fa84768bc7229456987d887370e6c67844e991421e7c27445c18c0e220a19dc50f067515e607b81268a4b1ae406e884c88f7178c5ba43c18786208c1cf417593ee05d218dc5c10313165c0c441e78d56228c3da83c10ffa11f2049c2df0635012604c8444802301245ba801116da03345b84069812604e4093404987f201245b6886516e1017646c82d880932dc435588a3002201243c8806916e60c3c5b6859d0a4a328c0f3809d10360762024cb690d56228c00880490c521aac6108b6d0b3a20cc418821d1146004433e85170aea162402e86ab184208740088b6d0b3a09fc5ba405d96e619b423d87570e6101261a183f90a2e01740248a79075a2dca024cb6d00ba10fc153809d0091019e51587ea80bb2db402a843f00b900465b8806703c600445b683ef1182292c38a883316fa2bdc538406780221e7c1a187eb104624d435588330ffa1e4c538401196da2dc403381e307de00445b988050b3a2bbc46087ab0e421c545ba883310822df434843f98f560fe2033c57900222dcc4028b6d0b3a2dc41f780dd0f562bbc0d083430d220ec45ba401196ea2da43ad819116da201410d8b7103c61674008809b070220b41e58c310772019c2e185bb04aa0f7c47d88a30c291d6e41786b90eb520fe2208433021d20be5b88b6d10ca228c1f781e301ba0274153843f00aa0eb4024805d0686145a02ec59d00ba079c10e87ca86d310cc1868368905334bc39f8d2c904720c43d987ea87b719b44fb816715f10ebe04a83db079502ce0298b73083e0db434980b3075d20165b88b6d106a1eac3f581e312660fba0fcc4dd03f20b9a401c72b025907d6140804103e91fa64a8855d13c9164e17e8b7c8277382409d8e068abb2c5c0cf8b2b0ab90abe5b98ef907ba0aba0ecc36d0b260f2a086c1d902191f1e020841f05be12645f08c828f5b16442bd47858cca25341be475590ea1d7c11f46498c921d5205bc0b71e011b8e4a286e2880737cc201475391122ae23a7c66d0c291a5634a8b728d2f28e4515421396e617445328592802f0db400b84690d2d00460c786930022084a244cccf09111c5641887b30e4114f62df853c8dc72dcc4a1840f05be236c371470d81a6129c16743b387560eca37dc945155914c667085308bb727ec49385da8da303740f187e88967249c25944858f3e1212254c4a918011a5620782df0d9217445d58b1b066d12266f98dfb0d2a1222364c2df0b0a30321d5cb750a1e2dcc2c282df0482303436c41bd837a01fe5b9841f00fe0eaa205c645081508de60c82370ea9082e757820a862f2dd423184fb062e0982201cccf08050b5e23482d68d772a543f7420b8da2082a34acddb19911856020836f15c5178e23588d08ba32dcc16f8585076516e649c878487572dcc16f85850755168e26b82448a4f086c5f3452396ea2d5c24e4493993e0f2412041a1843a2a8a0b3c16102ce1c320cfc951161100961b9840f0c29008e0d881a116d2067c5b88023004a2dbc52c8934888f1d4c5b7440b8f06182a201cdfb0ea90ab65b6809105590cee16f833a87f32dbc35c8402817302e45b643e5853e08ca1e4c93110ae0fe44f041f983f2013403743599d5e1b22189c0570e290afe2318492855b2f5c095427f86da118c35d83b0848f2db42c8824681cb2db410d80e5053610dc02f426196ea2dcc2c2840f055902364bb83ac8113023404481ce84bb121c6648a7b0679067e0cf87ad16d1094e1fa8a9d1b19093e17a85a3087e306a10ccd9f04a5082e2918ebb1d8506f602982ce819b1734066414f813a00a2090c4fb12421b1c42b874e819b086c066411f80a21132066c5c716e6033408f8a3d069a2ad4655411f96d6171c5b984630b3a14b40f1811f106a0c3c4a5825d02421eac41a88c117dd04860a7833f087e027414d890f057e2f9c173813507020ba452383c909ea1f3c1f28b6104fd047e5b585c716e6118c52e837f0702291c0de87ab0b3a078c21f809d05361f3c3c488b7023e22145f3830f15de111c4018057089a04b437d83ad06b214da08fcb6b0b8e2dcc2318a5d06fe0e042ce81bd069a14b434a811f16d2259406685c716e6118c52e837f0702291c0f187cf0536027421f81bd069a) (q (ReplayFast.packedGroup 6 0x229c34485fc8c0f14c466186a306be192228fcb6f0f3e147a057c0af15f517f62fe860709011ac630385fd09191a8e1ee85c08d370d642988ebb136d19262648b5d0c911a4644b89730c462d7434884808c9331bc3fe86490c722172348cc6f0c721cc2221c61b08851a267db87508c933ed43aa46399f6a1d422fecfbd0bf9188e7de87568c0f3ef43ae46058c0e1e122f4c78b110117663c588828a6714cc44145c999c23c0a267c4cf16d909961328b6e89630df4258425d84ba318213ec27d16dd06562e6819489471aac25140258b9e00922b1c56316d916660098638842f085c61a44f195aa1f62260c83b0d21046e00a811a897b173c087446d96d21e543c986130ff61f8c3ea815d0a2110de5ba80a90a1e11ec16740d987460362204c24909250cf65ba82df0b0a143c23d80a909d509f613e8cf6847708ec25f424993f62072091cb73128e1664349850102461fe44d98ae4832b11b40ca41c38e1e02a4349413d9bb6340c6c683f51bca2da419e8b6a826f06ec0e1406d813a2dc409b843f00da262209bcb71184a1c3c21f84dd04921402058cb7516da086c14d859b029212f461a815109822d4404b82ad025613c4173813d016204da0e3cb6f04360a6c48e876b186a2d442d981c6880b1cec32640e586f624cc072887680d3101421b88a3013a1aac1d684090c462d0425c8069029e2fc21a4c6a30691171650086fa80b7016c19d45ad96e619b421586dd0a9d168e523845a82a302a40a8453f91be0e6a258c9b50fc9110e319853e8737184c48b42f387360402139cb6f01be0bcc61a827303360bd42198442832b0c3c0ca419385c625e20c1cd190306367c6c68b691a06064c41484b08327363468c8d031b3e060c0c9876e8aff2dbc10e87ab0fd515c678683dd12e50abe38287b6822b3c34157410d9be6340c6c683f51bca37ec5b68b6918320454086848f02fe168a29fc72506ce237228ec66d192d064e68c801903250cf6681833c88ef199c39c86e6825b2d44096433d88ee0cf432444cf887e2a6466344a396de03745e3443d96e6183421e41238b320264091432796e6128c3368a0111d60c9a258cc6310f207ea243cb730cda167444944778c921ee443c8d8d08ed0f1678683dd078911fe06e869f07dd11960ce84fd01b21dca154c2a9074e094a21ec5470fbd0cf66978d2d14f61ce419e427b950609ec5bf44118afe1eb21efc6610bd10f260bc894f12510e46423860486bf0f7407f4353933a26544f241fd83fa031a196c2d508ca119a195c5ad0c1905ce5b681730532166c11a42eb85d62dc20acc69f19f61a6c0ac432792360be218ec69f14250b96506886483fb2354616413b8b9a07f2086c32d1bca340c6fd8c190d7a04ec08642a18d26012615080d100910a1e5bf851d064d07f623181fc849316cc124411f81ae047a132c6ab115210f43d0425d89f60c3c16d835f0671092602885c882b32bbc4938159129e0922129c64b0f4509263258cf883ef1e542e241f586ca276c391831c83bf0a1c35881de827304e412482e683d3012c09f8922837b06f4631413982722e0a0efc90504ca1762012c0db004907763c3853e837b367c0de41839b3e340c5b48d8d0802060a0ebc3c9065d06ae1c88ada81c31eac5648ae90e8d037e06f80e10355060e6648a05030506f65b48d8b0f721baa0d5c2f302a1064e26b81928307340c664897b090e09740c1873482d33e44402410d8e6a121a080c34504a503b625880ec80a70b7c5ba403b93ba2e32016cb7516e2079c5b7802d16d2064414081010b76170c0fa850f0ece014c07a80c50d6a1a2401d84dd07be077c0ee82e905b60c2426781f7085a0d4a082c2db190504060f3802d16d22dbc140865f16d903d63708692816b1604195402d96ea079c0168b6d124e24c42568b6f16e2014c2ce821b0532140434980c50d6a20b404d8535016a05a43b884dd02c60b9c026803d103623b408680f700dd02d65b7821b13260bf4577847e805b00b45ba40b38d661042016c1e716de02cc5b6802d10aa173c05a885503ce2dbc5b6821b13261acc35b864b15de2ec205ac0b505fe043c0de8af8816b2dbc5b8805304360a642808693018a20b429a810503d209e2016c1e716da2dbc10d82990166215422f884b034e14040d58ad70ee22dd417289510eca2dc434980c50d6a02d4416853504ea03d4080816903ae1374197806f00590b962ce8b6f04360a644258501186106f645882e50c261be42b840b383ce02cc5ba8b6f16e211ac23481bc81672dd40f38b6f16e62db403c821b132616744208a3716e22bbc5d88931124e02cc20f82df145911de23b8c188ea33ef43a8422b845608fa2b1cdf30186158c46741ab835206ac14548658d3e1e72431c6b710c5054e4ae8b4502a521565b8886516d90ed62c283b490972dbc0d1822308bd1f664fa88b30fb1171656b89270b89208e58b8a371796252a320c58918f513a656b877111790f061c3823b0c81079e0f38011104603cc27481e70022208c5b688c5078113a60f3801110460f0c50686b9128e13a441889f710a913a64118b7116d2105c274482396e221945b645db96ea161454541e7802221a450686b910962da45b98b7516e21f1c3ce8b7310d21ae4008884b16d22dd45b887c716da23140f388230bb521a65b6886516e1) (ReplayFast.packedGroup 6 0x65c03b81571bb62e245db8b91116e01ac0f480eb127e07c462d810c82ff3c8c5b48f2118ae316c1f58029007e081a0bdcb6d013a0a6c57981c282d313bc3ef843f16ea143c5b98cfb13c22d34249877f12620ad422a85d711f20b9c31e867f06020fb44e582c70e9905464878c5e821b387c6818d8d07ea0d141ff80c319ea01643fb87831d763a9c621860b12e62da45b681b91e6e2d742638b6f05361dac6f98d19021a26dc6618f15149e12ac311848d0e6218e43da884302d23e1c7cd84b702a2211418582ef030613620b6ca4f009b1ed44248623009a1202046cb751f1202320acc2e705d20f9c077830881472dcc58b8a3716d201143368b6f12a22dc44fb88610fbe05645828b6d02da0a6c2e185bb0ab615342b280fd0146243c21f809d02f600a4068843681472db414d821b16e625444308c09146e2bbc59a88230002092c21b8149012e028c3c480b114f905ee2b3855b16da0a6c10d8951087e027454c817b126224b42eb8823079d05ee57d8b5901ba261c1568a6082db2dbc5b98b6d0536086c3368951162e13bc251876b0efe2f2c411890f164209dc45b80eb18fa0eb20acc1b916d901160228b6c825b2b0455e892f0c95037e54b878c811b1ed44248623091a013639886390d1213147cd8998808b2bbc5b9866d1dee387c5b78d03068a01142e781591e6e03cc753869f13ee3c345b88ebb0f06037c3ca8649122e2d2c5de839b1f120dbc3958627025a25445a28953129e289c32587c917621b5c49880c307fe33d443e8c430c161814264816d03da1cdc0468365103601340f2806e82db3c344b98b5d0ffa188c24087310c7231bc7cd8c24825b2dcc4fb869f169a2dcc3368b4b0e01037e0228b6f0b9e1a7c5b98b7101e6167410d8aef01be25444a9894f074e0a6c04e843f121e1e24096801f16d1037e5ba8b69008a2dbc2e7869f16e627dc0798159169a27844988701075a037c00f412d875a1cac38086ff11960c4c17f812c81bf2dc45b9843f16d2143c4fb866d162e30ac2a685670aca1f7c07e8c9f014e19742eb8bcc811b11846028434808b01145b9821701e62dbc3d48b74808b037c5b7821b16e6167402288b1011a05b4022808d01be2dbc34f817a82db1a7c4fb83ad16ea05b46188b4513ca1c020b6cb73146e05b20bdc21b06e20dec2ce8b7313ee2dd4161816d92a22dcc58b88b10f2a2bbc3368b4b07362ffc27787290e4e1b6c3af877508562b5456586470bf22a1412582291796113a046c04511621e542ce8b6f04362bbc5b9866d0d3e023434f804511621e545b7821b15de2dcc1b8851d0f922b02046c9f709e20eb428e87c50f922b0451e8a370a5a0e0c27787df13ca08fc36d82bd141e1bf437c880f13ad01162ce8b6f04362dcc3368b690d3e011404689f716ea30c42878b4506fe0e044f28b210fb6063462f870100e22e42046c69f008a2dbc3d48b74808b2dcc58b8951146e36345b4859d01be3e6c5b7821b0cda01145b48b750a1e0dec5b98b1712a228dc2ce80df16de086c577866d16e202342198b690a1e0dec5b98b1712a228dc577866d02d60bf40b6883b0d32178404f83cb143e0f1c59082f702f6143c5b989510cda05f40bf8725064e27dc61583ad0b0e25241b783fc82f727dc61584ef0fbe0be44df889119321dd424988b5115e17e44938760811b02345b4850f16e625445b7821b15de05f40bd87250c660c9c4fb8c2b075a05bc45b836f03760ff4131408d91c227dc6158b0509de1f7c04689f708662dbc4868b8f139222dc1b785b907960f441fe809b05da0b12046c2f9146e2bbc3ba8453049629f42fb820f1606089a022c83d063a23844fb844116e20b8c582865b0efe13bc0228bcb0bae33045ba850f092609cc6cf8553116e0232139cb73162e28dc33689f70efe2c145e5819f16ea3c3477b8e1f1a060fd41a283ff16e21e0c75d887d018633d4511860b0c0a0c74753883d14123cdc2008403136e330c78a875b16ba131c1398b2b16e619b458b87df09de2dbc0bd868d11f218f44e583ed05ce2a62139c1f10e6e225c52788430c721ac47d889991f11089e11387f484c7190c3d88b6f0d46247414c880681bf037c1318b7301e62dbc3d48b7484c7037c5b98217962e28dc2fa894b10720e7a06fc69f0b362dbc10d8b730cda037c10b88b10c9227dc1d68bbd16ea1174296838307e213bc37e86f904c60be210bcb6f0436037c237859b16e62da45b882f5053a27dc5ba845d1862085c2bb852d07060fc41c085b313a61104590835b00c22d3c3b6883681bf2dcc51b8aef01be16bc4588bb116e210fc1398b7105ea166c1bd83c7013e13045be4273907a32f41d686f70981037e5b98b1712a228dc3368b6f16d22dc417a843f09f214a45ba845d0a1e085c34982fb007212c41518b6f05ea13e410b86930336117414e859b04360dec4f7827301be27341f1828306b609ea151cb9b107a2bec4708c2b0d3a124c504892d054611543478bcb11f20b9c584863d06020fb459589ca8a5324c41868afa85e70dbc19a429d8a520a72015c48f05e6100c0158e1f0022367a28dc8c11456239a14ec29d0b290d6e5b8851b06c60d6a351c29f11822472324c8b1104112ee6cf81fa88172d741c88c6f13323ec42fe411587ba293c4cc8f0d1df204542058845105e15c425d8c6f0bfb))) (q (q (ReplayFast.packedGroup 6 0x86c5b484ed053606e43ed876b013a243c29384cf15b6054408c8111164201dc26e803f00de0bfc5c4857b037e14bc1c9838d065d00e60228b690a1e0b7c5b6859d06da144c10d82fd12ce13043498b210926027c01c821103b20f2c044836106c60f64541874a809b3e2402640838b9e2be2036c4a7059211044f2404588d20dfc32c402188fe2dc200ac69f06f1002e0058b7316de008400a81f70b9e251c27889f711621e540228b6d00da28ec51c815911be0e6c134864b1552020c5b989f7147228ec46f839b0c960bf42e78269155224c448b836f0cda2d2c4a38159140e282c2208a3d05362dc45ba84f111621e54577850f0f8a1efc34e8087163a023c181877501322a5c3c687ef109e0d9c1468357130a2b1204ccb730cda10f4342823d0626202c12d81f8811f2dcc4fb85cf04d224c448b836f0a1e1a743df80a9116219b40758b4b05362f444a3854900d61f9c0ad815705c60b3c249835705ce0244614825b167e015c1a088090fc215643c4408796e627dc51c8a3b11be245c3e28b750a1e22c433680eb1696251c0c089d30d1a153c24988f906060b9c11f863b185221b43a240838b5a2c7440987d310b2268c146406d808a2dbc5b6829b00162dcc0108b710b9e3cdc00a81f717a23e245ba894709e227dc3c088b10f2a1ee468c8aef0cda3bdc70f8d0317622c142138671126224b4411806d16e600545778bb1125a1e54560804516de2db414d8b7111621f243e0851d01ba237c3bb804880db362c36b802b00da037446f87770b52020c75d8b710f06340c1a283ff10fa3a9c0618cf51886182c2e084c91be62db44278e091bb624dc60c89b7198603fc5ae804d149e211c26c847f0379020e4e9868d0a9e23e41818b790b4e0dbc12c833508c213740b982ad0c4215042ab849c80db3bdc5b9878113ee251c0368f371d762dc43c18d03068a0ffc43e8ea7018633d4621860b0b8213246f98b6d0cda08344f28a0b087a0b2c316848f080626dc66180ff16ba0134527884709b216741a98911097501b679b8ebb16e21e0c681834507fe21f475380c319ea310c30585c1099237cc5b68b37165e18b42478403136e330c07f8b5d009a293c42384d9134207ec4f2847f1b3d012604e84450c2e1132010cb6f0042086c5b6402180da002c5b9894713ee2db40108a3d147628e446f848713c900860228b6f16da0a6c0368f3700162dcc4a3801509e227dc3c087950f722bbc3368ef71c3e340c5608ad715962dc43c180831b161b5c024802100da2dcc0058b6d13ee251c5ba8b6f01ba034406b89e516ae121a010c0871a5e34b43a18741087a282c4f286c511fe00842ce8a9880d701ac5b9408d96e619b427389830a5a31ea043cf891d760d141ff887d1d4e030c67a8c430c1617042648b711be62db468c848f080626dc66180ff16ba0234527884709b2027422284ba80572dcc4a384f113ee22c43ca866d102a186c39781b3011e193439e802b07be1d6421e8b7d141627a2041c9f709461f2448b406d802a002c5b989f7128e01245ba8b6f0f522db2035c54f0a922b0a024cb730f2a2bbc6048b17146e252c55c8257179606641cd402b8c3606cc047840480172dbc0248bd1002a01145ba8b7313ee1e54577806d008a2db404e8b6f053637cc00a804903ee3a9c2e78f3700563e245ba8b7313ee3c34458866d1dee387c681834505fa1a943eb80eb16e23aec3c1811f03d21a4c39b81f1048a12b41eb800b1b3e2a747cd85a508ae158c43e8cf50fee310c035406d80da28ec51c853f0c9501b65b6829b013a16741198a9915722df45b882ff121e047c0368b510a021a4c1f782ad010620b2035c4c90c161a42031c8b10ebe1f0c5ca82f88093011400a8b6f00562dd45b98b6d04360a6c2ce8c31070201242968b57023e2dc2024c045002a2dbc5ba802b16da086c14d859d013a08cc6188381168a216c5b989f7116219b43ef84ef0e2a2dc421f811f158e01cc13783f7169500ae5b989f70f2a2bbc3368a37162e16bc55c895111de238458284ef125a2df422a8bcb11be1c7c47c81e10ba619e200acb6916ea143c5b78b73008a028c5b889f7015219b4035802b010e005414d8b6c802b00545b989470cda0bfc235815702b2261c5618c7a802b14043498123002a012406880990fba29040318082810f2dcc4a3866d16de043448e876b01ba036c5ab89e5167a261c320408396da216c2ce87790e0605dc043808282b3173c5ac877b1699048e22e8122821b0a6c5b640fd9e2a05b2035c223044a1a4a015cb71008a10fc5ba80a31a0636341fa8b6916e6387c5b7834516da030c1ff821b053606e42ce809d121e33d454c806b0056255402f86ef05ce00a401f825104ce32345a8402b96d22dd4287843f16da0a6c04e859d04362a640bf817b1f3616ec2e18f371e1a3e240548d8d1a323bdc07e85891d7601643fb84c900563a9c3578029055a0b9c17480e901de106c291402b8f06310c3058f0d0f06340c4b98b5d18de01344248a4f0c463c542408cc30e6226dc31c8fab1f5a133407784d315421354660802a81fb2db410d829b0b3a027454c843f16e627dc5b4866d0fbe2c544e980fd02d2037401482ad02b101ae0518b6d0b3a01145b7821b15322dc404e829b1e1a10fc5b48b750a1e2dcc4fb866d1dee128c6188151168a) (ReplayFast.packedGroup 6 0x1ee46cf84e11372001c77c81530eb23e6c0438b6f0016000c037879516e22dd45778ab9126219c40548c710071021e6c5872f0802100c4db860703e2189c1b282f303e501de5ba8b6d00162dbc026802716e21e0c34f806f1c3e340c1a2810107fe030c67a8ea70d96002c0018b7505be16145b78b6d04363e24458879515de37cc5608ab9084e19c44988ebb188601dc56a869f141a22c43ca8aef081e215c4dc88c9121a054c3bb8653185a1ef44e08a9b02de17ac14440778672187c01783610886312c28e81f11df201dc79b808f0b8616ec0438f9b0c0e26dc60c8ddb126d023e3078b6c800f103c003408796da086c5ba859b0952300436984bf052208d203bc93113aa0dcc463406f8016000c5ba82df004e16145b78b6d043622c43ca8aef146e16bc59a895d09da2ae456084270ce22df45b88931125a2b542fa86610d4a20ec260882301e22c2404f829b161a01bc2208813141615ac342823d0a7204a2037c9b9067201bc2b485610bb616ac1198c81183901be27486c90abe149c26e402780061e545778b6d00162dbc0138ad701122b02013caef00061e545b7800b16da2dd40268ac117820b7c55c893116e2009c0018f891c3e340c1a2810107fe030c67a8ea70d96002c1ee8f0d0f72367c0378d8b0802100c1ac8b6f16da2dd4026879516e21e0c2f48ebb136e14c42b884a115de2ae44988b0515822b2c56a8bc105be22c434f801f0f520db42ce8f37010e330c77c851d0356187a013c29b087e047c03b836d0b3a01645a480d1004d02260268b7480ef10fc5b6809d05362dd42d78b7d0b0a167417e8be505da25fc16789bd00e201dc24a40879f122dd41ee8f0d078a03f200fc69f125a24c445885af0baa2f2c5be866101e21ca4393801e80eb086c5ab834a80df000c3ca8aef16da002c5b78b750a1e013455c893116e231c402ccb6d04360db42ce84ce809b28f451b821b18d5007e32382710bf5006642b88d680072db45b48019037200cc00c800b16ea2da428782df16da06e45b8801f147628e446f80030812090461c8006803f00645b48b750a1e002c2c282df08f62dbc5b6801f16e20a6c5778b05000631c41208931061616cc55c8b51012e1e9c0148b1307e500ce49382490d4a1aa4129864b0f4e1bd449e8582800f215c464400396d2002c5ba8b6f00062dc40548038800700640058b750b0a2da428782df1c3e340c1a2810107fe030c67a8ea70d962db400f81b91e6e2dbc14d8d190436367c6c6840115de37cc51b8b3509da2dc475d8783188600cc7cd8f89067a11ec0018b69003e002c5b78b6d003206e45b88b75067a3e240198f9b1d4e387c68183450202030c67a8ebb188602a43c184ed166a28dc2c2850f05be0ffc3658f371a32144c10d8d9f1b1a10045778df3126224b463888231df2182c00385c30aca156c05388bd06ba376c09e84190bb2060c4db84c909b202dc1af83c10815001e23d8b6d16de0a6c10d876b18be2d5c16882f1014e0b9c53e809100ca0472001cab90f6201342b2855b014e05246ed813d0c42077c0c189b70e6a193c26c85310a661724264835f00063be44118001120e10dc53e80970f11000e7c48b5d18de367c1c8840b13323eb42fe82dd105e33040018006809b2dbc054850f05be06e414d85130436128c3b58b55131a09a42d985910b2e2874217403396da2dc400585850a1e0b7c5b78513038e11741ba84c30b8602c200fcb6d00322da40dc82e516ea00645b48b6d037203cc5b88a0d0d3e002c5b7801f147a28ec464833d0099007e5b68b69003206e45068aef160a007c4988b1900662ae2026c8570756174200fc00b16d2007c5ba8b6f16e2143c0548c7100732db410d836d0b3a027421f8a991692006c06881b680671e9c589401f80322dc4506869f16d22bbc5b6800b16de28dc10b81ad12ba17d427689b9037202a45c68b2712620bfc3bb87a7107214ec2758ced16ea05743648c7105be30540fe401996da007c5b7800b16d2387c0dc801916e22db410d885b0b3a0db404e829b16d210fc48784cf007e012c014892301a22d440198b2100ea01c4301825103a5006679b8b6d013a086c14d859d0f12216c1b68d1907ba3c346cf8d031b1a10045b483450202030c67a83ff15de37cc5b88ebb00b21e0c127843f121e21fc26783cb1f360bdc00c84d7007e0d94025802912b2100c0fd892301ba03445a886af0c8a13646628033164201c405785e90b9214c40e7835f1e2a0f1428784c71f0e045200fcb710f061a7c00583dd1e1a367c6818d8d08022da470f83450202030c67a83ff16da2dbc10d851306da16741d780870b9e170c01c809d0a4e133c00f80a915b6137400c803f0096044c201806f0daa044439583ad1df21fdc0268c0316ea0ee42cc8b48809b3cdc1ee8f0d1d4e1a6c2b88ebb16ba26dc2638cc31e2a293c0268b7480732dbc04385cf0d3e2bbc51b808f16e2002c5b4808709da15945b7869f16ea143c0448b690a1e0b7c1b58b6d0b3a086c17e8967098200e45908493013e05540ec408981121e9c41c8a810a75023e49389fb0cde195467c40898a1e0b7c2b2854d0b9e0db42898b6d04361a7c2ea8b7d197a0fec10985d102b60f541ec849f11c6132c541408780160db45b6808716de086c2ce8c3116e9021e005836d16da2dc42ce83af16de)) (q (ReplayFast.packedGroup 6 0x13ac010400796da0094003403396e6235c2758b7305be028c19b4007807e000c45186d10fd62dc4355824919462dd42878aef015200cc16f833d000e28ec24887771672057449885ab182a031c6388082800f2dc40018a4b0fd600fc019833d16ea161416f80a915de228c4b5829f0da21aac124850f015a0084053893116fa026417e8661117a10dc078800705a2110409c403396e2000c3f58a4b0152228c4b588bb11862bbc14f803f0da21aac1248b750a1e2dcc33689f7128e03ac134820d12620264181815b0a9e01ac2a38a3d08ba02b402c878e804b000c5b686ab16ea0094418883316fa0a2c5b8830d00660b7c2c28373081e021c045815b15de1442019cb6d004a2dc41868003106220cc5be828b16ea143c01f86ab11462dcc33683ad0c2a0e7c54f85c5088200cc153831b00aa013c12d846905aa0d5c19883fd06c20d8c1948319024900ce5b6802516e2000c01f8b730d5620c44198b7d051617140ba866d114618541868b750a1e1a7454f8441073e27dc07583ad128e328c5778a710f36061c01981e3110a0a6c09c850702b601aa019c0330b3a01a2012c03f00062dd43f58b71004a2dcc27187a8815b1e6c2c98b568117143c451808b0e9e0cc2051c6c909b9026628786ab114619b44fb83ad0c2a112434e81388117274434a40898d5619844af861c810f228c2e286e281072d5c0458c2c809f0154153843b031e013c06982cf0e1a27dc04b88030f7501de0be81b30f5d01d65b989ad077d01b634b875280cb04dc0d9880680c30d4409c405985721ddc616403f80062db435587ab15de228c656859d00b2000c5b6803f00c2000c5b6859d0d5603943d48b7480c3000c0088b6d0b3a1aac4518cad0f562bbc3368175075a0dbc03289f7000600445b6859d0d56228c65687ab15de24c4497892d16e228ac0f18a4b12d60a7c52c843f013a2a640a781270f120ab402b82e708ee202400280e90bae1bbc4e08b4500c1019657d8cab13761e6c59c8abd0a2e043c1c187f901060f6c220825f04aa09ac2c4818716d2017c0e681cb0fa208fc44281ff0e92201a01fcb73007e1c44044405987f20d0c43b828f09721e6c28b829f013a2dd41f283b101422dcc4fb83ad0cd2017c37782e703d22dc201fcb6d0f56228c497892d16e228ac0f18a4b12d60a7c21f814f00b100ce355871103420dc2010c269049227dc42b83b2803f0a6c08f400b8d520e6a001c00303ee000c00f8b6d16d206e4019400396ea2dbc5b88003001601b200dc9311375002e005836d16de002c001801f16e200842e78b75007e03cc577858505be2db410d859d009a216c04e8a99087e006c0328bb103de0b9c498881a80db2db414c84ad023e0a8201fcb7516d22dbc5b68b710152000c0c782a1001600845ba801f16d22dbc2e78aef16e2000c5b68a0d0d3e03cc0268b6d031e02a4275821b0b3a2a64109885713720d4c01f406596da02440328908807f2db42ce8997122100865b78b6d0436002c0108b750b0a183a01cc40f0071009e44b8b5d004d008601f8a3701322db40018021003e24b44978bcb104624c40018b6f16da01d431b81a70016068c275821b04ea2dc40c4805516ea161401f805312ba28dc458829900da007c5b78a37125a24bc5e5800316da00fc10d85f516fa16a43bc834e80db01dc17e82c900da025c08d8b7d0862215c31283b90eb216a405687f30ef2091c05c8b7b0abe22f203bcb6f0c6e069c0d184eb043609d42c2829916ae2d542088389015a01dc2e88087117902665778bb0810f040c5bd4077883a10644dc8733050d01d65b7800b16da2dd406b80d100e901be31081df05f100fe5b68b6900062dd40c7850f00160b7c5b782990436197c0c8898d0a262dc4054876b09d62d5c5aa85b30e660cd40e085aa803f000c5b78b6d0b3a002c10d8b7108fe01bc5ba8087003e1e745b7800b16da01344fd8aef0b7205bc380401f803e2dbc0058b7512c63e6c5b687a91e6e086c635804d05be387c6818345007e362c1fa83ff1d4e030c67a86cb00ee2dc43c18f0d07ba3aec62185e906da16741d7800300de11fc4588aef0f2a219c3388f891262132404c88970c461204398863918de2d742b8860b1df2147421f809d0716187a04cc1f5070d007e5b7800300ee2dc4037800b00a6007a043c04506da173c1b488cd16b5007e5088bc1003d00fe0018b71001600fa00fca3715de28442768bb115aa2b2c00f407780062dc45b4800b007f2dbc2898b6d0b3a0db410d8191121e12b4054805915b62d440a882cf007e0d941ea83d904fa170c08d8b7f072a0e3c480406f96da0fbc48784ad16a1009e63786230c721cc42404003800607dc0134039861a187a013c00b16ea2db45b7804d16de01dc037800b00062dd416f879515de2ae4338893116e2026403b8b6f00162dc45ba806f004e0374047402790ae2dbc005802700061e545b8802515de2ae45ba806f010e028c001879516de002c037807715de2ae45ba867116e2215c49888b107be0dbc36383650071028e5be877712c60d4c4d08a7c813300bc01c408b81162352047cb6d053610fc0a7803996da0a6c08f8038810f215c5b7800b004e000c3ca8b71004a3cdc7538e1f1a060d1408080c319ea3aec621878315de2ae44988b750ce201bc1ff86cb05be2db410d8f891162) (ReplayFast.packedGroup 6 0x167410d847308ea1b3c2e68039060a0a6c54c84db0efa290203bc6ef03d501a627d809309320c54117403d8b9a00f40d881af0a0229745b6403d96ea2dc418780690b9a13ec27a87730a422db410d8a35167a117c2c0829115062a34570842d0ed20ccc1f4803d0e5a055412e83e1028a28fa034c92700d22dcc5b685c716e901a60348b7480d711640ab877903aa2064405406988c627cc2e68b6d04360d3406785e7036206bc3964065817e0e62031c281017e0a6c3ff859f054a1ec400087a31476237c12440618436171c2a58c6a80b32f2c537404f8fce064c1be403f89ca184201cc0bf003e0ef2015c2191b3e2da46c587b90c2232ea00ac00316ea00542e38b6c804b000c18783010cce13740904015802a000c0d485cd16e20afc5ba401596da2dac00a803900062da44588b7316e227dc5ba84630b9a00ac2c48b170cda0a6c10d803f0436000c2318b73000e2dac2e680dd090e009201fc03f036206bc073403f96e6001c0798355007e1104012402b96d62da45b984f1000e251c3ca88b115de19b40018c7b09de16b44d78acb155e00ac4f4854f00c615ac115843480732db45b58b71000e00545b488b10f2a2dcc4fb80db0006173421d894716ea00e4278846315de19b414d821b007e06c40d783850d4e31ec27781810b5a26bc4d58acb1556013c2a48063047e0424657879701b6000c1878b5308262dd421d82cd0b46061404b80851649013e5b488b10cda01dc5f9403f8006118c0038b73061e251c233835505c60b6c07580610dcd00565b88b6b002a2dc45b58b6d000e2dcc06d80030b9a0c3c21d8947033a27dc336821b08721f6c3e7829509c60a0c35587bb16ea118c2328a3509ea0b8c50e840d04f6134410487e6802b2db40038b73128e000c0ca819d13ee0c3c57785cd0cda0a6c10d8355004a2dd42318465002a023417187e70c5e14344c289810c7e00fc3ed8cab01122df201fc00316ea118c0ce85030b9a078c0c68b5104ee1de403888b7093603ac28a4039800e2dcc5b680f3042e1ea200ac32d0005002e4fb800a8023000c3d98ab715b1001e0018b6b000e00445b78b7502762dc2003cb6b0006001c45880150b9a172c2ff85df0d062dbc5b686ab0f22167404e8cad184211f413284b9106222ec0508b7509f631b45b989f70cda05d42de83ad00720f6c07589e502ce0dbc4988441056e28ac0718b7102ca095c0f48a150fce0b9c225820118521d1201cc9f7129e14fc1d0401596da16745b5803900062dc41878aef000e1e545b6859d16d622c410d8b75008a118c13f8b7313ee19b4296834d13a61f7c2778467036206bc52385010e5a026c51b83cb087e27244cf83c705ee326417c801500ee0194075829f01a900e65b786290afe0d0c35585170391001e5b5803911461aac001800716e62db465682d916e900e60038b7316da2dbc00185c716e9001e5b68b6b16e2013c003837b12aa015400180cd16e9001e02786ab13ee2dac55687bb11462dc43368b6d0b3a000c5b48503007217345fb85cb0bbe32b43e585731066162400383c9129e00fc3bf4055868632aa003c7cb106620c45b68cad0b3a0b843d286ed031611f425c883f053e21fc04e800703d2017c1748bf08073013c0018b71061e2db45b587ab0072118c5ba40398cda27dc2ce800316d2140c38d80390fd5013e5b88b6b13ee2db42ce8b6916de086c027836d12aa2dd400185cd061e118c232852d13a5013e5b48b6b16da2dbc5b880030a0627dc336830f0072118c5ba403f87460e744c7403984362da40ce85cd0b3a1a9c279834d0af60364121400380062daa012c9f7128e2792004ca0b0011001e2ce809d1681000e0018b7516da001c5b48039106a20c441980250d562df43cf88a31946219c635403980061aac5b6800716d200e451d879f0fd6228c65187990ef2216a01cc03f16ea013c2c282df0006001c5b4879f114625ac355803912be2c4c5be846c8073000c0038b690f3e228c368805916da2dc41f78b6d000e000c5b48b75009e1e7c3f58aef00d6000c01f800716d200e45b68b7116ea013c16f858500b201a442b879f114625ac3558055053e1b443f58ca316fa198430e8239013e04ac04186cd0e7e04fc5bc82f9000a0db45b686c905ce16745f340839262001c5b48b75009e0b7c001879f0fd62db435588a301e20134559406b809a2ae2034caef0f3e228c4b5829f0da21fac5b686ab19462dd413488c916fa110417e86610c3a08e437380eb013e02ac093805700a205040a1846116ae0be40028139014e2f9c282850b1225016600188a30d5628ca02ac03f16ea013c001800716d21e7c45186d10fd600e45b884e301e6023a027c003000e2da43cf88a312d600fc36887eb00722dc43558b730cda05d44fb8947075a138407984f10c36184c588820d047a1104505843d15ce109c5658a3b0c960d2411c809f015625d402b8461102e0a4c35d82f88073000c0038b690f3e1b945ba8b71061a013c418883316fa0a2c5e0802505be00e40ba886704c1013e5b8800311461aac0038b690f3e1b4463f83690006001c5b4879f007e1fac5b68b7516e6138c3d4402580062dcc0ba861314e1008633b8a70800f000c3d58003004a2dc4003883110662dd4287803f00061aac5be826913ee2dcc2c282df08f62bbc538879b05f6)))) (q (q (ReplayFast.packedGroup 6 0x66c5b480410502143c3e380f502c6029425880c9006a011c2b682e707da0f2a01fcb7306ea17342d1837700fd00e604e813480571bc432640278b9a0c1414280bf0436245414d858d087e02742ce853d0a0200e45f98135046615ec07d80f9028e13fa002c03f004e00ac002804916d22db45b88b7500c21f1a024c06d16da2dd417d8079188d00fe0028b6d0b8e2dd2015cb71000a2dd40158b6c800b009c5b98081128e0014451805a800b009c0028b6d010e2da4140804902c205ac0bc82ff10621ddc51d8b750c62117401f8a4c80932dd45b980270102251c026808b010e2da428786e116e6009c040894716da01345b8833f009233ec14d81e3000a166c17e80831055022e5388b7d1441021e0168b6d004e2dcc3d5804d010200244a38aef000a086c27880210406022c0138b6d05362dcc5b8833f03c600142cd821b05fa20ac04f86e90ec604ac293822d0b66021a045c12d14e22df45658b05056629d45338a770be6101c30685470fda21ec339408782620baa041c5b3013e058c09585270a6d008636086bf16760082040c005010211745ba408196ea00b4013804d01020014577808300da2da45b68b730dc200fc67e815d010e253c4a983a11456192c44a4087800a2dcc0138081005a013457780830f562304675892d14561c82036c6b915de259428d892d00d9020e5828a770b1d02060028b6d04360a6c04e803701da2db4026802716e6018c5b84037806e2dc2026c00516da086c2e6858b08de0e045238b7108b62dd201fc21b04d61c62002cb73007e03cc002404996d20104140802d15de1eac36086bf110e222c59d82a9025a29c429587110eee30bc4988b75101605740b18707040a0b9a002cb6d004e2dcc0028b71067e00fc4a3829b03c62da457787ab0436167421f806b029e221c54c8cfb05ce13745ba80410a1e058c16d81d6807f2db414d8027005a2dcc0028b7103c62bbc3d5821b0b3a10fc04e8789006e1ae446081170626043c0978931007d00de04486e116e9001657780270f562dcc2788b7103c6001451e867700921e6c5598b05084e2dd4498892d0cf62df428d83a108d602b4515882b03b6022401b805111fa1a2c00480ab113611042588b1d0d850016026802716e22dcc5b6800500c501262318b74800b009c0168b6d043622845b881e305362dcc4a3805b067e1eac0408887110a00242788aef0b3a10fc04e8a99104a053c3c4823317fa0b9c02b8049000a118440a881706560be45218a490c56268c4d389a5025a25f45548a7c81032bbc3d5806b8b3a027441287890625018e14d802d11422bbc3d5821b0b3a02743c480630d7228cc2c7850880c70a6c0f1843f013a0aec2ce821b04662a6442d833f0112209402482e700e20c4c40a8811000a03a4077888505f2290c24b866b0b120e92026cb6d16e20134013405b8d7228cc50683c31062218c593404f94e62cec67d404d819a2dd201fc29b087e027454c878905760c4c665403d884a142c2dd80b48053065c035402796e200f40138b6d009e00fc5b4879516ea0b7c20f80290036013400e80810769013601e802716da013c01f8b690052107c5ba82df16e2018c506805b0f2a2bbc00d808312622dd420f8079009a19c4042cb750b0a2a2c2148b5681072bbc3ca8b750b0a0b7c5d88867137628e451d86d913ba12f442f85d080c7009c5ba8b6d00562dc202dc02716ea2db42c28214803728b400d884c807f2dc401f404f807a009c5b68b7515de01e42ce836d083e311c026803716e20ebc188804f062200dc20f82810a1e066c3e3833b124e1824679404f96d21ab44f3403f96ea018c3e3401796d2143c02082810dc2161416f841f06da005c03f8b210b6623ec052805a80570db410d89c5003e311a014c92712ad009e5b9808701e6009c043803d16d20a045ba86e116da086c05f829b144a167c2e185bb0f62066c5b88b6d067e0a6c05f804116e6251c5ba821b0b3a02742808045087e2a6409a8029025608cc2578aef0a6e137409983b901ee0b6c1748c83029611c41e989f30f3626cc083804e804f2dcc04380f3004e387c0168d19011600aa013cb73010e03cc5b6859d0536086c04e823310b61de454c80bf1c3e023c6c583bb005a2a741ff8d9f08ae29143dc8087007a2dcc01f84890daa1e543c08f8916ea3bdc5b88783003e0cfc412812b010a137402581330a6e3a9c1c382e905b6082c0a58ebb136e330c0138aef1f36117414e81710a3216ec041408f96e6021c079808b85022db42ce8b75043600f405f829b1532167c0cb819b16e2027414d80bf0082011419f812b010a12bc26e853701ee0412043cb75010e00b45b6859d01162dc43ca821b017e216c14d809d153210fc3bc8233057601dc32b8aef022d021e5b486e116e201143678b6d0b3a086c14d809d153210fc043823305760e0403b408d8f2a01042878b2102ae11640ea877915de2064329408b80ca2dc2015cdf316da367c5b48d8b0056184411b406596da167410d8a99013a0a6c42d80bf16ea10fc032812b011214dc235807300e203bc2a884a481132db42ce821b003e14040324087817e0a6c48782a4804f3cdc2e080ff004d0216493895681070cfc50e829b017e10fc04e814f00922fcc09a86d31032294c5bd81dc804f1324013403d807a118c5ba403996da) (q (ReplayFast.packedGroup 6 0xbfc039807115de013c67d802716ea20242928ad109fa0b9c47281d105d2108440f88270d4100760028b71002e16745ba846300462dcc4a3800d00022dbc21082e311ca0c7c46c8a6b003a01c417f824d15a21b7c50d82e0803b0c7c46c850101ce00a431a400f928e27cc46188bb1846226c4c889870c322bac41589e911562022002cb71002e10fc04e859d16ea118c0118b73128e00344f9829f003a00045b788c10642172c060837b11e628bc01c80050266138c2f1800f05a618d441b830705c6226c210402981761624228402396e22dd400b8022804f2dbc5b488a11846249c56b8a73167628e42f68852804728c402e401d8b7e14842d0401b96de24bc496867b127500360008b6f003600345a28055001a0db45b9401b86f600360068b6c80272dd401785b104761272006c00116de0fe43d58b71013a167421f80230026006c5b8859d00022dbc0f383f9013a1eac4a3800d00021aac5b7400d851e0a7c00b882500ae00745b48b75008a236453583e50142015421f80c114be0032011c6ef004200043558b6e80430a3c00b801f959a007a00ecb6f0f560a3c14f8aef1142080c2ee802110661e240968b7d14e220243de83a880372dd427d801b00022dbc1fc87ab0b3a2dc41878163004e006c0008b6f07f22dc443f82f716ea13ec187816308c6167457787ab0026228410184470046007456685bf0b6e007c2ba828f00d615f459d87f1052e0b8c5f1402796d20c94566801f0d560a3a010c8a10406008200dc00116de004c4a38b7100360152011c0230061008665688b911b1007e21f809d053e0f94535882500be0284553401d8b3a00045b78791019615bc4a08851043e0884568801712c1006e2e582c080272dc45b980130f8e2dd2009c01300022dbc3d58b7116e6107c5b488a115de00841018b750bba0b7c2c285d10d9220cc00d812d16fa2f043cd86d880272dcc20f8b71061e004a00bc00116de014405e8a5880272dcc5ba82df09f6118c2c288bc80032dc420b8000801b1054020830d190d001605d80970af100060028001001a2dcc2718013126600da009c001000a004c0068b7316da138c5b8832316ea02242358062802700045b68b71019a2dd2006c00116e200140068a87002600040028a37001a1c444988ab3160a2a1c20f8b6d16e20c8c2d7833f14e20bf4042401396d21f1c5ba400d96da2dd45b880cd000300140168a3716ea00340008931124e24bc496849916e22f2c5b98b1712a2208c584806509ce004c5ba800116e224b44978005001a249c498849916e6208c0228bcb12a228dc58b8b0909ce01945b6826d0a1e0104140802d15de1e542d78b7d05fa199433180b3164212c404f802b13860f2c2b3808d08f1004e00983a705fa1994059809f0091004e5b68b71008a1b84367801d124e24c424c8b7312a228dc58484e70a1e058c136804115de280c00982fd070201ec04d882d16fa0f2c1dc87770a7612c4329815d13921d243434013808a1b843678b6d0a1e0a0407a8b21054a266c01a80470ada0a7c173805719ba0254544400196ea00140098951002e1b8400f8b75002e1b84002801316da086c58b800d05022bbc51b894b056220ec55c8b1f0f62000436782790535007e5b8808913ee203200ec5cd0369005e0028b6d04362dd4006850f00820a040168aef146e1e545d885cd033a06d422f80c501920a7c5b880290d25004e5ba800d0a1e00145b9858505be11ec009801716e1004e5778a3711de2ec420f854300d100365ba802d15de001451b8b690f2a23bc2d7867116e200740068931125e24b41368b7d0baa2f2c17e8013162e13c4332819f16da01942738b2b1662198c059809f004e00b40028b690b5e00345be8aef0f2a23bc5ba8a370ce20074498801316e224bc2ea80650166027c331892d13ba2f2c58b819f16622cac2738b6d0cca13c417e826d008a17345578a470b8e117c14f87b709de0aac4e789ed0e2e007c3f44027884e009c01584ef13da15741e6801e805727043db8653053e1c72013c41f06da0ebc042401f8bde23c42f886f30ef2108c118401396ea2dcc00f842908c602b2006c01d16e22dd40168aef000a28dc5b487950ce216bc477803d0bca2ec45658ad5061e118c0b1801f162e25445b68065043620343b289ed001a240c4ee89df0026057c05980590e161c24478401396da0c3c3ca848b05c2010c0c387bd11da1514329836306ca0d8414f87790a7a2a4a006cb7516da171c2ce821b00ca0114013800d002603141c0807b013612bc1e5825d077200ac17187e51392271c1e687b680572dd42318b6d043617341c089cd061e00f427b876910020d845418534804f086c231830f0b9a0114523845f0ee60a7c3db830104ba05541a38692803f2dd45b9841f00a616141b688bc803b2db40028b3516e22dd45778a3716d21e5433885af11de007c498892f125a2df4411805905fa2dcc2c4841f00a60214516801d0349007e0028b71005a2da44778aef146e16bc5d8830f00562c5c4a5883b003e2cd44ae879515de28dc5068bc5171a00ec4068583120e240c4b689a90cea0aba00fc01f004d00ae5ba8005146e2da40168aef1762118c5b8830f166a1e5433888ef16e600fc20f805318ba176c340898f03be0c0419f836713821edc0378b8d180a00aa024cb6901ea) (ReplayFast.packedGroup 4 0x1c00286ab000e000c006894709c600545ba81a10c020152006c0150d56228c5b68cad16d21e7c00183b70e5e2bbc2da830f000e307c1a1807d16ea0c5c4dd846305be09a462e814d10ae01bc55587cc800b2dcc33689f7128e002c278801515de002428f834310a622ec54f8a39140e121421e400196da00340008b6f000a1eac1fc8023003a167404e8b71087e005c5b8801d0b3a00045b7800507f21eac0068abf06f60ba46328b3b0041005e6328b3b19f60a3c5a280170dde007a00ec00116de001400e800d0046251c4f985e30f56038401380010d562dba013c555051e282c50388bb0cda10f200ec00116de00340028b75003a008c4a387ab16e22a1c6328b3b19f600a4147402380022dbc00287ab001a2dcc0118b75003a2dc45438c65167631ac14780171599008e0008b6f001a12cc0118b7300022dbc002800d0f562dd400e8b71004e0a3c014cc6b05ae005c46c402780021aac5b74023800218a200eca3d18c900160008b6f0f560012007cabb16dd00160008b6f000a1aac1474005801a00045b781e7053e23046118b7100462dcc014800d00462dcc4f98b7100022dbc0f388c1053e2dd44128057000a138c2f18027001e13f400e4029921e167404e843f002e209446c8057009629ac1f28789014201dc5a2837b0a02))) (q (q (ReplayFast.packedGroup 3 0x242e685cb17ee003c41888330e260d0c134885713ee2dd42d5815b02ae00ca004c0050006140c35588a3061e001c00a8b6d183e0d0c0d08b7508c60b7c30084b50966006413440058d56228c003800316d200142e685cb0016000c0028bf70b7e16dc2e585cd16d21aac451830f000e0edc3cf84df0ca2147c33e84b3043a2db414f801b07b609a41cb885713e22bbc00488bb16ea16ac2ed82df0b0a295c34086c90122263c3e681c506c215643c4810b155627040098a9b1859002e5b9866d13ee251c1d6800b169a03ac5058a070f22003c652847d00ea1dfc11e89c105f221642a3884f0eea037a002cb690d56) (ReplayFast.packedGroup 2 0x2e00286670602000c187800716e626c44fb894702ea31ec317836f0b120b8c49f8b7508c6120a004c00316ea13ec16f8585014e0092002c009000a2dcc4fb86ab000e000c2e685cb04d20044588892f00cd00260028b7316ea001c27186ab128e005402a81a118ea2db2002c003000a140c355830f000e)) (q (ReplayFast.packedGroup 1 0xe451800700061aac002800b001a172c2598008801b1aac451800b16da32b400280070006005443b8b750012118c63b82488013000c5ba84630011) (ReplayFast.packedGroup 0 0xb6b00022dc4001801516dd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400089008004000004080002000000000080000008020000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400089008004000004080002000000000080000008020000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400089008004000004080002000000000080000008020000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 77, 87, 115, 157, 175, 182, 206, 219, 228, 231, 235, 250] 0x400089008004000004080002000000000080000008020000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
