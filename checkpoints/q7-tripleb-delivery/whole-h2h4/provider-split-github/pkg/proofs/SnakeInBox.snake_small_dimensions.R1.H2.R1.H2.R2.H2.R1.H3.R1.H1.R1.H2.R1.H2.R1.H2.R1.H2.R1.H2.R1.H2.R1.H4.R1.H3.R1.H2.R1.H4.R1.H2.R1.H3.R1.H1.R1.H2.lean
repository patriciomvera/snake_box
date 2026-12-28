import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023045f8b1)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1da1b43284d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc3d802fe)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e3346588b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1aa2744a815) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21e434867) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4e899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123816)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13625449883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a899)) (.fork (leaf 0x10116f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1a233c668cb)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c2344678c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x104a07) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcb58f240)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3346584d)) (.fork (leaf 0xd219431845) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ea1d432835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbc5712e0)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x16629451883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23bc678af)) (.fork (leaf 0x15623c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdb5af24a)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646b899)) (.fork (leaf 0x1de1bc35867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1622bc568ab)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422744681d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ca31452865)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc758730c)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d636c678cb)) (.fork (leaf 0xe619431843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1422644b889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11b806)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61b435863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1c22844e899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x124818)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b232462889)) (.fork (leaf 0x1be17c2d81f) (leaf 0x129822))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2644a893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xda19416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043f879) (leaf 0x13866927e))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcf597242)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1b434865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x6b056)) (.fork (leaf 0x1b62744d88b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1dc33837) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc05792f0)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1b43582d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44888d) (leaf 0x143856))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12681c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a631461883)) (.fork (leaf 0xc21742d81d) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e638c698b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be35c4f897)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12222408809)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11f88e)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b63346588b)) (.fork (leaf 0xce19431823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ae27c4c897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746689d)) (.fork (leaf 0xea1cc32855) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a432829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4e821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x18624c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd55a3246)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19231c62889)) (.fork (leaf 0xc217c2781f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16626c49883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1b235c6a8d3)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcd593242)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3446684d)) (.fork (leaf 0xea19431845) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39867) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x11d80a)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b435865) (leaf 0x10de14426))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdc5b1360)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a228448889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23646b859)) (.fork (leaf 0xde19c2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc5d8b3)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c2344678cd)) (.fork (leaf 0xd219c23827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2744a81d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1de3b4758e3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x120890)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d636c658c3)) (.fork (leaf 0xd619c31823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1722644a889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb956b236)) (leaf 0x1de2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d61bc3584b) (leaf 0x133836))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1942a845)) (.fork (leaf 0x14227448821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842f821) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a25449815) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb155b2b4)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae35469853)) (.fork (leaf 0xe21a433829) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043c861) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd159b244)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be344678cb)) (.fork (leaf 0xea1a432825) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2402803004003004)) (.fork (leaf 0x17627c4d88b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e43a839) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11e88c)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1da1c43684d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2444788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x202304588a1)) (.fork (leaf 0xc21742d855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc69873)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3584f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de33c5788f)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ca19422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc4d82302)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d6334658c3)) (.fork (leaf 0xe619c32863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2644b893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21d439865) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a433829) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f89d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd45a1246)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13625c49883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021c437869) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac678cb)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xea1541a815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021f43a83d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x121812)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a23346284d)) (.fork (leaf 0xda19431825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7)) (.fork (leaf 0x13e2744d88b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b435865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x16629c51883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdbdb035e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224446889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac578ab)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1bc34867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239464869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc8589310)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xe61ac33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1b22644b889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d42a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb8569236)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61bc35863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba15426845)) (.fork (leaf 0x1822844e891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd7da8248)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b234464889)) (.fork (leaf 0x10aa13) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f63cc758e3)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xea1941a825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2022043e879) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x122894)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1b434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e43b869) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc157b2f4)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe21b43284d) (leaf 0x110619268))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2744680d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xdedb624c)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742d855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e638c59873)) (.fork (leaf 0x14224447889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac3384f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2d4568a5)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da39462865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc6d8623e)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b633c658c3)) (.fork (leaf 0xd619431843) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ae27c4b817) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ea1d439865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb6565234)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c48821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13224444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd5da4346)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b232463889)) (.fork (leaf 0xbe16c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2644a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2844f81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xce595242)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a3144684d)) (.fork (leaf 0x1ca19431845) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x5b036)) (.fork (leaf 0x1b62744d893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe37c6789f)) (.fork (leaf 0xee1cc33837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbf57723a)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1ac3282d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (.fork (leaf 0x16a2a4528a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdcdb2362)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354648c5)) (.fork (leaf 0xba1542681d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3946a8c5)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c66891)) (.fork (leaf 0xee1bc33847) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x420740c815)) (.fork (leaf 0x1ba2744681d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xca58d240)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19a32c6284d)) (.fork (leaf 0xe619c31823) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22844c889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1942a835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xba56d236)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b23544a855)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844e821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19623445883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xd9dac248)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021842c821) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x20220438841) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd259d338)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de37c688cf)) (.fork (leaf 0xea1b432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc357f23c)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1b43282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023045c8b1)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21bc35867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2bc4f88f)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc4581300)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c32863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11a804)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e635469893)) (.fork (leaf 0x1d21a433849) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x123896)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1742681d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16625449883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b23544c859)) (.fork (leaf 0x10a16f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac668cb)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e2344678c9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021f43d86d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xcbd9031e)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a32c4684d)) (.fork (leaf 0xea1b432863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x85)) (.fork (leaf 0x13e2744d893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39867) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbcd722e2)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x15629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdbdb024a)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac2782f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac568ab)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2844e81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3583b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc7d8830e)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619431823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1722644b889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb7d68236)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x20230440841)) (.fork (leaf 0x1422744c821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x124898)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2744a893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc728e3)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xd219c32829) (leaf 0x131832))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x15a29416825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2022043f841) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x122814)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3344684d)) (.fork (leaf 0xda1a432825) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3646b897)) (.fork (leaf 0xda1ac2682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12689c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c631461883)) (.fork (leaf 0xba16c2a84d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x14227c4e89b)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1322240c809)) (.fork (leaf 0x17a2744d81d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc658523e)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d63346588b)) (.fork (leaf 0xe61ac32863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xea1cc32835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb5d64234)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a432849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4c821) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x18628c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a232463889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba36c6a8d3)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234467891)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1021fc3785f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea15429845) (leaf 0xcdd94242)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3346284d)) (.fork (leaf 0xca18c22825) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x4f01e)) (.fork (leaf 0x1762744d893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1dc39837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3284d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1de33c5786f)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xdcdb224a)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1742a84d) (leaf 0x128820))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a22c448889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ba354668c5)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1bc33863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc9d8c240)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d636c6588b)) (.fork (leaf 0xe619c31843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1722844c889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643484))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb9d6c236)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b235462855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c27847)) (.fork (leaf 0x1822844e821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623445883) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd95ab248)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e334658c3)) (.fork (leaf 0x1021842c851) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2744c895) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb1d5c2b6)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21c434867) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043c841) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd1d9c244)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c6584f)) (.fork (leaf 0xd219422825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021e434839) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc2d7e23c)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1b43284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f63dc798b3)) (.fork (leaf 0x19e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742d84d) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3384f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3544e895)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be33c4784f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x18620c21803)) (.fork (leaf 0x13a26c4681d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11f80e)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d636c668cb)) (.fork (leaf 0xce19431843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ae2644b893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb4d62234)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f89d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd4da2246)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae33c63847)) (.fork (leaf 0xc217c2d81f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16625c49883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63ac6d8cb)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234467891)) (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c6586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba15429845) (leaf 0x121892)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b432863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x87)) (.fork (leaf 0x17627c4e89b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be35c6785f)) (.fork (leaf 0xf21dc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba16c2a853)) (.fork (leaf 0x1c629c51883) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3ac678af)) (.fork (leaf 0x15a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xdc5b124a)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16228448889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1bc3382f) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1a433827) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xda1341680d)) (.fork (leaf 0x13a2544681d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x120810)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d633c6584b)) (.fork (leaf 0xd619c31843) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1422644a889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb8d6a236)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xda19426845)) (.fork (leaf 0x1c22844e891) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x1922a444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd85a9248)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d234464889)) (.fork (leaf 0x1021842f851) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb0d5a2b2)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433849) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043e841) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd0d9a244)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c658c7)) (.fork (leaf 0xea1a432845) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e43a869) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11e80c)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee35c63897)) (.fork (leaf 0xe21b43282d) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdf5b724c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xba16c2a81d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x114621440))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394568a5)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x19222424809)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1ea39452865)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc758723e)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d633c658c3)) (.fork (leaf 0xd619431823) (leaf 0x12b826))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13225c4a889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xea1cc2a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb6d66234)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1722d41c835)) (.fork (leaf 0x1822844f821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15224444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a232462889)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2644a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a433865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7a0d416825)) (.fork (leaf 0x17e27c4d81f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xced96242)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca19431825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x6a054)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbfd782ee)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x134838))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd219c32863)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023c4768d1)) (.fork (leaf 0x15a2744888d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xdd5b324a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x12e25449883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235464859)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be35c678c7)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c66851)) (.fork (leaf 0xde19c23827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x102a03) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcad8e240)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1c61cc33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22e44c889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbbd702de)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba16c2684b)) (.fork (leaf 0x14e29451883) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc758af)) (.fork (leaf 0x13623c45883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12581a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d633c668cb)) (.fork (leaf 0x10218428821) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b635469893)) (.fork (leaf 0xf21a433829) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x20220430841) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3446788f)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc357f2fc)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xda1942682d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2b452825) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe05b924c)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x273c39f44318912124403784b103e510be28785110ec510b647c81bd11fd10a60fd879b0de21ba2213c1390941107e539879b07db28b450843eb94d20a1c03c80c487cf1e143c583b087c30a1c0e5827687bf07ec378871d0dd10f760df827a87b3292451389db14b90f563f087e914fd0f465348085050e03121e4c89d112e07d21e3c6a514d10f162b68536876324241d843c3927624cc53f43c188260fe41dfc39d073e07aa0ecc1d911ca0ec648681f4875f1aa453443ad959e1eaa1d5ca3b145a14fa1d4c8b3116e07ba1d3ca6d045a2aec11443a3882629a20ecc8e103b223921cdc35d072f0e541c881ea86db29a420e836b80f603021b2c56d14d90d7618e82c686b70e6c1cc81ea86970dbc1ba81f286733bc478042bf857e354219bc2bf1a9d0cd615f8d4c86670afc6a5430f857e352212cc25918d10c3612c8c6686170964632430984b2318a183c25918c109b61368c5a860b09b462c430384da315a180c26d18a90bfe1368c5284df09bc61e42fd84de30ea170c26f18710b7e1378c3685b309bc61a42d7801630b2155c2ab17b50b561558bd885a70aac5eb42d185562f52135c26b17750a4e1498baa859b0a4c5d4429b85362e72130c29b173509765c6825d04c22dfa165c25d16f5025e5328096859328b431f87aa858f102c1fc42c58cfa295c3e742c394d200fc06042c18ede1bdc3a2406980d207aa15fcd450002351a15ec07b00e50ae64c0898303dd0ade52989b08307060c3a34043867a010c1a242b58e8a2bf43a142af97662ed432042a58c9a29c2137cc3103f630ca136cc4f18a204ee09d8a6c84cf30fc5598c4084bf31ac38c8c6c84b3317410b8c5e8483307460d8bf115562fca005c00b182e301a005c2af056a0aac5ee82a9179e0a945df8293176209bc12c825f04ce09b4120800b1dfe3bf45a0400b80162d3a120c24116b909b61368b6684cf099c5ba425f84be2e1212cc259172909be1378ba2856b2f7c5f742af85560aa41358c03180a2fc45f98bdf17d62f6c5e68bbb17662a8c5da425d84ba2da40fb8b6a84bb09745b642ab97a2083c5e942a984d60a945de426b85520aac135826104ba2e3c5c88b8916fa2dfc5bc8b6d01e62daa155c29b173d0aa61498bac854b0a9414d826f17410a961498bae85372e5c0018b9885272e940fc8ba684df09641358b9284b3097c12c8b8284bf099c12f8b7284cf09b41338b6484db09b41378efd1df62cfa137c00b169909b61208b5a84d709641308b8084b3097c12c8b7084bf099c12f8b6284cf099c1358efb1df22cf2135c00b1695099e1208b5884c3096412e8b6e84b3097c12c8b6084bf097c1308ef91dee2cea130c00b1691097e1208b5684bb09645af825d04be3bd47798b3684bf002c5a2425d84822d4a12cc25904ba3bdc77a8b3884bb002c5a3425996aa09065328b50801729845a1400980122bec005423d80122be4005421d80122bdc005421b80122bd4005421980122bb4005400780122b4c0054005800a2a3c0034217800a2a34003420f800a2a2c0034003800a2a24003400180022a1c00141fb80022a1400141f980022a0c00141f780022a0400141f594ce298c53d41f394ca298453c41ef94c6299c53b41eb94c2299453a41e994b6002a0f3c9ef0015078e4f6800a83bf25c400541dd906e001a0edc835000d07664188006839f20bc00341bd905a001a0ddc82b000d06c64068002833f200c00541998e1e001a0cbc70d000d0656385800683271c2400341918e0e001a0c2c705000d05e6381800682c31b9c001415d8dca000a0abc6e3000505263708002828f1b7c00141458cba001a0a1c65b000d050632b8006827f1954003413d8ca6001a099c651000d04ae3278006825318a400141198c4e000a08bc6230005044e31080028223186c00341038c32001a080c617000d03fe30a800681fb184c00340fb8c22001a07cc60f000d03de306800681eb177400140f38bb2000a078c0070bae0012077c0070baa0012076c0070ba60012075c0070ba20012074c0070b9e0012073c0070b9a0012072c0030b960002071c0030b920002070c0030b8e000206fc0030b8a000206ec0030b86000206dc0030b82000206cc0090b7e002a06bc0090b7a002a06ac0090b72002a069c0090b6a002a068c0090b62002a067c5ad001103362d58008817f15ec00440bd8aee002205dc575001102e62938008816f149400440b5887e0022059c437001102c61868004815b0c2c00240ab86120012054c3070009029e1828004814b0c0400240a385fe0012050c2fd0009027e16c8000813b0b54000409b85a20002049c2cd001102461638008811f0b14004408b85860022044c2c1001101c60a3800480df050c002406d82820012034c1130001019e088800080cb02b4002406381560012030c0a90009017e053800480bb0294002405b8146001202cc0a10009015e04f800480ab0274002405181360012027c06f0001013603680008097019c002404980ca0012021c063000900ae03080048053017c002402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2523b2c00105b51876001861c8ec308644ba475f83f604523aec1f900e503260648a688eb303045344757818629a2063c0c714d100b60fb802c862300141884755842e052a3a9c21b0a5101ae001806a8dd307ec3744227844e29b2114c22914d908961128a6c859f001c167422b845629b23a8c23d14b91d3e47f8a708e9b23e4538473d942629ca39dca1714e51ce65078a728e6b28645394733942a29ca35eca1114e514e629c8a728d731ae4535462b83f218aa35dc6bd14d51ace3598a6a8d6f1aec53546b58d6a29aa2d7c6b714d50b8600485ae85a71c5c4e7874285370b841698c25184e09046038c0d17ee2f7c14d42d385a61ccc39a82d317be0a6c5fc8be105a21a2c15782cd04c21a941658b77152a2de239ac2d317e62fdc5ef829a8e672fc45fb8bdf0535171670385c51c111cc620c893907f51c7664e8777193d178e0fb88410c0e178a387c91d124229fa386c04b03e51c2e4dc8b2313611a963528b8a8a9b153476247098a9a3b0a169c2d318250abe1578bb68d171a2c5e244e7846608c40f982eb09ce0d1232fc31d0642279c4d841c98392197a383c209156a0832382c5150a0e29f2381c81f11d11bfe6da83771b6d197e0fc83950cbd1bbe703890f1c111b9e19e80a7067d1b963fb85fd0ed91b8e69582a91a511b8667f8cdb19c51b7e6da889f1b6d1b761a28a9306810e8e1d182c28db729b411582230952015c30746d99392195a36aca27144229fa369c3fd15be0fda368c9e70c2226c2358c2ef0aba1222357c90b120e29fa356c8b511720f161e28a728d570bac258848c8d5329a40648a9301891a9e50a88b485af29b4117822a85671c7439181ee85530acc536426f851a09ca136c15b04e509ae398873303dd099e0fb85e284b31cb439381ee8017099c353825904da0a4c626826f00162f7c1358be705ae09045fd400b85ae09041548bff182a002c61746a784be31da133cc89190e1a9c1338c788d4f0a4c6248305061a0bf612f8c7485270bf435382d3182a0a4c1548c008d4f30ac1698c11180d0b4e1498bfd17be0a6e12e8be2852709741358be884bb0b4c35386a905260a6c352825c8d530abc5dc46a78d162f1a352cb870c162e2234bcd37000e34e2349cd71000a35ca348cd7f064236022c5ca6b1c6e162c71c45c79d32140474d454d8b8e3b042a68ebe8b8f171c53942d59dc208f477142ab9dd2002477542a984d62fb4155868b05522f2a135c2d50d220abc13546918d162f22157cbb3055e29a40438bb48d1f29c46b188271ac9088e1118a6c8d172f041528bc28d0736bc6e18dc51b6a36dc6d48ae51b41197e03e80728cbb07d410781f28cb717bc3a3465980020c6c32c46559142195232cc2e505b5195e4dc8b251365195645381f48ca725dc328c9c9136d193e20981448c9b19942f485e28c73230c31a862a8c6304ec15282228c5329ac30c86278cc619940f74625907e271c4db414590a2215c1fc41118ece188c08881f4827f29ac09f81450d69188e3b181850ecd18861c7838503e5178653681310bc107a653487eb03d2126230fca73141e2cb450b422d845a29b230dc9b3162a26ea29ec53d14e5186653586b70266185e36181f489cf08bc118823503e60e042738a7c838707040e181ea80df0d140218491091202c403781f28c2b028c0f946138d4e29a22aac555046a0822273c4e707060d12308c84f10aa07ba307c4b1096607ca306c8e5163a239a099ca6b0d6e04cc35945f784e609f456887ce8bc308c411545df846607ca2eec9cf13a20bbc19e45db8fb61f7c534841d010a03022ecc91f124607d22ebc207153e082a2eac12108d1174e2598121091917462558ab90949173e10b84b3024206cc0a545cd8f1e1e2c53f45cb908607ba2e4c6691261171e75f8ec1145d171648d891503e9170e42289811365170647e8a708b7f328c65c45bd99de08dc678414992062c2447e4117822e05240f7444d8896113225ec5530415055e0ab84bc8b771bcc37445b99d56086c756447d8fb61fbc23e85b7959a09ca260c2ad098112e63ed84b88b6b07d440d88e88b67284c58c8a188b630fec57383f6854b0a9453545ad9bb237b22d5c71713ce20fc29245a99c86086472245a593ce26f22c6cecb0b19168e4b28a708b3f2ba429f44df89be3b522c6c4df1da5162e4b58a708b131114296457d8fee1ffc2608a6c8af315e435c457b84ea2b24138457996061aea2bbc7db0e421d040ca873e8aeb1c8452a89b88adf25bc30484c88abf198c315455b904624022a0c54f0a7914b6539856d089914ae4f389b48a4f1c5c4f38525936e2cd44da45218ee21dd453f45138436144a28ece7b096a39f2289c4e5095a140c29444f1922e29fa26fcecf043a3b42264c4c914d5131e5358609098d13363d0879f03dd12ee46784ba8997294452f44c98d662c2c35a44c794d61fdc33386b28933126453444c183ae09c225fc717137912f60a3873e897723340f744b98fde072c139449d8ec62c443b2449b9132226c53f44998d422c2c34f447d8fde0f7223dc73f16221cf223cca3d147e29fa235c825111111a62468ad9091d113653981c5089911765388901165e23ea227c88b16422222226c54b0a7d11064e78717087f279c21ec83f136910ee10e857c88731f6c3908432886f14ec53944338be6) (ReplayFast.packedGroup 6 0x29fa4bdc2d312eb2c343a049739cc639cc7414971895a29f24b7c13b094125b61fe8ae307f125ae6668ce292cf208c0fa494594e20ec40fa88230ed525061388abd04ed16d60ec83b10c7a16d249bca6b0d82192435c492d8a9e14e2492c81f14722382491c64b0c55141628284e2924329a44a685f314d218fc3f386a0923f0a0c151827692071f6c481491d915a22a453f491b89e600f419e4917844e2adc11441e383de1c9413341df83be29fc0f181e7136924563ea89038e261f3a288c5110a1a2222480c5eb04cd1c96394872503dd23fe4f087750ecd23f6156827c91f7222444681bb022117b62f6826691f3112422381ea88bf261422f8a7291eb1cac473c9e71361237619f8ad706852366534863b0d820f1a469c287037e09f2320c64114d10aee39089c913790a9e15382bb14f9232e09284ff05de1ac45778486917f0b8c3b248bb94d20a6403c8758914300d444fc2ef09fe0cf244dc721139e195a44cc5490a852246156828d029e09f236cc7210db1221e5398a2912ee1af2441c6750c550cc6197833103d521fe4be897f03dd21f64be8873904a1e3a1ecc93911c108f64a0823d0fd20f62345ce7f0d1521be72e8e7090db397473643339ca638bc19948039c1638723e3cde11bf91f0e6f08df68f8336ec6e847bb859a36923dccd911b491a5e6c88daa8d231a5c34847b599ea3422371ccf51a1d1a4e1838cde8d1f332466f465d9992339217fc2ff1971097e12f8c948c6731f464a45c784be323a2dccc7d191d0c3e18086e31b790c0616686931b4d0b362dc82cd06020c3c6ad45b98d1e364a166c5a1059a1f1c69045a18abe1f0c685455f86b61f0467b435b860e1eec6704307860e1ee4665430785fe1ed465d42ff85b20c1c65242d984be0bfc64842bd83f2004c1ad82bc84bf0b6412f8c7e80e707e403d81d500e510d61c788a5115e0e1432e4339919e18cc0fc879d0c96157a04cc435013109462d0825084bb097440142af84ba303415785c718450b6612e82d90672303a2a6c5b90a991f7e3ef854c8fff16e43ff48658fbe1ffa431ce771d11215e73c8e86908739dc74348399cb239a241bce591ccd20d671383369067380c70c48319c0a385a417ce031c2d20b66ec8dee905736c46e348299b66371a410cdb31b91204e1858d9c857f345415f480f9a2e0afa406cceb1a01202e6768d029013330466a48079986335a005c00b196120160058cae9007303416c425d900609745f2480397c22fe2155ced905550c3676b82aa860b3b6476e42fd9dae3b72149c29319310b2e1498c9680170a4c0058c9a85370b2c640429390060bf4186830505360a4c625480385963212400c2cb19050aae76d82aa89bf3b3426f454d9d7a15323ffcebb0a991c2675c87088ff33adc38445b99d2e16e23efce950b711a9674986a48f973a44352468b9d1e1a2a2d4ce8d0d150cde71a8336866b38cc19a458b9c6216a42c58e3c8b5316a472446e39b461a4e3478d8e8617358418543099abe0c22181cd5d06051a466ac83008d1f0c3c34886931aae1a3c6b346938d2635d2348c6911b050afe69382be85bf349416f42d19a460b4234bcd1f05990c3e3e3830f0d2e34743718d2c8d2f1a5c69d47c79a0e1f0e67987c199ba1eee66387b9996e1ed66508307991a0bfe12f8c7a85b33084157425f8b8e097c18382ff1886307c16c425f84be31ba2e3cc0b06732f845fa426196f2098216acb7704c10aae19c82ab05aa3b9a155c2ab1ddd0ce619c85c705aa3b922e3c2ab1dd916e62dc8ea90b8e3a822dcc5b91d651a963528ea70b8e3a7a352c5b91d611a2e3458ea50b8e3a72345c5b91d5d0cde19b858b1c810cde2d48e4c866b0cd42c58e3e866b16a472543338666162c71d43338b52391a185c30b06661a3c6b743338d2635f2185c6911b150c26184830b0d1e35b2185c6931af50c263488d8886070c0c184868f1ad50c263498d7886071a446c3430186020c0c3478d6886071a4c6bb43018d22361215fc2bf06021b8c69a43018d2e350a16fc33705be1b8c69942df8d2e3502168c33505a21b8c69842d18d2e34fa166c333059a1b8c69742cd8d2e34f2165c2cb06160a6c62383028597097c63942af855e0c2418082df18890abe12f8c7084c30b4434582af059a098416586a48beb17d401f8a688f6725fc37a879b0dd1185671684151c550b6e4b38a70818700041a280430c2a0b6a060ca69007a030c060833b153a1882326c2b30c2207bc302864c8d4f152c2b086a68f630a14092820a8f5b08f45238a5c887b07e403c80728237273c21e411583f6112408d81148cb71dcc32d463983f2198c31c47a983ee19322ddc1fb0b75175625985d489970004172844705b504d60fd815f026a0452004c00909951a8e0fc855e8adf29042138a6c8a5315bc53543dd850e0f7225bc507043612dc1bd85288cc329a43518b07075d169e1398abf04ed13be208823d09de160c2d34097809e0a9404b40a7814e02c4246414b842e12cc09781a10242052a29fc63d041e1ecc49086608a7729cc29f8aeb0a7510b62168a70815f083c05747938a7e29ca29bc53714e51e4600388068f1f0004407478d843a29123c5c00510711e2611e85a6818b031453446a18d4229a234fc69f14d11e1e10786608f0b2404538476b920629c204ac2a514ca))) (q (ReplayFast.packedGroup 6 0x2912572c021003e265c5348ab714d528d651a8750871b36d41c68db6910b22146d043899b6e0e246da48039b6a2b946db433390060cca2e5c8490b952dde4b08b758c1222325b9ca6b12c21aca5b8c96116df24f44984b6d896604c45094b6b8c9229c25b4c15502b207aa548ca9114d12d9e12c89b0820f25c4083810d0c1d2d966718cf8955b17cc55649738f962ccc4b94b63806e068e0d1818680131ff400445df8462177a5b0c3930a9e150a5afc9df13ca1aba464ca730ada071429d48c5918a23240f7439987320b8c1898a5e864705ac006832300662d6a5aec033067915560df85548af315e45354b5b805a07aa5acc60716af1c545aac5e904cd06de38a87a8832313ac0c841b5836a06dc53e46819666398a33fc1371425190631d81f489cf1a0433f81ee810f021c320419191ba00e427340ad83221da2054c0a9015a1b72037c2ef00dd2d4e4e789bc96a30a7c1024b4f80720cfa5a6c03903e52d2e6d08dbf1b821b7c6c687b8969319dc4914a4394e615cc53888c70e6514163ac805b0ead13963fa8a428373139428241b3993a327c0d981b903e5185e3608616968f0bbc275833c80db08140368208968b0ba41a24b438c1216ba5a0c6fd13921cfa48ac7f712291ae615486b8967f12c41758486967b09046034b3b877e2b862a58a4895270e5c4c24a8f8cf21c7c30285ec94f30aa4115495386762b841a14949842e07d241ac94912a629fa400ca2d14f11f7e53b88e285ab0b543ef46158c2a20d2199ca930c2a0cca345c2d50d1516a616a85a88b1718542c54691951e2002166c9a90d21098654789a904c20b346d5430393520c0a2afca8f04c2157c687430993520c22409c9a910250b2e54782ca85372a3c14d425f84c22a3c12f4293951e0a4a180ca8f1352098418047bb84c22a3c4d487ba8d272a3c130869286b72a3c130835a861f098454789a9061e37422e3c261151e171a2d0ca8f04c2168259cc261151e157c68442ff951e098417f42d9951e098416c4241951e09841204307951e09841838ce49013002c40448078016201a432c2d510c9153616a854c8fff0b543ff46a585aa1a923e5c2d50f9520e65498838906f2a4c41b43358c2a0cd219bc6151c520cda59bca931ca92cce5498e56965b19ac33781ee9657254c3a84b258cd619bc15c4b23826e1d7a590c4d30a02149258ec7d715f52c6e0f9860f05da122a58ac15f02c607aa588ca6908262862587c13904552c36332872d04cd2c1e0f78af7102a2382582c6650e5a2402581c16902d607aa580c5bd19f92bfe53580eb0bfa1862576c65b0bde1dcc5764afb8fee1cac3e74a91818e2a440624af991c62c6c4724af79182230c0f74af58e8e2bb6587874095d336d421a8db695c729a42098adf80661d6256cc03311b92b5653482870d510bee17d876a95a70dd401c834295a3167452a85a6959f0c6c18f81ea95970a1c2d34ac982aa09ba55eca5511e92ade60e86c918352ace2cc835c8edb1fdc3b64ab182ca0ab413c4aaf8bd22ab63f3873e9557098454782d90e3a16fa554c37106e629f2553c95b12612a8e042808711c12a7e5348757153e031a508ca1114e117e62fc85e704cd2a8603f823304192a76092803d09fe061a545c4df0ff216345454a9b8a96072c2eb4a99907621040f74a958b3a165430f4a89850e16542d3480585b6256c2d8400b951e201454a8c8b034a2a240054a958596002a0d2c1a518f12a4e727845f1ca12a3e61f812718810b564f38ea284c309842fa82d4951b25445344a8b9dbe0aaa544c29b0525015602a80510189033e25084a5019e25c2543c15b150b14342714a838cf6180c2f64a818a1a1282023c159006100be023802f0059146e28d850f136929ee0f7825912f719ec30182668d8f19dc33d81ee82031dcc38b897a806300c401640f981f2040435a40f78d7203dc35946c58d8a1b1c53f4a7985e218fc4704a77960e23a253ac1db039e238a537ca6b03ea17fc30c4a6793ce182412c88fa808b00bc022802c94cb143c2714a63939e12fa173c2e714bd29864f3860911111bb60f782590e021bb252fc2f90ec9297601a802c94b715142a1499b8256266a524c56d0a85263e307898b811a263a0a1c2ad131504f609e81430d69278651f89e0948b1dbc0fa4a438ee21d9a520c2a50445204628e8e82828320443c7412b828204ac35a4a3b9cde3a02518c4fb055d28be4b885510875288e177833a855f155c3c4425d9bf6383a120c25d04820aba50ecd951b51286606280290eb1069664e81a5193d285e32581ee8ddb0ae43764149829229c250ac5730ada2692509c4a515b612a2508c90d0c921d3a507ce5f1cdd282603f82450e0d27c64ba874293df0bf418649ed940227f44d849e98a96150a4ebc98113ad176670385d91c1127864f1800893b3273c4d949d7902a1e3a4e9c32b064a07aa4e8c1d303aa07aa447c88d163e223a2d5c9cf0b5526a66a982f11aa925c625789708dd70a441418a7c8dd31bac37449a58e662cd439e49a38c1229aa4cdc13f11c9190e321863f0eb1265e60e8c1b0212043c0f949958dd207ba0d6c1ad0ea51bb60f786ed0dd126466ff8e12931f01d43ae40fb81d6039c07d8110931705941384989816e29f24c3c3c903ea208c4494985881e0fe207ec73f01fa1d124bec9c3139a) (q (ReplayFast.packedGroup 6 0x1cd25b8c66916e12f6e334894312612f6647c860f08d12f5e39587f70ecd2f564f3825913792f4e49783f897a30e4c2058144979f0ab41384bcd92c223ea5b3c9e716cd2f2e14288fc8e7b29cc51688b50e790fb653988bd07d92f263eb87ce97070394070860917052f1e09184b3091d2f163778df2898b157410244c3898613140f94b8d8c022e325e1c6090fee188a5e0cdb5115e36da5dfc5bd19f12ef650889449777208c5224bb98fa61f7453f4bb78c021dcc3b34bb5948a1bf415a4a5794ae2ece3cc8914976301845bd4baf8462082a5d6c64b0d65190632081d895ff242457f4bab8ede1d0a4bfc97f0b752ea611a822f14f92e9e00b8011077d045e08b86a095fb1e6c3ce81ee884f146421348d994e6234439c461394d2184c57e88d89353346c14f8d18852726a41498ac519250a4e1498caa958b327464f8ac5191524063378900932b21fc4ca4ba5872626125d1c6cb0d9a07d25d0c5990b6102461028091040d11660e0845916452e7e0428299173b0814101cac704052e6e154827d037e29b25cbca69050e14121b5ca6906d607aa5c9c2f50ec9109e2b68426889b11345394b8f8cea19e40f74b798c6a18aa495c92b06420fe2057c1f30bbe020c028c06116f201440574b1393762c4c4d84b8788160bbc0214b85851a16da4d1c2a913461d9a2dbc5b704e9105620a88e4970709643b148fd837e23f25abc6670f9d2d267078e110dde37cc3e1491193ce12fa278c91109e12cce3b786f90e892c764af82db07f5209e4138a70961f01041334b05810a0812468c8d114e12bfe40e87de8f53037c3d44aa58c222d6254ec41114f92a5614382728c2729a431d86c10c252a0e1058aa504191ea615987a89017202c66d8ce694ef24e445e893094eb0a1c0e5827c8b2f165c5394a5f8ac228a446448398cea19e415c4135823a04d241bcc0717be090219bc33710710c0e19b883685a30b4418142cb859632aa4d4c293195920e6599883886172ccc7324309861226a41858d9e94870c246cd4a318612366219ace250669060e2fa81828fdf15cc536429f853e1fbc53449e181ca260430882f10f1d275e3338b1c934b1664143816511f9258e458863716910b9e192839105cd00264f28008929315b4521489994da15cc58747158e2a2a0a446c0e915fd21f614c8a9c8d4721144eb463389d61404390865689f3233443e43d18f2e18dc441432794d2103c1e842bd801a0af202fc32700bd115e4258b048733116c1cc41b78c0606da20dc8a50c4222bc4a443db92c627820e7c1cf03b629dc53a43cf883628c2058c0a30162128a1ddc6910c650166538805912ca29aa1dbc81911d50a2e3ce879b0227216c42c81ee80cb28b439940638f321af202fc45714bd016653681bf00c6017c1db828b00b20314089832114e20eec1d28a6b16f2019453988b506720f3c2ce82570c210f3e19083f88773388c19a425794e6260c20f42538c121d8a032c59507f10166089828b06420edc0328059074a094c1d3825707f1094e12983f885172144089405380a600b2114c28904fe29f20d8c97714521cd2089c20f074a018c02c806500be0f5c1e783db07760edc1dc811314e222643518b8f172629ac4468b9703620eec301828b074a0edc53682290c0619945ab422994d203144c2859504a629cc11488b50ae62692145cb85036e29a20d8c1b1170a29a4104820717060a24145827f024e29f438b843315520d0c1a285f509f211ea0d8ca6d14e22a545368a7111662e1c2b98a7111661dac0d8856d173629ca5c3cb87057228b44b685950b3a1af254ac1ef173e2e742b98a9512d92e7e5c388b505722e7c20f859d12d92e7e2ca896c973b260c2b68a72973728b439e4b998be617d419e4b978856163c2004b95916a29ca2f4c5e916812e4e3518a71062a29ac446c9e714da298430488251046223412c83a705520ab408849a5945a2692582c60316092c363018b0c971f226453683a507762e4c1078a71074a018c02c806500be0eec1db83d70772226435183a7055229b41568a6b08a60a8c158875d116a2e542ca859d0b32161c1298b79018a28b43cd8b8f13021cd430d8573044e04dc4e98b9714d623dc30484c8972f275c2808b90972b29c410783a500c60164032805f07760edc08988990d460e9c1548a6d055a29ac4b68452972729cc2b68b8697232aa41a24b8f83de180c0db445388a62982351ca7114d6192c1d382a90d4604a430486b28d4729c445b8a6b0c961a8c1e84b8794e6165429e46a38c6a1a8a533c9a514e522660df8a6c88a72094533411388a6044c2ca8a6d03ae15b42228898822729b40df8a7111622e1c0948113169229aa5c3ca73170e0ae433d8a6a970f29b45398a5314e222c45c3866914d52e1e5348b8500e6031c516841f007e1cd42b98033170d2e363b98768971728dc3a8470185522502374c7010dd12e260eb8a48970b0a1c104445388a624f456a445394e222c44988a5314e616740e58b8488a3114422981ea970f29b41138a6b14f6000409b81ea970b29cc29c8af30a792e0e14282088c2b185441b4b819b1a36525bfc389071a29f25beca710ddd0146028805704112dee534807f0d512cde707858b966e387c2c54917922e29b25bcc05f00ca0822030c05b00c208221e3ca69078e2bf43094a458ee6) (ReplayFast.packedGroup 6 0x135c26a852c97071dcc2f7874096e320bc30a4b399916125c59c4b598c0e099a59dc2a304f921ce40c8872924b18fc4924ab1837e2ac2349c54d0e121a4a59cc71d08212626458898894df03ac53744019b42365c3418da9014e2d2c6f48400961f207c470478395fe19023bec77d0f0607d2056c19701590466535811902ba2e0a584c81909f115ce2b9856d0e692bbe53587f70231078e53587f703c503d667780f519e12aae30b888d0bfa1aee58486ba94f3044c4f7c95f126126a639586090fee25943b188fb02ba1842200cdff04d6384c6f28400823329ac4b286090d660464404c611101124b654e8c1691db29cc1c9892c808323b4020498d82621d5248dc9a7135a1af2476c1bf14d920b6529885116e1010602084db09ae0a1413948098c12259409984528fc71f8c53f48078f361e7458347f98aca296a26fc4df0b491f066f38dfa8f77125424846a1914a07d2014cc1b15ca00a40f94693861e0a544f745eb8c0e2c3a200cdfb0772383c340858b1ce6397c7418e6f0ffe3a0418786a513de02e63fc8294816702cc54e8344816702e454e8a7d016610022f1ca730a8a15943c945c78a8a151c53e40418082199c53545bf8ac228a4244404180821f5c62787990bd501066278041116a29c22d6cc2917be2aaa2d2c8070f8109866148bdf135209822d0c8071059163640385ac84bf2f7c12f44df97be30a43dd44c797be30a4349435b97be30a41ad449797be171a249cbdf1852168222ccbdf18522ce217fcbdf18520bfa16ccbdf05b109065ef8240882330a42df430798522f7c18343af98522022005cc290016330466b430f985a137a14acc2d0b1909ae4038dd481e730a465f40bf985232f2053c8071bad010628187db008229c2045c5610a961af2020cc4f14aa27ac2f5879f0f4201043cb829514c50106020863b010e313c2f58a6d039a049426a84cf09b227ac04580bf0a1e03cc24680bd014e09aa14acb590571029e119822f014d09ae142820c81e71cac3cf87a10c2229544bb8a290e6a26f451f8a3d138a263427c84cd01e6309430388a5123a1fc408840bf839a152c2498207012202fc11980a78a16183c54e80428117135426784d909b6135c5424041989e17ac020894d189e049426a84cf0f3e1e8439585a515de12242b085e3160d01066278a55024a135426784d909b627ac1878c1300821364267830f189e049426a84db09ae31340458951067a00d453681c508b22cea045ca2912ee295426784d913d61a842fa833d081623843068819131a09ac50d88ed11e6131a020c50d0a1e142c3958c57039a1e7c3d0861114da022c4a8894f00860cf402083af014e1cac52a8977145226f439a89bf147e28f43628a6a814f174c053848d03e6177c24a8497041e29e462c8a6a81171a842fa833d081610442038a5513d607343cf87a10c223154246891b092a125c14a82d70116061a2f5ca5518ad178e2f585e28b4b1cac4e38a5512ee20fc2d24c5992ca114a62bcafb14d531564bb8a29137a2634470426b94aa1e7c3d0861104d626f2492c94d1249304e1a28951061e304c1a0498990a22622249c1250a96124a629c3c9111d31464b286051111313e53984d5099e04942a5849314e6135426b849503961e4a5c8ca9d17213136092854b09112cb64b28a60931324f452c8673154d24de52c86730f9d078e535866712ca24dc53740f383de2cb430380f303c5246e2468989017b122405e848c861f104c48d43019852201c5ef83010f8230bc1874a8b985a1ffc545455f98522f7c662835b0dc6157c2de8cd8989700145224c4993921c844d944c38986128a623ca73117a221a622c609026623ea621c60913ce1d9a620c6e305a130fe09d8762987b14044d94c3b823a131261cca6b12c22d0a61bc34b11b930d62f881f4986704cc5e64c3189fe0cea617c8031b4130b676387ef1d91201e6e58a7111723732392cc29197e201a370cce90dc1093609d87ef1425092639287f70f9d03d6126824903e503ce2f580f501e62c3c27f8340985722c449e88e4985332cc0e68cb4960329b466d8ce71601309e20983f8984b03743038c028a7b29cc29e85369847124455a848c9843177c3834c1f8b3a165439a48459c26211260cc6811ce5214e426885303dd305e2fa833c96bb10745ae4c158f6a0b32609c0410d4130461778344981f19c44298b588417152c10541dd83ba222a606c8b514e1302e2cc8142980b07bc462878e980718444474c0187420fda5ffcbdf14d6301c55b82d897fb177c1164b3d97be2cf25fdcccf19c62efa578c60912ca22524b9ca311b59212e4a6863f11bd21161dc89728f2f211442581ee8a7b2bc429e47958f2a1e5c0f74245869609145544bf98246081a424c1f903dd1c564248714964f021c04288e281ef0ec447688f301ed26de4dc8b27136d1f1615487c50af52fde2ca8a9497eb109420483fa97df29cc22a88c8805300a402583408d570bac3558ab509212a762038a9c8c4336d43108db697db0b4467c8d0c97d736d420d8db697d3162c72f4be78c7a07d25eecbdd0e712f960df827a97c718fc5f04115826e0452168c9a905a10b364d482cc85bf26a416f480f9352203a15fc9a9057d0c064d483008f7726a43dd430f93520c3a577c55d024a121c577848897c328b44704bdd962e)))) (q (q (ReplayFast.packedGroup 6 0x2caa52ecacf14b92c3e4b08a608e4b307460d8725132d0a8627e8547082e0a843c44afb807a13fc2098acf068d2bbe5398a5500c528ce51982cc800b00145d14ae796d209ca563ca7303ae165429e4a97806a0d02545cbbf14d929964288808946f0c2c7394281850209f2454cdb5115236da0d9c8a5070a0b340d98a338d061ed232cc4510cb11a866da8db717821a824fbcae907d9200e1358803169527d66d4875e93e7140429249bd8216041a4d7c50118452676534803d08262674496499f9a220b7a4cec8bb159d082e092820a925b00f41d94837994e02fa404c9b5166226c23ddc15502291ec61b78b448f5b06bc554477d86420eca3afcdbf04d51d1e5398a2d0f3a1af2392c21717450e061c08ba88e1316e4208431186de0c42112cac70449133e2678a6a8dc7104466746b58fee094a341c4110d1d19862d482958e120a52326cd971b5117de61f82268b7f36fc1358de48b4b28a458741b3993a327c0d9820f0ef9168e6fd8b3685a33434168458b83e60d2c188455f8822333c671452d8ab229f211ac1bf0aa608d43d8450b862a2e4226bc345152e0d0a249c493059913563b786f90e850aee52a89770575133e5c781ef0973181413344958e4202ca016c0330059124649c88471261123651b8a3314fd12260f783d18c960f42219ca6b101218244b28bac885f105c3c443ed8f7216921dac90d15f10ece209833c84ff294c1f6406394e628b40314157908e26f2020c3fb0b621052003c0070082199c535404189ae055c53981cb09aa01041d0854b0a7101060ab80410ac22fbc536404189ae13540ab8a730396001c53588ed161629c426d857b0552010425c84cf13d614342878bdf080202f457f85a30c1226bc1da83b282af055c003866714d5055e0ab81bf14d9055e00384db09ae09cc13f829f0af60aa4020850f0e2e27ac4d18a6b0ee61dbc3318b0b02ad10065358609161625941da866308a50ed632486b482af143c38b850d14d61824217813b14da142c28184cf09b227ac53888b512ca073c35a87ef054a192447b822708a6113c11a89a10c2224b40ab418394aa2eca003ca6b000e06fc5364007800e0a7c1da84db09ae09ca003c4d9099e001c4a88b9909b60ed426b8a950cc2143c2868609129a0d144f58a7112ca060c30b88a51046222a1dac52d14aa143c28687db14e229ac57d879f15dd0ece1548a4503ea18043b3435d823a1d7a1adcdb5123a36da183c4cd15f509e62f786c30cc1045e01481ee816720fc5a9402983ee1932003c007037e29b2003c4db09ae001c14f87db04e5001e0598717000e14b453884d5099e27ac281850b0306045c6118495005229c445a8a6b12ca073c13c8a6c805329c400385030a161434020852d0166060c08b84cf09aa308c25984951cd6147426c84d713d631e414d82930e4a03cc38e8c8b1926329c05f8cd3101629c4580880f14da16f466d8a3d147e396c45a8c131c36368438b86ef1be229ac41b860912ca16e42088bfb1a260b7c184827900521c5c57383b317321224093811d08661d1c23d839716ba1dd44e683068053376c0148a2d13ee27d42df89f3198a3ad457d81270d1e341421986e30f6a363416882cd15d228c4200882b108616345b843078d8a198213cca6b0c121dcc5c686c3134618c435b41178a5a010438b88b5099e136426d84d713922bb44bb8a290f060e4c57383b3076a2e645a0873f0e82049c37987710eea08141038aa5022e28a44e487ad08f229b410c82350451045e533873514aa26b454a8873022d060e38b84db09ae27ac535876f1786268c2bd40bd8e2e272459940b389aa133c26c84db09ae2992003c00709b6135c14f87db04e5001e0208c290e2e14b453888b509aa133c26c84d713d6140c2858c13185a001c32d8b830ee62e343008127139e1d9c09d8489091a02f41548559092a0b5c05940078f7630a42968a71116a304c26b84d9008230b4003818314d6073e53889651779060e535852d116a1434609850b0a061c5c26a84cf09b2136c26b89eb0c1225940c180290ac227d44f98491095e0fe42fb827f1539060e26b835c8053190441181cf1115001e28e8e5b1c3614346d0850b0a06010463c829b05261c940798c8b19261c7465380bf19a6202c38b8eb514e21bbc29688b51be2135426784d909b6135c10b876f000e1fbc6268a6a800f09e42b08a2d143e28942df8491198a049c0c18e6b095e12c46668433056a1d1c1a0892d00521b846c6833d133a267c003880f0816104c409861f1bb62fc418387170f8a310a183cc09060e0d6c67d8d130abe0b7c1688a311b2a36b43418da91042029c2c68de9105e37fc30a8e1310860ee43408e731d062a2c3528e811cde397c2c58e0f1bf637941358dbf1b6e24743e283da84f3142c281850d099e136426d84d714ce1dbc38b89eb14d604643048bc3189a29b4154876904f2159c0bc827f051210cc0594c4d94da1dbc38b89eb0c122f0c4d1876904f204ec0bc827f051208ac2198235016530b653888b518261c5c4e48b3315da28a43c1840b07f130a626a84cf09b2136c26b8a648f771eec26b84db09711eee020852d09aa133c26b87bb14e21c5c45a89c916662bb4514878316c215b453647bb8a961eec4f44c1394a621445534aa581b62a925efca730a961eec3c9452d94da) (q (ReplayFast.packedGroup 6 0x272a3b0c76114e50f4645b83d09907102c45046518e2e19425a4c6770571274e01f875886571b543994325864a0cac4e8832513a62da408a409f939e1c5c2924069813e009c034462d8c5a320a19acb490669326e37c82b498d731ac5394c9994d228642c14c97853e1f6c13b4c9593ce02ca4ebca5513ad044653584c90c92044255dc4ab1576129a4bcc59912f115de4e785f30aed2ac614f8ab083030acc4e78180913b227430e4405881a10144b84c75846206843aa414b8462052a5a0c5910ada2d82227c823089e222c45283448d6f29ac30b81f50c921ada4c2c599130926f62fa833e820f183c6114105820e26f4082860e955b1f9c5a041818de22ab20bfc18102fe1d62276c4430b320ca42764c5393ce314a619c8b118652b8e57181ea989325dc6244bfd97fa29b2608c4eb1821076e17c84ca837b06f40ed888a93b31c844ec4b05938e186a384cc8b18f21c743844919850e153c0e58b0480db072c2a7806c9227244c48c8a7e8cff15b433f486d98ea07ca16ec2dd172510c60f982eb08611a2e436868a99230ae44e78910991f256c2354381846208cc1c08383071607ca1bcc379175110de21b8a7280a72c5402945ed83de1b1c2f64c8d85b6257c1fe4c8985de0f2a4c6c60f07ef07cc2ef898c809f013c1fb405b984a016c59447b5967a1a4464988370f69321e4e489b28a7329cc2a584450a713216152874e88b3336c22c490592ca19244824c838c8e18aa546c37f0ea5106620c8a8c9903102c5a345c99286231c2e442af89fa0aba63fc5870b1e29f246cc39311b1122636a848898fb22d45384a8789e62a1a276c4ed150d31ee41384a098ef173435244378ada10da63ac60f05ee12aa34fca69129a17cc34f4c71824612cc2454aa794e628a46384903907a2a9a2c1c1ab00a10c163fb8902853b13a42c1829d060931ce2f9874098e321fc35e49ef916227ba637c3d3079531b609c8a6c8e6b1af439a81cd11310f1e30b83c698d7133435e4be994d20a646124b578ace08aa5a8c2f90add28d62c6882e93ab275451a47dd86e61b72122c36f06ea09123a8c2f709450df62ef837d1751091e3ee8750848b091c1224203853e080a3a1c7730e8505e60bc8742949728b42da443d921610f251dce0f17d21732028c5df00a207ca512c7db16ad02ae0b2859909c5028605580a08ea3252c3a8443d920e0ec42f8843c81430284251406594e61e64032420384062d423a8ca4b144a1d420d8c1b114e5083603c820c8b9b39ac28e8a3a89131e3453f43a988ee12aa125c3a90911091e125824703e510f62e6874083a3074421e405180fe0142634c5f903dd319e536856d0272088a5b2cccd16ca0b42632c3bb0e3a20da2ebc8270e9906ae11881230bad069e0d381ab03e5318e45a8a7098c333e416f4c5f88be26c2121c2430ea92ca601e84130ead282e5058a051361212e594884a98bb370c0534c5b851e1e2262cc6df1b19315e204897091db23b47094a9786322a5a62ac8251659313e1d887810d5d26ee4dd85250e5a0ae2349c8110d2510be4a68be2860b156421742ab860a0aaa58fc84714b226d22e0c74f163e1702626c7d7126d30ce52c867d0d752d860e28b60983b18240994b45807a2d12480c60712010ed631e83b4955703a45554c1b9c1e0cd2579c2ad1721261e53587f712c230ca4bcc15b170918065218dac861b0f244c38601111d0bf617e830c836736343af826b1b6a36dc0d987b891db30b46ff477b983a2e8c60d47798ef21dec53f454191da2bcc2a0487392f221ca61fc2410b7130b66e182ca98530e741cf8ae6878b0efc1e2454187261502612c03d08261d62104c54f010a0822609cc150d2d30261df84028daf195436b4bf7904a1a8a464ce011c251d86222854b11911b5e36b876097a724343c2438197520e1c1c04245848a090c5544bbf81da039c3204b1787320db40f54aa58bfa1d9a409c1f507621e1a407c1cb17ed04d622481c702690c8e008800f06450c264078308857f0afc18445a1901e204a187c2bf10250c16187830485fb0c3c17e40a7814e168253dc0a71bd50b2e0538de881e70b2c0794293852603ca16fcd1305bd02fe65480be860f2954183473d8e7a29ca403cb17100d22ce0898a7a8ddb2bf4376477d907e1df213cc27914d120b645e882c90e722cc4394a8f81ba2a9206dc0db1849295e2ce8bd293c319f452b47a981b61ea24d2c2ad13451c4607189e08aff06fc4d242a18afe0a82374c7110dd10b9e22382e69083210454746a391821a8a3dacbbf14d90b363da82cc908b37fc4224aa792722a9a002cc1d183600144cb4bfb8726103c4b64bef8a9614e25e5ce131be237fa179c2f30ec928d64a78a3482a3053c5e5414d82a205340f5445988b20b325f2c37709ad2f7e1808de680af088c02b822a978333e46204bbf99b62fea1c0c3810bbd2ef66f88dfa955729ac0758aaa97670e4c1634bad928e29fa5c8c28517c92e366f38df11bf52dc6336867103dd2d4e207839712d91aee4af84908cbb19243c3461994d6185c35d86188823104432e47b5898e16f43da473d95fa1cf22e4ca53108e257c2e446939d0216a63e585a90d2529e649e866914f1097612e833484d737041354b4b88be11145774b4588260d1a598c40b07fd2cae0f589d11645272e52389cb0fd6) (ReplayFast.packedGroup 6 0x261c5354ab192be23144984709875616d2059c0b314d919d64f38b76857f190c5f0427f901609fa059cc07048205446c685ab057e05446c686750e26279c05942bf92f20afa370c28d19810afe6828691052631e46328cf5057e267c3708709055a05941ee467594d6060c6828d03180e0904348829315620afc4cf8675197a053c5794d03980e0904348829314d631e46328cf50306341415f8675133d060e41c81829a03267c15f427f84fe0afa67fc7171367273c44840b394aa02ca448ca53108e26ca312c9e70c4919d66698b0082a3054414986910482301a0a8c00b112233145368ab1061e16846828cab19a619d452a815116792246668880b160216823d4c8550f5119e612086908ceb29cc0df85951122090460341518d220a1c65e8c6518f229ac0a7803d0e261e64182891502a219e433a84410572104c319865f03421c32370ccd3199e1b8267ecb1511f91b6652a89770db11ea630287a891231a446328cbd112231e2655ca6d19b616f46554cf98102032a67bc2eb0db92ac666d8a6d001616f440646c9854a1b245584cf58016334c4054cf3888632ea189c5610a960c4a058c8b514e1028605880a106750dae18f836a99db0a3435e436b881e0c6c01e836a89b327ac26c85248ab7156c5384ceb838a06aa674c413063a0fea298c3ff0a620fea061c2e501851a2e18e83c0852b1a2c14a47918fc21e42046ccb304f901de03b808d072a07543ae42e18ae20b82673c02100320a1c2ef807f037e1c1a672cafd12c520f601f803d0e7d0dee1bd8a728ecb20f418643a987521d920ccca7305720662401c8030ebd33860df8a6c898b021426247b99302195a163c013001a0e5c163426b8ebe09ac61787b899bf0be42134be994d201e45f44adf863a164427145fb94d2021420e828715bd17962f285fa99bb04c425984a4822b274408a81ea99af1e7c3fb8a2499ab166454a4ccb853e1f5413b4cc985fa166c1554cc7846e29b2661c9c905690dee22a8536848b0dec1bc420d848a0832014c981005131563088c5480530ae44c180288d7f182435f497b92ee195a441c7a111051cb6396885b12f533060ad85b6961f21445874cb790a232da65fc56111c932f6645871d192509fe580899e833309fc53941938332064c3b44ae7850a2b9a482cb15179d23564868904883310644b6462b91aa18aa59ccb390d1d055e3938a5302ad244e4898e0699770bdc2588aba9053103c1fc4821904220a46178dac96872d0c53545b9967a16e235fc9650d7d092e1e88611049532e641f830c95172a2c1684cb7961e279c0dd8b7696df22c45b74c93992620da606cc0d0ae5254e01c8952944715740d548af83ea0f244578c10922f1c8444d86570a02288a386c7570dce1c322fbc9170bed32d62228b8899670a8c1588a7c98af105c62b449b837e0a1c13b446b847a126a125c96508d6092a658c6ab0bbd23a645888e8995f279c42889b4950b0c5c54247498bde1d22532c9e714c932b63b9861c9957339c67e4c73939e31ca654c76f0569329e3fa87fd14fd2c164238b04994b368436f89f49893279c1294b4f94aa31223e8c0e70fa129be5a785de8fa303a45374575939215d236dc7d10db530f652a8a728a6f29cc2b68536878b0f14539465d88be134461e463b8c76197247ac85111e9310637e8748898f131c2de8c40984b30945394913922638225d7c123175d2c8e3908a249443288451e8a66930f18244c34aeb857226c2542c4eb15092a6628084eb1371248e46789228977260c15c84bb1245227e20e803d113d001e275800709c51976360890d0cb91ca645a88b915d5068e01d81a28db71fcc16245af94da04e436d426790b6099a0cbc11d164506560ca81970f5504ce0f78a990e51040e09985af020607d2651c1310951140e28184ad157532864268c8e993f29ac304813e9617049c092847a9243110c26d8aba8d3f29a449087e70c7e2c2c34f4c35986a27c2029c03300a52a260e58a888e1b141438688dc993b0a443c44c0583de20946024c9182b22e12612c977184917062e08a709903279c5db49f18e2e29144f84c2992c220f45ed406d810a01b2612ca2b0b6505460a88a6c982f0ae453940ab863a02aa5f7c31d184d05462cc815083430684090818691eb296447a443794e615242228436977f0aa41154b41854a089a597c56d088a2db2137cb6904dd130658a84c08e9b179c2fdc5fb04cd089644c874c8447089411149bd911222541338377137921d601f88dc90e7213c439481b903621d2322ca5505722762317c31d1901011602281ea878f29a449e8635078d18ae31786450c552a860df828715412ca65e38ad718e12bae5f78a72867b1054178833c95c3039c07683b1116a238a561c0ef01da1dec5354ab194d619a44af85788d4f152c3538a728bdb0c5c60b40f381e63274149829b18f22b0c64f416d8e3205b22e5c5cb0bd929e641f8c90944f22c453c49db838a2b823dac45516810bfe17f87b480a7004402949d795d630a235dc8b10d7527563cc89d692071f6c558418181ca0602182c6670609240645889028e772ca453447298e52240235ecc2514d115062a08a728b3f03bc5df451f93d6147a29bca730b3e14da2d9ca730e762cbc35e43138b6629ca0edc31303b5091e4ed824693971fb44ea48b7944e))) (q (q (ReplayFast.packedGroup 6 0x215a6acc0b905552d4653981cd13a22d44533476b8fde1daa6abc1651a9a16ac5394a418fde29026aac339005129362a38c9c9477121451d47e9949a1fa26a8c6c71aa1354e54f8b7b16993546302826697033a2c3e5411382262e026a7c11305662e02634ce830d490ea617c83a897171c743414b818d8e31a251dc4810db91fa649d87e917151f8635787e107ce1d122adca711212156a2d4ca3b0b510f3652183cd1a111b7e62e8d11079b1b7c5c04311879a0c421e9c71714c90f361e683d314f9353654482489a87279c65c432b88f20caa68cc8651a85097e6fd80e90b7d069612081a504bd32564318d1894bb397c1858a5d1022219464a48579832215a422c8450171352e05c82fc9a93397c52e4d47894215c44b84d459b4220ac62c8a309a870aac42bce8310ad350641789911a3718541dc8843183234664328e83192b0bf442bc7cb01710c2e1858856950b0c2c73a46818d02215a52ec6811ce920ce7008e14901b37fc419480b9bfe38521d7c3af10191a3e347880a8017002c4054a2f875e202a432ceb510c91ffe75a87fe81733ad405c4597888216ac2cb40d181a228ba261c7ef098522fe0068a5c86fb241c1be489580262a4a1b5c36b14d1213642688948e3f346c53543798e2e3252122c24506f116162218a8488431614210466f8cde1c7a296c391117d0cb62968a6a805f0cb40174223844629b20e0c79d0381065e224819680a70034029492b8b3a24aa47ecd191a711a4605f8690849329ac47e8a7314aa1e6453887d5116a018c1e88839130209222ebc5d7095134fe5678b928a1f110c055c50f015523f62ca8d3f073a0e7c47e8a6c9a7f276c5364cf393ce2bc229cc1cb0a7120de41384a484bf097c41b4cdf8b1a20c222dc45b19bd2d5627f8cf28baf1fbc2eb8aba912b256c412889496630c54598455789ee2a32210c4e90aae108464e471f8e3e2d52055c4eb01551f663ec8a7e9a17342c60a447f88fe119c29d4d3d980e124a684ca431a1229ea677ccef059914ae395852a9a6f0c6c69b4d3b8a9634bc2184d399b4218041614d37807a13fc17283b28a9316542a44d35864220fc44f4d3393060ae43088b549a63365c6d488029a5f152c5e344df98b2137a678cd8d07d933be0788d2d0e491b6e3cc86da998f33c46638cee9a5b008c010862081d3039c07486a081e303bc07886a08aa3006400d8620858730b462c8d2483cb29cc3cc855083c307940f082c292f729544bd4c318a0a0d2a56fcc0705992b7601e841d05de227c56e8c3082a7143c22a815315bd34ae1df89da8a9311142a448eb945a22d4475423984720b3a694c26b1bc9154652a8c24890f154424348b199b622c45364b89862a0dd468046e38dc6333a2a4c3930a922e22693c75f14f5292e45a8a4a9563211c55848bf863622fa68cc6011a3134966ca82ca947737ec51d48b18dc622c2691c6e30821348634b826a9a3f17d41a14cc1999a33024facda113e90b2e5f082ca9a3b27744e189b4991312cc22281310ada129241dca6d0bbe226240bc83b102d134622f84d10a02195a460c55d19110ede4608a29076d346e3fb8b428403183c100452d98ca322c6038a6917e22adc24b852c8dcb1dcc3724a3394da336c2de8a329a331bfc6164b658b7a2d92458cce30b6b16f45f641018be204022b4c8b10b69158e2b4856314f933ce1778346980314346794bdd9b2a2f72020cc010081345e4278a71104a2cb45354d158e3a0b32689cd970d2d33b66768a68958309ec5608276972707ac1cb8b92902f205c27c4adf89e62b7a688cc5d1a12029a687c1f306963402251c4b3094534062098d00894704c42514b5d85de0c7c5ae4d0d83d623e408e86b097f308c45fc4d0b8e3a1a0a165cc2d059634266178da88c8b1e5c3224d078bbe2ff415282249a07014c0f54cf786de33da658c29f0faa09ca562c2a90fee09c2017c16b005d14b638e86e283230e040c842338466183c65843bb8aa614b2100c443184502fe1dd8837017e2b142dc41fd83fa08043ac48fd962a0a1c47e456b8b2a0c7c1df89da8acb15942b58aa89a0300e446e4cfb8072160a67ac41117da0b4466cc5bd0979335e33c8c0692af29ac6038ab7092d24d64ab89351261313e34181a50b592f4e0a78af2973f15745cf47798a1a2aea1bfca710c922f4a1bec90b0ef2313a1bcc37906fe177a1bcc37906f91c3e3878a4499a71f4c5804cd18b721a0a3b2c95b0ec912f666c8682891f192c535443b94fa2ea425e423b847610ea245c48f15ae122a667ca6d19b616f4660cce318c1261e535867d130d09061208837017e2b1461f4c658cf232f2425c71d0dc5207e40f8a391096249213fc3af04fd301634787d310162c04680425f8cf2097a165cdc5059529ee6e28a7a814f37140534a439b8629ea410ca4310412f865218dae946328c44104bdd946236ba16fccfb05bd0b4667d82d081e703cc6684b3d81e6334a005c0f300150a4e1498cd08fa70a4c669468f8526002a2d6c5ad0d1d1a462d68cce87772cf41dd44c7967a1a42120c24107750bfe17f84c68e371c6c66b411596d204520abc98302ad18ae4298c04878f19dc1e345758e261fc43e987ce838319dc31541978382065a18cc9770ae9014e18c805293b711144ed44d9864213620c0cbdd14e503860708180930f) (ReplayFast.packedGroup 6 0x25dc26f45af99162fc46038a6914d62adc24b8e1b02ce096c4bb89e71d16131c66282930492341413f8b01133e35146d08ccd0e3a194426f8cf506422f44205892b0c021b7c1d28df11c0e29b44178cdb0ed233842de83cd0b5e264463c83b907ce0cdc6f384599bf639ac337425b94d2059c12d859d08b222f449e885113ce303c58982b90cda24c44ad8a7088b339ac12d85951c3614740b3859d0aba396c74584c7198a0a4c1248d0504fe2c044cf8d451b423334645871d0b563634465897318f229c46f885b90dde33d436f882f0c2a210c43282ab01721f2c7418c19077226443b483cc84b7059c534825b127a22f44288a5313ce303c58982b90cda24c44ad8a7084b739ac12d438f9cb629c46f886ef105e26446fd861507722cdc52e425b82ce3a2c38e85ab1b1a29b42de82e117e2131c662829304922c04682899f1b4225cc13f8d45199a322c2ae88cb18f216e467a86df1c36147472d8a6914d6301c55b84591a620f3412d8de719b60f9a0b3ca6d0f6a29a4535882d14e229a40b38a29116a21cc38b89e7063a16645368a6b15660b1c1c7839112362c0c3e28c490232057431346b19cc21daa0b3c31d0b3213ac22182ef0d62001c08e816b0735020e72d851d02cd01be1c083a680b3102c18e85990aba13ac22182ef000e01bc0b5816900b2020c1cb83ca8d7f199c3fb86490d821afa3c4cab706011dae73588631cde3a143ff82ab18ee02e23b4cda1198a34c438e8a328d271c74341466f966e28dc28e8c94836736846d48ca50365181e4f3897710a2294c302c9c9097d174620084328b9b0c2c68c45af88160b1c1fc839115cd137e4e48717137110b61998b7c87cf368426f830087473114535438f88160c7453581bf0b322acc1fd82c7072229c416d8b03158a14a4324864b08a505963ff8e8102c90e1e303866e86771c4c3cf87a116321f243688a8f057109b6142826c85eb0c2c4378a850d2505e63b781790ed102be0df83890aa208a405742e18726276a16bce1b1a3509a62ca853884b737c44068dfb1066346a124c4c7197907fe59e8b00803309245368019029e2bca0cec42b0b1e0b8200ccd4d14e60064221845f033a29c445a82570e8e18444f38b1283fb180436f419d849229b4156859d0935066e4bb8c8682cf397c74185cd0ffe059635280b91991044e7458c94821720c43af8615021504362cc859d1625042e4218de510ca232442b405d80ba29ca06dc07703e50066124801914da0ab41ee40c58cda2dba061c67116dd002651f800880d710b461a405d94a6231c0c0401980d600646ab8d4d14e628b45388a6d14a62afc0b18519116a2d445c485af12921e7460689810ae21fbc18a8cbb0272095c0b3805d04b60fcc06d8b1514d6262c08981cf042e343a02ecd4d14e229cc45a8a5304ae28b45368249157e058c28c8b51171216bc4a48c0d13022bf42b38571062a104c0b3891f0b4e0a4455488dd007e354453540199a9a29cc6ab8a71116a01ac061885114da28b400c8d4d14e6355c53888b500d6030c4bb816710a229b409c8abf021601744f58b21018a096c1fa810d10a23534539816713d62c8453888b50826030c4c08a5304ae29b451687ef12921e7457e8a6b105a044c36381cf0c0a085c133803f0e190436119822a818b092424d8a6c80bb29c4035810b1a9a29cc45a8413018626040b28a5302ce214468e895b14da04e45168abf0b5e1fbc2b8894915fa043412d858700ba129c3b58827121a241c48580c51332278c3f487e114fe0f5437b83e7128904365368249157e126a085c1bf14d9030e6a68a7314a6095c0b381650e8e1b42035cd5700d62e2418a8413049235345388a6d14e622d45168163157e042c09c851916a216bc65d85710186096c2c380db162a29ac6aa8bfd07d60a9408289650bad030e28c8139123e030c2d3410b9aae01ac5c48315082629c41248d4d14da29cc45a8a2d02c62afc09c851916a216bc3f78c0d183e2b4448f80c281b7161c2098a6d05f22aec02e40c387f62fd414883631a8d01ae6ab84131a9a29c45368a73116a28b455f8c25166a26044c1813900d6067400c832110aa18446808afd03f20e2c1c38733142a2c542b784a9013a12bc0a2826905ae31fa035cd4d14e229b45398c250272260c4c08b35116a28b455f8d5f04d201ac42a861115fa07e43998a15162a015c30785d105ea20ea035cd4d14e630940b38d5f04d229b44bb8abf00d61fbc44c85af13d62c84119406b833a35345398a2d14e222d453381fd184a260457e8d5f0b0e163c12d826914da04e42098abf00ba129c41380c48033279c0cd818f033a006c00c8d4d14e604e420981671642030c035896514d501ae4f380390826181c06d8889071e209c19d806b15761284086810b095a12bc23b857112e21bac63f8788818729cc4c08b3502be2bf415c873303f215bc58a8acf013a030a062cc5114d50176307810514d63554062805500ba08b20fecd4d14e630944c08afd1abe096c4bb841302ce26643d187a5155e1cfc41e8b97074607f430781ff091525163a085e71289357e5368249157e126a612cd4d14e229cc45a816702ca30941248a6d157e167424d4c2584ae1d1c368476b894e12a4413876a851725dc612828b190d351e6a38aba9abb1b1c35d4d5b90ca264442bc2ab0772)) (q (ReplayFast.packedGroup 6 0x59c0628df114e21bbc6ed8cc50492333426382931602333c34783090b7a336c6718a6914d613b41708bc11042163441786151086322c63c85b9116a1c746c686ff1a4a365438b8991077230640418b371bf637943af89e70f521a5c5198d050fb6199c35f8bc3060e09e40fa884f028105e60b380c51cd6147472d8a6d1be229c43778ddb198a2fc41248ccd098e0a4c5808ccf0d1e0c242de8cdb19c629a427682e1178220842c6882f1c3618544218c79156e1c7464586ff180e124c6cb82cb13220ee460c8083166e37ec6f2875f02f209843338d04828320940a04207840e1c1c14f8b0a818b29b4062838f8b1229ca17ac7170fca1dc463940c5998a336c53685bd0492333467180c51782096a170cc8b05e9096e5f883e714d103165348a71018a16ac0b38cc50492333426382931602333c3478309104236346ca8be10b521bfc70d8a6d071e1c745388e8b1cb6322c37782e11be2376c4178d250c2a26441dc825b14d20cec535425b9a0a191451986970ebe379412d438f8b560e3a380cbf10e0229a201dc03b16a91c065358c070f110e3e1c78a69018a29c21c7c167198a092466684c705262c046678d8d1b2a2f8437f87011a0a1c74645864514661a5c3af8d0902ce1bfc6c68d950e02341438e8cc5191629b43228a330d2e1d7c70d851d17e2092466684c705262c04667868f061220845f085a90b7a336c7458a6914d62adc3a58ddb0ba231e41c78c0717bd1d2e0b386ff1b1a36543808d050e3a3314645864514661a5c3af8de5198a059c7458249199a131c1498b01199e36343478309104236545f085a91c3614741c740c594a61c5c4f3885112b6303c0628aea8e0329a419d8a6a8dd3379c1c74693850a06fc4eb89da8c8b2fc44ab8a688ba3157446545cf8e5627044ef8b1e8b531bfc62e459b8fee295459187a10e36115c322449788ae1a8c0f7433b94aa0cec18244598462173a0b3ca6d02ce1d821f3ca6b180e2adc59c42c39b42267c4b982c3198e2fb216fcc6119b20b7a17acc790e3a3342105c3370f8219ba0d9cd311bc9059e5348a6b02ce279c3fb86670366046453841b394d629541824167836629a453682f502ce1cbc4d5872717220aa42e88a7082cf06cc0b382f50b3a29b40df89e70ee626944a041b382ce29a453681bf05ea167410589e70ee617bc38b89a5192e2bd20b3c1671bb633141f38c8b17e229a453682f50b3629ac55b8c07092e34142de8cdb049233346718bed0d2630546cb81b3098e0a4c580899f041609fc6a2858d12ee376c6f2859d14d634e45298e1b13ce3a2c32887a9109e29c4377883111920ee419b8459116a29ac50389fd0e021ba40f786270b511c060e78a6a8b7729ac0fa86490e0213222d4c63512450f9e0b382f5041629a44e4871714e20f9c2d4459b85ea166c2dd815b14da0a142db45bb94d2082c17a85bb0e2e17bc53586090ee61b0c30e88a711562bb43f287ed14e211e445a8a510f5221cc66186af0de6285c2e045bb8e2e29a40b3820b05ea29c42d486f90ede330a2d4ca6b12ca28a445a8aff0c120ec43c186b703ea1f7c33186650d0a1a24324881910fe2bd42648627039e1d2c4fd85ba87cf1be465442f584160bd44f3897709bd0bd617a8a6d037e166413642f584161dac0b38a69041628a4535860914e222d457f896505ea0aa42648649148a1c5c62142f582ce376c6d08a6914da16f46828cc517e209246668cdb19c62fb46458c790b721c745198d311bca131c149827f1602267c6a2858d1a720bd45358ab7180e0f9c3e38e1b14e21bbc59b8833077239ac51b8831066e16a23b5c9e70ed325dc26f45a98b521664536842d1a5637c43e183330d6116a62cc816b0af510b60b4819685eb181c105c42d0416167428e81671bb6131c662829304922c04682899f199a336c6718a6d0b7a2fb469c8a6914d620b42ca8e1b1d16396c13f8d450b1a29c437788310c2a39ac4218865055602e43e58e8318320ee46f88990841729ac1058a69156e34146628bf104923334645871d19ea125c603420b82ce376c5f884c7198a0a4c5808d05133e09fc6a2858d14d210b42d4876b14d6301c70d8c8b156e125c69c8e8b1cb6368438e85ab1b1a1da46f282f50a3a0a146628a6d146606fc1f68d2d0aa2177c105838e8ed716a470d842d1d16131c66282930492341413f8b01133e35140b38ddb0b1a33346458c790e3a16e467a8d391cb629c46f886ef101a264430a83b904b61da46f24613824612cc1fb42f58a3a1f1c41983b914e237c4377880d0f862cdc1998e5f0c2a0bd22d4c42d117a29a44288a53127a279c6078b13057219b4498895b14e110b6534842d105a29aa12dce5b0a3a1a047358c191d0637c42d441798e2e18244f38a69129a17cc4e7883f0c2605e41e4825b0d8632b2216c59917e234140b38ddb14d229ac6038ab714da336c2de81bf04da31e45388e1b0dde37c46628c8b092e1a4c60a8249199a338c5f68d971b4236a4401871d07ce379c3e38b37098e0a4c580899f1a7220cc1dc8e5b1cbe2a14408851d04fe35142c688310c2a1a043e1842d10de3a04352854d199239ac14a46df9bca30642d7cdfb166e020a12dc3c9103607d20b3ca6902ce096c2d78a7114a621444ad887314ca031412c44598dde37c422c45af82ce096c4f385af0b3a) (ReplayFast.packedGroup 6 0x2b145a1457b96122d9a06dc3390af500ee27f840b062a0b9c3d8803b01b6228408a42e382d2174202fc2e300bd1e8e46888c715651e264f389bb16ce2094466878f165a33cc435831517c913e617884f88e1f1dc43ba870e8e8f230c3a341a5834a092218bc317150d17be2f7861c8e471c7445846e9837e09b22f4c7730bde31020fecda103f9179639185e88b9b17940f7430b8a3a17320b2c30b02c919ce4bb86e88b5b2fc45348a6b180e2adc2d645898b7a0c02195c8470ce6250c53988b70f321f5c52a88c7126225744aa85cf0e5624dc3f8832a89d31dcc274412d901a346c3778990823f04b408f44939be229c4521849285130a242c4405f8722017a381ca290e0517361dc8337146e32542ce85cc84db166413644978d22338a20fc45714e60ce431f894d145a22d42d98181083e2bf424b881511de23aa3b5cbf114d22ffc45840839cd6147442180828e971f9c37e83ac8e130b9c08a46e994a62c12206c977102e1032085cc2d02151b7e6928d40891b1abc246440d84b21892157c4450ada1ab4384428f881a0a3c15740ef81ce03bc2dd457b836e07ba070c0e1022d123624688e4850332cc1408a7c8823199c0a14405977a20ca08fc11f18e908a65348a6b156e301c5f88ccd034a0cb2057c389071a02bc1148bae815f0e3469680ae879b01f43b08a6c85af1c844e68a4f0cad024622e8a41029101f60488a6914d601f4287833a81571654695409194e21bbc5358df114d201f4048844517e2131c66283bd01563634682830f0a1e20b470d8e8b0a3a2adc72d82930dbe29c43778a6b1be229a403e8135012211145f884c7198a0ef40558d8d1a0a0c3c287882d1d16147455b8e5b052616745368cdb195616f41568bd3133e15ec63c84111462058c6668ce317da36545f08d11105e39ac16b89911a4a0f346ed84c117fe36846d484048dbf29b466d8cab082216f45e9899f199a31e45188ce31cd62fb46ca8be11a2220bc30a884310ca0aac05c87cb1d0630641dc8991079a14e653685bd19b633145f88a69180e2ffc2d68c1308d110460d28c0681232fc42638cc5077a02ac6c68d05061e29a4535807d0a1e20b470d8e8b0a3a2adc72d8293012229c46f886ef14da336c65585bd17a6267c63c8a31017e33346718bed1b2a2f84688882f0c2a1044735884310ca0aac05c87cb1d0630641dc8991079a301c5ff85ad18261012208c54b0b2a104465a452d89fe1aaa048c4c7198a0ef40558d8d1a0a0c3c5348a6b00fa143c4168e8b026a147472d82930b3a29c46f886ef14da336c65585bd17a6267c63c8a31017e33346718bed1b2a2f84688882f0122004469586df14d201f4535813514da004469582e5063600545f884c7198a0ef40558d8d1a0a0c3c1498cab133e28c42de8cdb17a631e405f8ccd19c62fb46ca8be11a2206fc156813914e222d44b2850f105a386c745851d0a5a0b9c5c9882717fe368427185390aa234c41f683cd0dd11b7e6ed8d25132239ac16b40919b2a2f8453681bf14e21bbc6f8859d0a1e3a2c09a851d1cb624140068d2b1cd60b5c4c88d25079a376c0488077098218844fa4045826a2c54567804488d3331423488028ba30e5c20584028b2f1fbc11140ab8b5601f422180aa8a7333145368cdb0b7a14e22c4cba916ae08a229ccb8b182913a636185ff1139130618a84c089c7341c53644c185ce0b1c0f541ad895a13d40d6426984d229ca16bc59d14a60b5a25bc0230eee0fda100c4eb040111a638e8a3288232e9c1cf84c0880b3314401871d1465050613c81f4818b0e5c460407d80fa03142ca8a72818b29c4534807d018a29ac2ce8599067634146628249199a05042e88cdb19c629b42de8bed098e0a4c580899f1b1a376c69283bd0b4228c42c685951cd620b470d8e8b0a3a396c37788310c2a210c43282ab01721f2c7418c19077237c44c8414180fa29a40b380c514d616742cc85950a3a36342638cc5077a0a4c1248b010b4233346458e5b18f21c7419d85b90822341416f8cf5146236545f08d1114e220b419d8d050e3a3a2c37f8cc514661a5c3af86ef1cd6386c37f8a4310621854421814085c329b466d85bd05c22f0212ecdf104b90ef6149868e80770dd401d4207896e26320a0c865055637c442240c580fa165c2cc807c8123157463883bd17f101f653480c5028201640a084e3018a059c2868141088614e419489cf09da0b9c53485f314d6157438b82f514da06fc21685b108fa0b6c212842b14e231cc58580090eea081c0b584d316060e5c234807d12da024420244e394e6072c2a04207961606fc2ae8a690372138c2748ba9040e2a0c0438589045114e60a08a6914d614e42e48a708a7329cc1c9853888fb06fc2ae847c8c8b19242bc447d88fa325c581807d0392084c1034589843a20d424c4493901a346c3778990828305041c78a6c82f310941fd414182ce03140a0858502d205ac6958a6c8283376c6628249199a131c1498b01199e1a3c1848a6d0b7a336c6718167018a050427682e1178220842c68a690dfe29c459a89811306269c37788b51be220bc5358627036e0ae432586351106341460a8493129a2ac40bc44939cd6147472d86ef1bb6365c16589910606210c6c6882d0d2e386c3af83e787721b7a0a0ca6914d620b45358e1b02f239ac28e8e5b14da))))) (q (q (q (ReplayFast.packedGroup 6 0x29cc5298e1b166a336c536859d1cd606dc6ed817d14e229cc53481b714d60384331866500760c545288a4714da16740bd417d998a06fc2de8bd3050a09b4114825b04e63a2c67182d1182a1cbc41083c71b2e16344188df113220ee419b866f1bf637940ca8d2082f30c54203817882f722d45148aff13921c5c3f381bf02f620645f187df0d0a1c3c620417b8fce1bf438b89c9103e18fc45a8a2915fe1bb4142827302fa05ec0f3870f0e920ec20dbc0e1007629cc529831514da167420582c714ae0e445b482850b6d06562068d8c8283272445a8a2915fe18fc3f386fd0e2e2ab43a280fd0d0a2f8c320881915fa0652070ca731a0a29c45f88a6914d6301c55b81a5116a28a41bb8c7917fe1c8c02f8ddb15fe050464580e114e234145f88c0714d229ac55b81a506ee31e45ff872300be376c0a08c8b14e622d45148aff0a3a37c45f88a6914d62adc6038c791a0a06945ff8723098e334c4cf8cdb14da1c741668d97059629c43778991180a20842c68831007629cc5298e1b07720cdc4d681b71cd621cc4b2860903d236346908de51bf62cdc51b8e8302ca39bc73083330f860c2c662858881c33a2c53886ef1a0a2fc42638c0714d229ac55b81a519a6267c6028bff0e4620842c68cdb14da1c741668d97059620c438b803b14e6294c70d8b351cd621cc3d489650c12189418585bd1b1a331429c83011bca1f1c46480e0861729ac53483390fce1bb41db41419a0a2fc42638c0714d229ac55b81a519a6267c602837718f22ffc391882100be376c2c68a7114e622d45148aff0e2e1bbc01d8a531c362cd4735850f1be23a2c41783c713220c2c59b8dfb1bca2fc45348a6b156e301c0d28bff0e461c5c45a887313ce1ea44b286250ca636344408d950a720dfc19c87e70dda05021e3c3ff1a49017e6828bf1098e29a455b81a519a6267c60288210e2e1c7463c8a710dde00ec5398a53062a2cd466d8a6d0b3a39ac20582c705ce37c41598c8b059a365c5f08d11105e0ef474583c705de1c5c38e8c7914d22adc5388a7317e221cc3d486250b7a36341808cc506722ab439e805f17321fbc1a6835508ea119c25543c7878e34841ffc6251b190f1e70d86ff14862e344c880e0877b2c0c2c243b784f21ada1bbca710dde34145f884c7180e29a45358ab7034a334c4cf8c05007629cc5298e1b19b629b42ce8e6b09da06c47458ddb076e29c453988b514d228a401d859d14da294c0d88aff14d61f9c0df827906ed0ede66285bd17a6333412d8ce305a230546f888211b2e1634165882f13220ee419b866f1bf6379469085ab1b190dde535833910e61ea44b286090dda16ea1a0c14f179d0cf639e8afd075a2262159c2e7037e24120f4ca6b0c12259438b89c90be613540f484e90d6d07a6411889719e506c618a82c708161c240078159006a22fc2d8835116a9050e439811681c32cdc185405f94d203844e487e70dfa0bbc1598d1f0e7d00ee01d805f02ce29cc1e68977139206c45368ce10b32050a0d8c7170cad017e01d83cd14e625dc4e4805f0e2e195a02fcd0500762fc42638cc505260f345388a73116a32ac4cf8a6d0b7a336c6038a6914d62adc0d28ccd19c62fb40d88c790b5a30546cb8be1077a0c244108d1117fe28a44bb8ce10dde39ac2cc871d03d200ec1e68a7114da16640d889c914d60c54534840b00be0bbc275842d0b0a2e6423e816b160611ec26081f90de6289a0f4cddb059620c40a18c8b04c211a46f288c903d2386c1dc83371be237ec59b8a370d620ccc3e1870106f236320f4ca6915fe1c5c49e859f148a330c37c86f3078e289a0d8c03b14e60f34670826d12ee272438b865682172cb441280da807729c401d8a73116a095c5348a6b06721ea430881ef104a2cb201dc6ff1a0a29c45f884c7007631e405f8cd3133e301466d8a6d14e622d412b81b10a3a396c3778e6b14d229ac6038bff156e0ce4513869f1096386c6c68ce3146216d46ca8be10b52042c5388a6b14d229cc19c81e9005229cc5168a710b6607345348339116a095c53682ad027225943d4861115fa20943c788db012107a673581b10a3a396c5348a7314e229ac19c88b504ae289c70d86ef1a0a2fc4263803b18f202fc6028cd3133e1a7c6c68a3114da2ffc66d8ab7180e212c67185b51b2a2f842d48df1105e18544218c8b0e3a0b346908d0913220ee460c8e830ffe0aac05c87cb00b23a2a085cddb1a4a20c430a884303d2322c38e82cd1a421a5c6f2810b11923a2c1dc8c191be216ba0f4c51d1cb639ac2878e8b1be2356a0f3c33d11c500ee01d8a7114e622d412b8a6914d60ce44b2861114c2209406d4181927a256c4288b711261030e4ad80c2807729c45348a6b14e600ec19c8028807729c45348a6b14e622d412b8339144e13b427f8a6d145a06042d98573083e28fc51e81cd0f7600ec5348339062a28b431f88b50da2184412c861b104a33cc388837703ce1e241a08951082a17d4483849903d21f8a0d8c3ff14d218fc5388a73116a1f9c37e89cb110e06c44e48a3f147a135c57e87170cb602f43a283b10a42251c1db44d78fce17921ffca7114e622d444381b1147a28fc3ce81cd04ae15ea01dc40b062a00ec1778c8309ae0e5c1ff834f0692128a2bdca6b12ee29a44b288730c2215ec5ea86270b32056c4df89c50d8a) (q (ReplayFast.packedGroup 6 0x29b21b9c7171392279c1968a6b007629a44bb86070a4a137c1908595140a2ecc16f4281833a15b4222847f0a7a178c105853b073e0e741e2854709062da454b837305010f9e2ca8a6d03ae25021edc96914fd0e2e4e48717176909e653487e704f105ee5348a6b065a0f4c01d80b105be18fc4ea85951456002419c831514da167c1c5894f0cca05ea1c5c03b01620c545358a690c921b044868579082a0b6c29842df94562bfc00489c90e2e1f9c37e82df02821d14599838b00be1dc43ba86170c9214fc5d643d38076165418a8bb2858f283c74082c68677075c2228536865b00ec2ca8a6d071e00ec2ca8a6b14d20cec1e6897714d229b401d89e7065a0f4c0588a2915fe1a4c01d80b1079a21cc4f38a6b12ca18244bb8a6d038a29a44e487170f52137c32889fd140e0f6c0b382ad18ce0a9426486390eb625fc0f743db8c1221ec44088d5148a0e2c36185ee87a70f3401d8bb306421942196ca5307a5013e1b1804e858f218c19682c684d7349c62c826a876f16fc62c8d28845728e4534863f14da00ec0eb81390ada0ab41158a070e950b4e3fd83da858f0b4c16382aa8717291464d81f486fb30646fd830b166e0b1c50782fd1d020b4a1bbc2c705a60bf216fca471395029e6f880a681ab348c16f40d38036007c25b40d181aa034c06840158022005432c419d8a2a0ac40ce4341801a225219ece850ffd0cb67428b8086233a14352430f9d061532185ce8317010c067308e6e85ab365c5f042d39d161982165ce8b10c90b1e74582d4814f029c40642b38b1a2032147cc5d105d0a26053882e84d709ac53d42858ebe379a136c9d314d109861748d3e83cf2be40f3425b82621162114c587051d082e0e987ba801325a400441fd939a1fa20f4c3091a8906064cf827f1a89030e4288181018623120d6c509071606b20dbc90712b2251c36b4195953a316a02fc9c91472017a0beca5f0d5a1e0a01dca7300762954539817d079a29c401d88b512ee221c3cf87a11392063e308891082fb29a401d8a7313aa29aa0a1ca2114e504b638e82cc821721cc39e407d93ce18244b28823089e0c84530405986721844085403b94d629cc0a1807d0d3e36345168a690c7e1f9c53883391cb622d453681bf00b2259401d8b3514a61ea470d817d00b236846828bf1180e29a45358ab7034a131c669899f12e61f4c347830f1a8a336c28e8a7114e622d42de81bf12ca00ec2ce8e6b055a04e42878bd31d1631e46f8869119c62fb40fe8d95025a36a453d875f1a5a154441d84e3104a1cf20bec7170c1205f442786110e7a2bf421486f10fde05920beca6b0c12279c38b87e712ca2cb40858b7510461e6c21486f102220eb450a813b177d050e5398a2914da06fc538805914d6259401d8a69166a1ea4439817d007629cc5298e1b00b229c44398a6b14d21ea459a8d0517e2131c6038ab7034a3014669899f1a8a336c3778a6d0b7a06fc6d0859d1cd60ab409c850f17a63a2c63c8bff0d22338c5f681fd0c02050c6628c4f182a365c6988d091be226441dc818f14d22fc45ff8c0714d62adc66d8c4f182a22d44b28da10e2e279c31286511b1a0fb46db8d2d0aa221dc271418f9062082a0bec1670e2e182419c87e70dfa18fc39e8afd0fde26540b2c3ad02762d045df84c8828729cc51487e70dfa18fc19e40bd8e2e27245358903082202f45c186b682831f9c2f4405f8c7e0b045c181d880b334145f884c7180e29a45358ab7034a334c4cf8c0514e21bbc01d8a7300be294c70d851d00fa396c2ce8e6b0d3e363451880591bb616340a08e8b02862fc46828a73007616745368cdb00be396c03e8a531c3629c43778c0714d229ac55b84c7034a334c4cf869f1b1a01646ed8c05146216340a08e8b037e14747358341065a338c6f88a8b0dbd050e63c8bff0e4634944188d1b1be226420a0cd0517e2131c6038a6914d62adc0d28c0519a6267c518858d007629cc02f8a531c36147472d8cdb14da39ac276850f1be231e4645882f0e3a0bfc68a86151b2a3494690884313220f9a02ccd0517e2131c6038a6914d62adc0d28c0519a6267c539805f00fa1a7c6c68a310076294c18a8e1b0a3a396c66d8a6d0dfe16747358059058e06c474582b318f2322c38e82ff1a2a3654690869717c2029c24940e185d20c4202fca73007616745298a6901c205e470d8cdb14da1bfc6828a711cd62fc42638a6b180e2adc33181a519a630144cf86ef02fa31e438e8bff0e4620840a08cc50b7a28cc6cb8be11a22017c6ed82cb1062063c28e8a710dde34145f884c7180e29a45358ab7034a334c4cf817d18f22ffc391871d028233145198d9717c230144108d1100be376c165883114da16f40df8a73116a0384331803b14a6386c5288a4719b61bfc2ce8e6b082237c4645899104c20ee43af83371bca37ec59b8a371d0605947378e6106661f0c1808d8d0286253417a85f30e061bcc1be82d2831f3a2c0c78c8b04c21d7c6f288c907720cdc33787c7032a0c020c7ca6d037e14641568139179e169c0ce8289031e13d425683730ea5017e6828bf1180e29a45358ab7034a05f463c8bff0e46017a0a0cbf114d229ac55b8c0702fa31e468281a517fe1c8c53980e10cca29c402f814082fb29c43778d0517e2131c6038a6914d62adc0d28cd3133e301407086630076) (ReplayFast.packedGroup 6 0x4840c381af00e2121c554433d99ca07ba15ec42309f616045264159873229ac01e828d083a05540ac8b69162e01ec15e86c901950cee3b98aa48203273c0808280865b140467b431199b629b413885b4861f0aa466543079a0a29ac3bd8ade860318dc0f342df8dee2eaa12fcddb1a4a28746ed89911016097c2ec42898be21dcc4ba828885b330fc0d942d196da21b2164ca7303ae0dea163ca6b12c2307214ac47515750a262f88742850324e42b442798ef60b32138cc65191631e438e8c3f0abd09ae4b88aba84b328c438e86e284572c0c2db41e39b4218040ca41d98c220aea07ac5bf01ea342a0e2c86306020cf417e80b906221474740400b967a002a069c123003e006c30780d28367348c2da84bd05a103d6696855101e906964c886ee833f26440be41959b420a241478c59143902f630a80bc82fb18541dc80ec825b336c536812d04d505ee53586c10c89059e3a38a7282cb344c69440ed98321a0407640fb9b4206ca076c2cb0616356205ec99110860ee41658c190616352a02fca3915fe017a01dc445075500d601a803b0b2202f401d803508aa29b42b68b6080bf1c5c53587e70dfa0e2c556805f19861924360863b129e251c342819f0eea14fc1ed8578817b00d401d859314da02f42b6844c817b00d401d80ed079a28a453680fb016216445348a7115fe02f42168d2b02d616120a9c7db060d02f601d8a6d038a0f3401a8a6b14d2059c3048965017903b60588a6b14d229c419c81530cd2257c13c80ec82a739ac5348a6b006a00ec07d80b114e20b7c28e8bf1098e2adc60381a50fa62c04347869f1b1a168463c82d90e3a1b8c5188ddb14da336c24b89d51a0a16d469286ef19be396c2878c8b059a344c69488c90606210c2c88e1b077237c460c8dfb166e283c7408c69061e332414a83330f86054c2c2816902d602aa0a9ca6914d61a7c3d4803509d60ce46c6803b08aa368468b83ed0dda34bc57440fb807600d42c8845502a603ec534803514da29ac4ea86e881f70c5c0b34035806a29c2056c51d058d013e57e8a07141a213c4d840358e2e00ec2ca803b14d229b453581d70ada059429e839d073e013c27f832d0a92111435683ab0c7e279c4b28609041603ec08a8acf099200d415281e707fe242447886230c3204440f18669015a222a0b2c04f14d200ec5358a6d065a275434940ad89fe11142b6819d01ba25040bc82ad0546312409d8a13095a12bc4b885c70329013e536876114d229ac3d4832d0fce00ec536856d03ae11141d5863f12ca182419c82b902ca0cb45348a6b001200ec5368549088a075c356856d075618fc4f389650c1205f418a86ff17e229a45358ab7180e069463c871d065a2754682876b007629b40568549105a1a7c6c6844503ae1bbc6ed851d1cb60aa47358e1b098e06943e98b010d1e0b6437183091462349466f86151086341466d8a6d04e237c44c8817b0b7e344c1668c8b08b62c54213804f07fd05f626482a507fe17dc62488ff09ca188c5db813b03b20ec4509894f128e12d423c8a7f0f6e12220b2c0590f361bc40b2842882f7386c1dc8df106f903b6516863f14a624f45b781d910b6216437640ad94da29ac01d8a690c1225940be8873015a096432581d70b2a03ec26440ad94d200ec535832d0b2a03b453681d7147218fc056817d13ce2594304856d01f6132415286490c9617dc1ff88fb1892184437a815d075a0a7c3eb89d70a7903ee06e8a6a81db29ac534860912ca00ec0be80ad065a03b440f80fb099219241528a6d03ae28e431f89e707fe188c0bd8aab0cd205e4140417b83ea0ec457f881d185622e420c88de81f70aa43fb83e681db02b4536803b0726075c21b40dd85521fdc4a040ad82fa279c53589650c120cb401d8a6d0ada29a44ea83391456075c2ca817b01da0f4c19d863f016221cc57f80fb067621cc01d80b114d20cb431f8a6b067205ec1e989770012279c30486fb0dda0374332885516b21b442928a47140e08ac4df8623015a1fd416486af0d36183207dc1f5080e0aa415684c90fa218a407d82a50f361bd444585f711e20eb4344860c867729ac534832d067205ec1e9860912ca05f44ea8a6d0076075c2ca80ed13ce0dcc26482a507fe23ec1908a6b14d20cb419c817b12ee00ec2ca860906762eca203ca6b14da27540eb894087ff29b40eb82ad18cd0f4e3938c5504b10dce535803b14d20cb44ea859514da05f40eb82a9128103b607680ee8677279c5298851036f323c5b3417b807629ac534832d13aa165453681d71456002419c817d13ce25942b6833b0c7e02c4439882d15fe09640bd83730cca2f4c31386ed15fa250437a87b3134607d4154813b01f21e043bf81b716820eb43f5868909190dce5358a69065a0ce419d887304b228ac01d80b115fe29b40eb89650c1215b41e98a6b14d20cb419c833b10e60964058863f062a25dc515800902fa279c30486ed01ba21542f586d10a4a291c11589bf0a02188c1b981e687a71adc30c8617055215e431887b30c2217321b9c7f50d5d0cee4bb8a6b14d20cb419c817d08160f4c52988510f1213e45b3417d94d62594304832d007629b42b68a6913921c5c3f386fd028211ec59981d706e616540be803b0b2a0cea0bec3ff0d6e1a14222817c87ff28e457f88b9158d0cee1b9803b0676))) (q (ReplayFast.packedGroup 6 0x18244b28c810762073c5018a0113fa0de4209831d037a2154427864f13420e740ee86f1061a063c01984eb060107765358965107a0ffc0fa88231116229446e41bd80320c744f3871711f6181425f8501020d044e16d895b19d1041e45a8a2d0c7a2b840f382f10072083c08340ff853e1f5413a40eb8b56279c38b8b750a4a14044e6891d0db902c67358e5b0a3a03aa055ca6b009e29b45388a73116a069414385b680fb29cc42a884f0819013e535804f071e29b2027c07d14da15b40eb80ab1cd600644f387170b56363405980ff1c36152451680b101fa396c28e811310aa013c0de4113803202ac03e8a6d03ae152407e851d1cb629c43778ddb01fe386c2d580b31b1a37c463c829b197a322c0ff8e6b1b422cb40a088271a0a32244cf8ae91a8a25cc51a8c2d0c2a264442183b918320c2c1bb8e81141e044c59b41bd94e21bbc6ed8965003218246f88c79053632f464581ff14da279c38b8c07187e096451a8615108606f413287d50fee1ad4125863119021bc42ad83ff03e906f600c8c79053632f464581ff0e3a301c61f86e314e21bbc6ed8df113ce368438b8d050622287412f83b918320c2c1bb8e8107b6283a089cdfb0b7e06f450e40fd8162279c38b897709be272437e89fd039e320418780fc81ff182453889e70e2e21441388b77056e328407f89830d8e099c19e40eb9832044a073c03f02861e74459407d81560c1c70d81dd14d602ac00c89e714e61c5c07383210ca6147429289cd1386140472d82ef060e386c53884131cd618244b28b7500fa0f9c3bd814101d507765358a710dde29cc45a8ddb003231e414d8cbd191607fc6f885ab0166363473589e71b421c5c30484e503ba29c453980090dde22d46ed81ff1be216ac6c689e71b421c5c38e8c7912ee1b6432984df10e6341442a8a47133e2bf42dc8d45028622c451a835b143a097c2df83b91bf60cdc59b8a3710c60b2c0bd82fc83bb396c28e81a51a0a267c6a28a350c2a210c16582fd01720c2c60c83b904be06f66038310834b1044539417b81721474185414183062af2075c01914e616ac6c68da118f20a6c65e8c8b03fe1c746038c3f0dc625cc05982591be229c44f387171a0a0c4450e81e30c2a210c16582fd01720c2c60c83b913220f4c09640e794d600645368717180e039c64082a90fee126a073c0ab060e386c53985ab184e29c440280e70a3a396c46883411cd6279c38b80eb165a2c844118b5d170e07d4549820f00ce2f62075ca710b8a00644f387170c121394539800910aa213c57e814302f6006453985ab1b1a31e414d8cbd191607fc0598c3f04b21c743718cdb14da2b0c07588b102820bfa0bdc1f5104606f4445845d0caa228c32586d514fe0ae452385b2828334144ea8bf281d736844b98df1143a078c30a884305960bf405c830b18320ee44c88d271b6e21dc1bf40e78032279c38b860909ca29c4539800911a2104c4bb865309be272437e8855109e291c57e814306b605ec07380eb1902050407e89f105520784665417b94e600644f389c912ee1824735851d1be229cc2d58d8d1b4231e414d8cbd191607fc36c8d05133e25cc0598d4514e2171414786fd1456301c1888a1d1a4e06941dc833710860b2c17e80b9061628dc59b8dfb050a0fb40bd81f5103a208c0ee899282f7301c66d8a6d0e3a31e46458ac3059a2fcc1b9817a860f0064535828994e6294c4f3871710a226d44e682b713062604538895b118e18245bb80090d8e09c427289311a9e077c3ce814284e3294c4f3871710a226d44e682b71306260468e8a7112b6231c65b860916ee002436381f509ca13c449886490e9e28f40ef40ab84e205ac0b480ab14d909c65388a73116a29ac2088a7114da0e643778ddb1be229cc00c87171cd60a246c68c79053632f46d08c8b03fe02cc6038c3f04b228d466d8271073633a416d8e1b13ce1c7468282c30622264450e83b9066e10545388a6d07321bbc6ed8df114e6006438b8e6b0512363463c829b197a368464581ff0166301c61f8259146a336c1388d05058626441cd8e1b07720cdc1888a1d19d20b6c45a8a2d0e3a21cc02f8bf3079a37ec59b8a37038a0ccc3e1830710aa1032183c019191631e45358da10e3a2984413882312420c1c25989f6882b396c60c83db010510463cc8a55122a20e457743db966e0f6c6fd440d95fa246a1cdca7114e61c5c5368399051222d4529825714d6214420984e1161e19d43048827104a2484363833d0966099c21a88748733104c5388a7302d205ac1cd87a3073229aa205c4b319450e6600c8a7310a2138426989e70e2e32dc58780090cea18241cc8827115e13940a18921041e11ac5c3860e880f29ac30482c7124e266a046c6eb01190a06140841914950c3609386f110922caa144c8b5145a0ed42cc89e70eca33a416d830d10c2217c1448a4a87ff04f409587aa87cf182427285c512261ff45db43db8b7e03c46db8d05191629ac1e6860907a72fcc53681110552126a1e6cc0714d6336c53685bf19de34a21ccc79b0f3a214c3048ca10b962bf43638b47007e2d621c5cb4d11b9015e659805686fb28d4692837b8c2a26441dc80ed9cd61474076417d8e5a1c542f640a79a4e029c0d2817c8517294c14543738fce1a1c23d41879776222a090c8370a2101c61778b550696) (q (ReplayFast.packedGroup 6 0x2aa42128ad91811013e42d8859067a29aa002ca71008222d46c68151005a0c8400c8c79053632f464581ff1be21c740028e5b009e2144016404f9c3629ac6038c3f0dc628c403e841314d60fec6138bf514da0d04027801908261c5c3cc8a55030623643f7805e809f06fc536819d05de02ac0278413123e02ec47c835315b101f66ed86ef145a069451a8d050c2a0c446928991077201f4058405f818e0d4c56c88f8800b01045c4851d14e222d46c681510dfe104c01683211cd6006463c829b197a322c0ff8cdb14da37c438b871d12ee07940468d050516267c70d83fb146229ac603831117ba001420983fb184e2fd40ce82ef009e0d041c880ab020202ec48f89d115b22d741a78349052900166ed805f0dde0f1c5f9828f13220ee419b884305960bf405c830b146e2cdc6fd8165059a2b94002877b1046215443d836706c604c440e89090f16130c08540bb94fa159c05d80d08203119c5ae88f8811b28ac53888b500fa00b6536838f005a02342d5402d94da00b41c740fd8ada111429d85e3062a104c5548ad9078a19fc256847108ee142a063c9e706ce0d8c4b786b4805b00b4020808d14d6031c00c8a7114da010438b808d005a075c5358009057a22d418a8413033a294c4f0891f01fa26044c181010d8e0cf44f589ef0e5a180c29284e5007e270c1e188dd043a2aa2080c95f088a0af418a8413033a1c5c4c0898314021b1c19e872d0bf200fc1d888dd05f60dc413540fd8e2e279c15b40c78282025e18a841307f625b40bc8445057a29b40eb819d123e25c433f83bf06a62b62040c95f012d00b60468a730b5600b2035c18314aa2762016c06b1c3629c40208a73116a0234209831507f6031c1a0802d11f20d4c56c402d811a29c40208a73116a01ac70d831508260fec06382ef15a6013c4b6839114da067404089d115b200cc1a7834906a22aec01681050c1e095467c408194e601ac0208a6b082625b40bc831514e222d40468a6d033a1c5c1a082ef0722013c05580810fde159c53e891f0f32060c52a8738818f363453980b3003231e414d8cbd191607fc38e8c07187e1b8c5188a6b1be229c438b8ddb0dde069451a8d05062234944c883b9066e02c44f386528103013c536819d01fe00840408057017604dc141891f13aa2b8a055c4f50fb901ae5388a73116a023438b8a530156273c448809f0b86277c4f2806b14d502ae5398717011a294c0558a7114e6294c3f78a2d14da22d42b98981142a1e7412b8a6b1a9e073a055c0ab13ce317a055ca71008229cc45a8a5304ae02345368b6d01f901ae53880ab081e260c11e89cf14a61c5c38a85c90d8e01ac57e8935097628f453f8521194e0f5404387450e821e9c01f87910d9e031a07fcb6d062a2e241688d0f13d627cc67b40fd862a104c529871713ce256c65782b70a02260467b8d0f041e29ac304833d0d8e1cb42f38967137903465c4860f062a2db450982d11a1e127c28380e080af0c545368b6d1426343c2578056819b0a0c59d40bb94fa08fc1eb80d0816f258c0cc40ab945a0402035c9cf14e2257c38a82b90382192c03540978cd22dba046ca6d0082023404b8a6d011a11542b681d714e2010405b80ab059102de1d5810114da010420981d7065216145c4816902d602dc604409788aa15b42868ce906d20d8c19184a1026e1a2a046c9e714e2010453988b5011a2b340ea81d30176010453988b5039a050c1948019019a01045298019081e0b9c04b89d103ee29e453589cf13ce1c5c30484e5001207042358c35104633ca066ca2d02022e2420980cd14d502ee05d832917ea067438b840f16a62e84008802f02d60da41b1835301fe2d6c608803f139e1d043bb844308421de44b881050c1e0a0c11c40bb945a03f41948ce917de0da41a9832313a2026c27586dc811b29c40208a73116a279c083801913ce0104194819d14e21c5c20780ab17ea25b45d0834114d60e441b18353160618245628767093a1ddc09d84430842144c3bc8a8101760232083ca2d020e29cc5168041116a0ca400c810108262e240668a6a820f03f41948bf5033a33a41b1835314d6069448f844309d61de428186dd12e212bc23b86eb09dd03f64e783b5186a0f244118af114d50336539844309d6294c12b895b145a279c28687170c12139407e89810d8e0cf40be85f9137a0bc41d88823019903f653980090c1207f45298a2d13ce12fc02e8c0d138628f423c82d10786083c4f78655109a1b1a066cbe711c502de2c283e906c6076c490898f077902ae20789e714a60b9c04b8a631302279c4e7815714d6182438a82b90d8e07e43258b7316062b1204bc3290c5e30442c2802506a60b8a027c291079d0106055844500321c5c02780ab14d615f46408a6d031e1524020864f0742073c19081d7071e29c400c8717009e02ac2be8c810762310c4b289e70c12139407e8009140227f451e8657153225f40838655030d0106538801914da152438b8a6b0afa32041d88c4902762594304856d03ae00ec4f38445165a2dd41d188fb0d5a209c41188250222083c09584070c9204f425084a510261b2c020856b03f62e3c4074041816e29b40eb80190082309c066851f0a46026404b822703e22b520c7ca6d071e02ac536804f0f6a115453881d70d5a15b41d58cb10032279c38b8a6b0afa) (ReplayFast.packedGroup 6 0x315c55d406b80d625b2038cd37009e262c137406b88120a840328cb518ae15142e38705036a155a032c4090542075c2b6844518ae296c38282d10956262c17c811480bb075c38b88b514a6257c248867b0cee0ae42b68cb5088a1c2c4f582d113160c941d4811480af2fec14685b703ae0562026c04d14d5013e209803d062a30da026ca7314e222d40d28a7314e229b401d88b5000a0a342db8c9102aa0134027884716a601c2027c04d06420014538803b082600f403283fb06a62372026c41314e6013c538803b116a29b402b806b00e60174002828d0b6e085c026896c80e710bc19c8457102a1bb2026c155051a00f435e8505009a0d2c5b4809b15f501765398a5300ba095c6ae406b94e2013c5398a6d00ae28b40028c91007622d410b828d082600f418a864311ba0d2c282833900d60fec16d8d3709fe274449681e704ee0bc440086950d3a1a3458686b90dda0ae4478878e80d7294c040405780ae02e2027ca71009e01cc535404f94d629b45388a73007622d4027806b108e00145c28c9102aa2d4c038407394e622d40d2407190ba0a34209803d10be0afa035ca6d0826013c1908005007629c401e806507f60b6c4b68a73116a0a345c28c9102aa2d4c51686431a6e13fc5b489d1125a079c02680dd01a10196539885b10b22bf405b40638276033a027c04f14d9017649c8a73145a1a8c4c0881500ba23bc474405794e600ec002828d081e0194539803b14e222d40028a5309da015c3cc85cf0286018c535406592da0e441ca8b690b6e13b40358a6a80c71e643958a5300121fdc36d867d058a24d43ec405785ce082c276819d045229c4207828d170a32443978b69072e2744535807700e601ec13b8c8d17b608841098a911432087c3ac810502ee05cc509875518be07cc4f58750809f29c4539804f00ae28b401d831518c600141468413007a190c57c83b100c629cc02b8a2d18c600141468413007a190c57c81e50b4a271c49286e1170a252c43388710e761cbc53586cd0a4a17f430e877f16bd018e05e83fb14d601c452a806300ca1fdc41c80f680e329cc516803b18c600141468413007a190c57c83b114d617f416d8003121e01c45c28c91013a0aa424d409d813a29ac5398a2d15f2253422b84c9100e23cc533409d89fe1af4282804d0c1e2da447c82e5013a174c2c540bd800a0a34209803d00ae190c5398a2d18c6294c1ec8257102a35745354071800a0a34209803d0c8629cc516803b18c625b45358a7114a60f6435d8257102a1b1a02bc03b062a001401e8413051a29c402b8391072a2da42db81e5045213fc276819d036201c4195850480af29cc01d8a71116a0c54002803d08260a344b6840314d6294c16d842b17b614141b68057045213fc1738b6900e1015e539800503ca1b84339404f94da001401e841314e600ec146804f017a1cac52a80d711a2018c032845f00ae1fbc18b850501fd02f6027803b062a001401e841314e60a345c28c9102aa02f4468839714e228b432180c707f60b6c69b84ff16d224b40f3804d01a1035e53987990e5600ec18a8005007a104c146896d080629c462688b50a0a23745c4860f06920d3c5a58aba81a30bc41d88ced11c21a3444640c7800a324405e8a7114e6294c1468a6b01021af469b804d022902f6002803b062a00f42098a73051a25b42018a6b14e2294c51680810a0a237427f8b890c1e1c341a4834f1576128c22f8c0c817300ec56e8004809f013c3fb8a6a809f0aa40028c91128234dc4e8403b94da001402780c7073a0e7c5b4839314e20e8400c80b90e56279c14681d7017a09f45358413109e215415489a50c121ad44b28795049604ec01e836502c2051c321803b01a229ac4b2832109e6079c64f89091489034606887cd0f7e1acc1d68b4081a31cac39b8656818f013c4ed8a6c817b1cac4f381d704fa29ac15486090d6a259459683d108a60e8c0958825027a1f243de8b8f0ada051c01d87aa817302e453640bb8a6a275a05cc04f000a075c6488ac90172013c00281d7159232441df864f003229ac06e87170dc2279c50589ed012d02e61df856d0a79025e535860914e2259447d8649027e170203eca6b117a258403e404f94da06fc0278a70811b20fc4f3862318a5015e52a8799164a2f22027ca6b000a037404b86090e2e29b453989e7000a1b84648804f107e223c4348524809f0064002828d14e61c5c4f3860901ba188c02784ff007a104c6218965011a2b244f386090e2e03743118965113e015c1b58d3501de2f32046ca2d116a190c533808d03ce0c8439b8524812f00645398a550f3228b445a85b304ae20e4219408d876223cc07c407d8c12279c42884071799017e51a80bc80af03744b2860913ce0e5c549864f06d603bc47d404f92ca18244f3879b0f3a04643088c0308022cb447d873b037604f40958649193e2e8c3c34041862a104c37b876f042e1c5c16f82c1056a00fc14f8c3111b9001600c8a6d000a1dbc38b89e7134a126c5e18a6a805b075c1574005805a20fc536838f0082104c0168321003229b45388717000a15b40278c2707f60e7c535805f012d013e5368a2d057a11142b681d7116a0c840ce8a5310b6216457e804f13060f7c03e8a1b0276093406b80d90962015a03ec2bd088a104c0fd898307be286c12684af12e2)))) (q (q (ReplayFast.packedGroup 6 0xf84544880f0176072c14383930a9e24642078209010a01b40338089002a16540e58a6b017a20b42a04015864e1d6450c8061004a05dc0f9816d02de094417483cb18de029400a8ae3016e0744109824e8183279c1d140bd806a103c1c9859515121c5c1f082a914d62e945fd83fd06420b6c29489e70c122dac47d40bb8b2a035401a8003019e0e741cf8b03101e29ac1d0844b0a96031c30480c1017a02ec0e582870b2a279c39586230ec6073c09d8a0113fa0d745368d2b066233ac24a80d081ab0e3c53640d1882613ac019870c819f112c2a581cb0b2a292453640cb964e15845148792818f00d42bf8a6c818300d4060857f14d9030638b877314d6310c05ec03514d6165405c40bb8b2a00d405d839f073a2c0c2c28a6b101e199c536856d089a345c0cb8d2b03ee054a05dc5950896072c4f4856d14d902e615487f707c102de11b8a6c8167105c64e409d929a1aa2039ca6d0b7a336c6628679052632ac039409b96020602040ca731452076415d87a11186246a03dc003050e048c26281bf14d901de001803480eb0904645871d05b101ce1208cc0803f008c00f81a7048501c66ed8030807728dc43182cb02f600ea035c1ef0d8e12e202eccc50cf20a4c6328b01191631e438e8c3f01a9016e52a888680b302fc4b580031989015e01a8b290e1a00e43198d3a809b23f46178c2c808f1bfc1474041946a067a01dc2fd0b3a0aaa016c08703cd006632686ff0b7d001641c84ba8007000c2ca8a730b3216ac001859514e6001445a8a70800b1c5c53680030b3a165412b8019062a001401e828d0826000c2ca858f0b0e16642ce802d09fe117c496833f05ca0dd41ab834d06aa082c0238abb03d604143078075019500b60b386d0803329ac001859d0b2a29cc53888b504ae1bbc6f8800514da00642cc89e70ed2082c72d84ff1b420a34209803d0c8628b40598d8d191600b40d280591bb63414282824903fe267c5188973146a01041fa803b0511010670d861501da0ee44c88c2d17d62b84178899c8077085c386400594e229ac60380050dfe3634001859514e602cc00c8c8b18f20a6c38e8c930b3a07fc45a81a51a0a267c5188df10dde0c445ee828f062a095c66d8a6d0e2e104c2cc89e712ca18243b48e5b00760064001859d0b32165453989e70ed2396c6458c7905361c7464981ff116a0694682899f1b1a0c445ee80050a3a02cc5188df10dfe0c5473582ef05ce013470d80a71a2601042808b5d0dba0d4c59883951a1901064b2801913ce000c2ca8a73116a0694682859d04ae336c53687170e3a31e42cc8c8b008226d4308864b0672156c5f982788077376c616803b132214041818cf701da0ee460d8e1b1bf620b4428816517e6043416689810e4a1b1c19e88231379013630489e7000616742ca8a73116a095c38b84130b322144657810d0bba260401f86c704ce0cf2002c00514d500ee6f88a7313ce1da472d88b504ae1bbc38b8a2d195e1ee44da8e1b10aa184430a8afd01da1ccc0a183b9147e00ec47640059be200146ed8019000616742cc859514e6279c3b48e5b1b4222d412b8c8b18f20a6c38e8c9303fe1bbc0598d8d00b206945f98d050b72267c4588259143a078c69c8991060603b460d8dfb079900160028a6a807736dc074804d10f221dc10b86a10762191c22e40059b1a3684001859d0b2a31e400c8c8b14e622d412b85b90e3a0a6c64981a51a0a22c450e81ff133e25cc0598259000a386c6038057139a270c001859514e6006400489e70e2e182427286af0b3a31e464588b504ae01645f985b90e3a0a6c64981a51a0a22c40ff899f0b321da428e8e5b145a39ac6f8803b014e1924454835b0d4211e43d781930f19015e6038d8d1b42000c2ce859518f200646458a73116a095c02c8bf30b721c7414d8c93034a34144588a1d03fe267c4b980b304b2001470d859913ce1da472d8717136a1844325803a809b36d44548ae9115a0f54160403b92ca147453988b50dde31e47358df10ab6078c05386151a5a03b439283b9025a2642018ca35185a0dea016cadd0006165453982ef0e2e00f414684130b3216744f3860909fe1da4496877d0cbe317c44789811306175406d80c0800b006438b860913ce13944b280030b2a29cc00482ef082616642ce83f5118e32bc4288ca10bba039c075400394da0014146804d00ba0e741cf8b6903ae09f41588a6b019a0e4c53880570032000c395803b0ada016c61982a1088a0c9408a8bf5006225c43058a1302761d8c3b689eb15760d8439886e50ede00b202dc005051a013402e839d073e2da40eb827d056229ac066800300760a8459780fd13aa016a032c35906be129a02eca6d13b6013202dc05b009d015e00187f714d5000e02681cb00060134002828d13ae09a2001ca71000601ac536400394da29c401d804d000a0a3405d81d719221b8413b891f14d60ac402b8a2d00e20a04001805d00ca25b2038c0050076013402b8a2d051a075c13b82b1123e22d405d8413007a0c5432182a11a6e2e2446e84ff155209bc1b78565125a079c2a287f9131607cc4878461047501ae10b804d000a0a3405d803b03ae3244370805704ee247c53582b100e201ac0268717145a00ec002828d14a624e402e86bb006e19ec33b86ed0572111407286a30e162c1c41389eb0c86) (q (ReplayFast.packedGroup 6 0x279c4c341cf80f21d62022c039008a1d5c18d804b11b904461438034815f06fc0c680ae8197044433580cb14e5036606c8a68814f005405340d581aa29a20c8c1910069018e4e4806281130224534405180a229c2035c85300d5072e2b68a1514e506563b48a72808f011c0ca40cd837e03320e0c56d181a29ca059c587016506f603e8c46837706342aa4019803203ea0dac18d19cd06c60c68aa0834f063411a41a5800600d205dc0bb0715031620980850189067e2bf8a6c833706fc5364199831a33141498cd6832f20fc4e7814283270eec2c14191816e2aea03acc7900e9063e5818cd4831b000c01a4189800600d2028c05114e5023e0478a7280b7016c53941878a4e29ca002c00514e506160cd8a7283070b4c5394091812229ca0c0c60714e500260048a7282fb166c539417b9a6629ca0bccb4f14e500a60148a7282ef33fc53941738db229ca0b8c4d914e505be4418a7282db1ee453941698e3629ca0b3c31914e5027e04f8a7282cb31f4539416394f229ca0b0c24714e5057e5fb8a7282bb20b4539415994ee29ca0abcaf714e5055655e8a7282a72c84539414795a229ca0a2cb2514e5050e2928a72828316ac539413f8ca629ca09ec5c314e504de2b78a72825b11e4539412b947a29ca094c98114e5046650f8a728223233c539410d947e29ca085c9ff14e5041e3d08a72820322f453940ff92ee29ca07eca4714e503e65288a7281ef260c53940ef8f3e29ca075c5bf01af035c53840e78aba2c6a06ec0571b4237c44b98b7d0061036e1c08d0081b30a1c03c875881af37c437785a281ab104c6a940d18e2e239a067ca6b0fee30e2065c7a10c59031e5d48706817b2ee421e40b78006339c30740ad94da02b40e68a6b0cfa000c1438ac105620054539867b025224bc14e80bd015a0734535867d050e2b042cc8c0b004a0aa433d812900f202dc00081ef02ba279c12940bd8e0e02f41f883e314f2064205ec0ad039a29ac33e82871582166460580030552009433d81290e0e084c3ae80b7000207bc0ae8c4881770bac1c286dc8173133453940b78b320a1c11540ad94d6110c00a8a6d082624a4497867d0cee19ec3348003050e166424d85b7056205ac0b48aa709d60a74056807903d60b9461184b3013102b60df8b1104661c1a04cc4b1020a354a04bc7c7066902560928b9e811f167452a8a9480fb294c539407192e601c2036c41303d62b3c01986e680d306240c684a680cf06fc53640638a021aaa030c6570c1e14044e482eb1845015e28c8cba80ab14044e7806080a322d40e74027918e29ca012c7190e2609ca00ac025139229b42ca80bb0e2e009400a897b071d00965388015017600d400181cb050e29ac2ca8025017229b46738445071e1ca452a84450e42152c6408c49188616ac0c281cf0826280c50083050c66197c02b40258b2a00d40128a7502be058c6958a6c804b0ab45364015804a20fc01a859507c20aa4544871714d6312462181850c1200545388965099219241e48cf310462912012ca6b006a000c54486090396165438b83e10552310c012854b002a0a1c5c48413062a29c458e84c914da19246758c4b00a1009601a859507c20aa454481cb0e2e29ac6248c43030a04ec30489e7002a104c15e8025074229c44b28c8114da13240e782b10ada123c3248b4111ee114c65c8381161e0c843088ad903f60f02012c03514d62a2430489e7002a165438b83e10552193c01284c916d623ea012c2db12c21b4a00ac015004e0e7c01a800303961654544871707c20aa4407828714d6152c20982bd17620094013839f073a00d4407828700aa019c0f68ae280ab00d400181cb050e152c1028063006a16541f081cb057a0054013839d073e09bc1d080bb14d614cc2978a6d05620e042d58413139229c4544871707c20aa44f386530676015440e8977082627243298769136e0c844fe83fb05b628445228c4280ab0c84065805511b9018e5368035057a104c2a58015004e0e7c2ca83e1101e072c1588215070201a2012ca9b0246019c242846f09020efc56780250eae0d1c04780b5009607cc1c180a31892158c03140698f2611fc236806908a200941a34055876200fc26a4015802a16541c78a6c802b00d4001854b004e16540e58a71074202ec544871707c20aa41438a6b0a6614bc00a806d176221444f389ed012e03fc5364015804e00d40018e5b002a376c6f88a710dde34146628c070cf20a4c5448b01133e09fc1ce859503960e7c1378c7900ea208451a8e1b0c2a015405d85aa80ab36346928991077201546fd8b371a9200d472d8595074202ec544871707c20aa45358c49188632040c281cf1cd627f4056406d94a6026202acc8b187e01d438e8a3302c9009e01a802700da000c40781cb050e01542a58a9b1762048c03382690b2a00d420983f9002a02ec544871707c20aa403e8595006a104c1fc80bb14a61c5c5358a710132025203ec07d028a279c4fc82b6813326cc38a8b490d7502561a584131a1e2b6417581eb08a20bca02ac03500da000c0e5828700f21c1a013c06d006a104c05d8a89101e0a1c013831b0112015401a8003101e019c54d4055959e15ac0b681d102e2015404c8094811300f445d8b6880db165401a81cb0a960f842228543042a29b2030c31519ed005601a80030b2a) (ReplayFast.packedGroup 6 0x2d7402840559be201dc662803502e600dc63c829b05261bbc2098c3d0aa200e453685bd00aa117c02c8a6a80ab226c6c68b8919b632ac0a88da11056015c535816900a901660c1896500ee331401a8173006e31e414d82931956336c53681390b7a06b401c85511be22e543778721082630f402a80f701de195c31982d71136019c30f808b138636345c487ef02a236844158057055a066c5128899044602cc3f982a50d5e29fc3c28219104e2ea428b813680af042401a8c3d11362e246d08d8d0aa205cc72d8e1b153e01640258c61122e01c202ac721187a015407181290da101564b28b95171e015408b86350c9605ba02ac0350072104c54f810f0e3d01460bc8621006a36340a881f300c220ac0bc81f30c1e062401b8c791be21bbc01a8e5b0c4236343908c3d0212386c028845f0892134432b80551b42015c4b980311bb6031405483211b1a25cc01a815110561bbc0188ddb05de279c0354061806a1c8461e8da1007e0c542688cf680af01cc603405182f2183c01f8062803f301c02b80511be212a401a8d8d02a21bbc01b8c7900ee396c61e81091c36090403081cd14da01cc2b88567146225cc0318123003e2ca451185591bb62dfc018406180ee331401b8c7905360a4c580805100da00d46c68151187a1a9c0308b291462018a02bc13914d900fe0bc860f00a201b45ca80370e4230f401a8da100ae07cc10b812f094e01941a6803f1b422e543908161032e273c4f189dd110a01bc17d403f88262ca446e86a7062600fc083812901de1844267406f9216241c05e40579b42015c536406380ee331401b8c7900de37c461e81790c421bbc01b8c7900ee396c0848e1b014205e40f9806300a200dc0738127023a037401a808508261c8405180a5018a0c7c01985db15b21cfc21c828704d9037655d8a6c8143376c018897300c202fa037c29b052632aa030ccc514da336c2de8cc080a301dc662803718f20a6c14987211cb630f40848e1b02f200d44f58519032e36846c6815100a202fc5808a6d19b616f44b58c61146225cc03081091572145c72d851d1cd630f470d81231652007c2a9855d0ab22dfc6ed8c2d0081018631081f300c2018c06e80f70a36376c30880e703f204742fd826080a300d439089eb032e104c55c8517187a1f6c028850115ae13ec319816d02e2146c07b814510aa18440ab80b90f9e2de415482a5014215842458127107a01bc1a140a18b2e299a028c721187a05e435581f3042e2f1c2b08a6b0336199c53682ad10761784538805103821a9c2ff810702f501be53681bf00dd00de0508179006e183c22f8a6d029614b40f9406d8fde31b42544037806a00dc05080f702f200d40a084ff082601b40fc88bb182e18441c340a1824a00d414c80a1187a1c8432b8501029e068a050c03502f200f4092860f0142047c53640a1806a30f444d84130e42195c28081790c1e07cc59f82eb0ac21df403589eb14da070409c80a080db00f469b8125053205340d08b630c1e07cc355844900d9042600a810911e901065388df10dde01020bcc035036a29b2053c601014d058e3778bca825729c46f8812a82bb167413b404399ee010c36e80ab0b060dc41dd415585662f1466f41438fde31ea09ac1351a0503ae6ed80ea814f2874053412b851e1bba08cca6d19b62d92088ca6d19b61c7434185bd178103664b580d8821b05e407781070f2d042e01a859d1595042609480f709ce000206fc85113ce29c430481b681b32f0438e8682819f0cb44da40918cba0bdc55d407f823a122a035c9b51012317c4d7404598f20a6c65e871d191616e469182e0800720ec3538582800329c45358a590002000c083884102c500064288a59006a000c077810714da011439080cf00fe000418d82e501721d34535806b007e0ecc319810b00a2085c0da81f280ff00d40c48721008a000c53681cd0bbe01fc535815d012229b40da803480ff29ac14387f70e0e160c621807f156a1ddc4c640cf90a2060401a82eb008a008410080cf08be0552067c8510302296401a82eb008a0084307820100c614aa048c85114b200d4022860f000629b409c8107034a07344ad8027126224fc084885112b629640138931006a000c5368139020e03bc0e6893f026a033c06c803f055a009c4ad872100d6037c41281290c56024446b410983e6177c0d581230eaa15842a98559035204245368079050e3082084c0b508920d740c58069104e138a05ac1eb159e07dc0198ad9182e2a7c05a82a70e69033e03681eb0c6607dc60b40038006296401380cf011603fc0d840cf94da073c0018035050e26240de810d088613ac2188b7b006a0424067410d94b2009c033885112b624c449d89330e42347408c89e3021a317c0a181110962018a08cca590aea29fa033c11902561cca001c72110a2256c52c8027126200d453680030b66117c0e58b6d081627ac66e882711261ccc49d806680071584001406794da117c3f78b6d00ce067c0e84067821a04ac52c857503bd000e01a8003050e29b40338bae8363214452c8027006a073c55a808b08be29b40d8860f03e61aac03184eb0a55073e52c8035008a2402088ca5910a200d4143895b004e24c4353818d0222011449c4111837e160a022cb890e42074401a8039022229642098989039e240402241d190a2))) (q (q (ReplayFast.packedGroup 6 0x6a023cdf1008d010e53880151be21bbc72d8101104203b42208d8c804f00540268040803f00d45368287037e1c1a00dcb9d14d9006601a809514d9005e0638a6c802b386c000c07d000229ac4af8a708003000400f88510e2e0372000c01500021c5c53586770cf601b432f400194da00d400b80150002007c42881bf00320fbc565871714d619dc33d806d0c36037c280802719ee010a00cc03514da007c00a800100360fcc24d8a6b056219a433b867b017a006200dc01f002a214400d89e7013d009e00f80bc803700d400f88510826100c2c780190cda19c403680d0803329b401a801f0e2e02cc2098927036a018c42880270ac2006401a828700360074680804b01a90066307801913ce01aa00cc03514da06340df828705e20bac5518c20802f00d453680150002007c42881bf050e0aa413b83dd07ca163c2c383f50e5e005c00f80fc802f005c013803514da005c00081bf050e0aa413b83e5124e018c0c6856100320bc41758aa31432308200cca6d006a005c00f800105520f7439781bf050e09dc2c3858f07ca214400c803514da000415483dd003e1cbc42884b313ce01aa00cc0990031009e5368035031a06fc14381ab013200645368035031a06fc0d5828715ae0bac67d870c8033279c0354017803e2144336867100da034200ac851003e03bc01a8a6d0002214400b8063003e0294498893f127a009c15483dd037e0a1c13b858f07e60fd40488c8b1b1a05446828199014631e405f8b01133e28c4499893b036a376c28089c3002a33dc5c48a6b1a1e177c3fa87fd026208b4538806f0d5e321200ac03514da34144cf8da11cb6063466281bf050e1c7463c85b91a4606cc1618a1d02aa336c519801500320c0c058809707da0e241c68d2d0aa203a42c181170775028e01a8d370111024601a8a6d0e2e02cc0c681bf050e04e40488b1500f21d741f58a190e0e0a940828c2107020bac1a2806b0cba27ac2eb409194da00d409c82a9016606fc22384cb05ba209c08480db09c5009e42880a501461c5c535803514da0c545c481b5003e2144013860f008633dc06789eb0121028e536803510a200040df80ad055a2b2c1ee871707ea29b401a8a6b10a202940318931127e06d465b867513ce182416381030146106c10b80ba815b1c5c060404394da00d418a81b51a1e034c6214027806a29b400082ad07ba06fc56583f3062a2e240da88510a32076c3078b1500f203940488cf6803f29b401a8001037e0a1c0318a6b14e2257c56082b105460aa4428857f031a1c5c66a80ad09c2134c49880a5018224fc5c48043003e0b9403c818e802f00d4536802713ce29c4428840f010a0a1c177871701a201ac00b80f7016e030c50c402794da00d4538895b004e21442078001031a02140df828714d6182456082b10e0e108407382ef0702254a013ca6d006a2144538802712b6103c0008085037e0a1c07e8ac114d618246148a1901cf00d453681bf050e06340da87070c1e110c1088215024212a205ec06d0179038601a8a6d031a06fc04282870e0e08bc51181b506960bbc262841d0156039c569846508e613ec6108cbb15b61454070401f806a29b40df8287031a007c61040e794da00d420e87b114dd03965368035031a06fc1438c2100720dd420988dc8163396c058859d01cd01fe0f588f900fd00f601a818d050e34dc209803d01660c540f5820d11b901a617c844700d1038e6f88621014d02ce01a855909f602ca00bc0e501c603fc3684013806a004c00b81c7031d004601a8011002e0cbc5494117806a0a5c50481f3042e176412e410f8ab23272084c3a7054a0892000c035000202b408440f580420074175820080330edc16a804d0809005666280f50031003600a800c800700540014037802a00da020c0150081032e00a80ca813f005404f410d802a059a000c0150001042e00a810c820f00540af4101802a30f203ec01500f903de00a80f681ff005409440fd802a050207cc0150329020600a8080811f0054047403b802a00ea02dc01500b503be00a818681db00541be4005802a001202fc01500bd039e00a80ec8163005405840dd802a061206cc0150389020e00a80828013005400440c5802a05f205ec01502ed02e600a8172816b005463540a9802a0592052c01502b1028e00a8152814300540a3408b802a04fa039c015027901c600a80b880df0054096406d802a305a013c015004d019e00a810680cb00545ca4063802a0402030c01501fd016600a80fc80af005407c4055802a03ba028ca3117ba04aa01fcddb1a4a00c2019ccc514da336c2de80d88063058c53840299422050c1bf401f89d633da007c1bf021500365388003828229b40bc80550c1e05cc001845f007e007a001c1bf02f2000c3108b9500ee30f401a8231035615841568734800700c401a805502e601dc01f8061088e01440bc860f006a36340a881730e42104c61e831f00662b6402b8035001e00340bc860f172a104c03b8c3d0046048c11883f703520a1c0df82ad19fa06ac41d800314d6161c2b085530626041c01480b480af18840f9834b0dce3684268882b00c5014647c81c300f20a1c6104031806a36340a8882b00ee05cc01b8c79187a18cc6c68df11cb61bbc0848e1b037e01446ed803112e601cc603405180aa00d40b980771446) (ReplayFast.packedGroup 6 0x3c00082870afe16640ad8a6b17361cac62180350eee21f2000c0030026003c00181010022005c01a8a6d031a002c006801500120014007810118f20a6c1498003197a2c04645868f1cd606d40df82870dde396c2cc844301ea044c0008ddb0036003c5368035088603d400084eb063a279c3908003036a0a1c0328561156a0074001800714d5007653586090fee2f0c19d8bd707621ddc4c68039005a2c4200dcbaf0c42336c4b58c610c0207a447e8047006218541dc8c190106035c07580fb143a3634083837901ee006c2bb81330196350a00dc18d14da00d4005800d01ea06fc1438baf132e31e438e8bf31a79005e005800518f20a6c1498b010d1e07a401a818d14da0054004851d1cd606d40df8e5b01fa363400b8ddb1446038a00bc0090c0214747358e5b004d004e0058044802300340058c7905360a4c65e8b0118c2336c4b54007801e00144f3872102021fdc51286bf00ce26a2001c00f14da00d42bf8002800300d4000818d14da0c742cc8413037e0a1c042855d05de004464c8063000d003e005800f1a0a04640098c65180d004e0058a6d001e34145e98c7902320904603400f94da001401a800b002606fc0cc8a2f050e341400d8a6d001600d40028013037e066468282b101362c044cf8017031a29b400080350562004c0078085081e06fc1438263003e30ec10980fd03922b3c059838115b22a4a00bc08f002d006e13b815d0b1e32ac4cf81e9002f00244f38df114e203f407c8d8d1cb6012a009c00114da00d400781bf0026166466a816b09c22a4a007c00b006a29b40028009037e06645178d0514e237c400b8c0b001e2b2c2c7871713ce046c6c6801b1cb632ac00e401793ce063401a8a6d0016005400280091bb6005c4bc8c0700ba23f40188a710dde37c468281bf0332166404d8a3507720cdc63c8c8b187e29ac4b28609050e2b041548cd50e3239ac032871d04a6188c09d8a3301f6035c51b84dd09b603640148333011a1a8467887c2803b267c0f4804a803701844e489b8802f002c0048005002a00d45368e6b14e21bbc0328df11bb606fc0cc8a2f050e341407e871713ce363450e8cab133e07a401f8a3507720cdc058803b01f2022c075815d00b2015c6da8db701e222a44d288ad10ee29ac3b8870f00de0522006c5bd14d9002e0c68cc480133684002c315000229b401a800b037e005c5fa801d001a006c0008035001204040058017003a29c45358413000a0fec010803514da13fc22382f905ca2d141ba834f03210086062808880372e1448f81750035007601a841709fa043a00dc03514da06740da81a7037e063409282990e0a10ec4b884f7151a081a00bc00b0b0e003400480fc800b00d4536872b001a06740d381bf031a0a64032841309fe21f44e780c502fe01cc5f4873b010e01240498aa9168a0bac1728583022a15840fb8071000a02d2006ca6d006a067410581b5034e06fc092804f007a104c11884b302621d543d68ad880170c540048717003616740058e5b00c2272432b400b801203f400a800b1a0a003463c829b197a322c59e818d198a2c044cf827f003616740048a710dde37c46c680e11462376c08c80ec801700346458c79053632f40058b3d001206346038c3f00ba2c04184801d002e03846ed80330085007600480fc803700346458c79053632f40058b3d001229c4032818d160200ac6038c3f00ba0c24017801b009a000401a802509620bdc0108023003a0bb441483a50b1501366ed8033008500be01a8001001a00240c6802b180e017401284b1198a104c1b78ad9002e00bc6ed855d05ce0d0403f402f991631e414d8cbd00162cf458083090e3a301c61f8d230222010a015c00114da005401a8025001a31e414d8cbd19162cf45388009031a331458086ef1be214747358d05050e06fc0ce827f133e301c5fa891f00ea2084015800901f900ae6c68cf706de02cc0708bdd09ea376c21d804d00be28ec72d4025800229b401a800d18f20a6c65e8c8b167a00240c68cc5160200940068c79053632f46458b3d00120634580800b180e30fc02e8309005629b401a81bf050e29ac0bc840f010a157403d8c99018a343a015cddb0066005c02140259a0a06fc13f899f180e2fd448f807501fa29b400a8035033a06d40df8287001236345c48d0f0dfe02cc070803f0b06048c028843b077202ac19b84830161005e4f3810c801329c40008a6d006a019414e8c010652063414381bf09da16640ce8bf5004a00bc1a080790e0e005c6108245043629ac5c485130012273c024802b0eee027406482f5056a31cc3f686af024e080c34c8cbe805f000401a8a6d00d20be4194859917ea067421681bf050e06342218c0103d62c0c01781b9019a064a034c001006a29b40df8599050e0034012832917ea067414e850d08862aec28184af12e204145358ba91966247c16787f70eee310a031c001006a26141ca8b02801b00d4536857f0019014e53685510c261882025c035002a29b428e8e6b050e1bbc0768ddb010a06ec2ae80af014d003601a8a6d001a273c14381bf0e2e028421f401b8216016a006c00d14da00d40df8287055a04e403b827b009600d402982870a320c5403b801a809706d45c4860f03e630842ef812300f21d540348134803729b401a8cf71976118c47c846500f2)) (q (ReplayFast.packedGroup 2 0x2c00780090002000c01b872119b6322c0798cab000a00340058c6112d60922002c9e7000a29b401a81a7036a0e241c68d2d0c42014c12d81af02ea269463f88d2800b14744b9818d002a0024005800d001e336c1d78001000600dc64580f31956168441580191bb630b40808e6b1cb60102001c03514da) (ReplayFast.packedGroup 1 0x180010172003a001c0a913ce0004007805b00aa0202000ca710006000407e8d8c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840002080000040a00000000000000000a0084020000820000044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840002080000040a00000000000000000a0084020000820000044000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840002080000040a00000000000000000a0084020000820000044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 53, 59, 77, 86, 91, 101, 103, 173, 175, 182, 207, 213, 230, 235] 0x840002080000040a00000000000000000a0084020000820000044000000 hsat ?_ (by rfl)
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
    exact (j6.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
