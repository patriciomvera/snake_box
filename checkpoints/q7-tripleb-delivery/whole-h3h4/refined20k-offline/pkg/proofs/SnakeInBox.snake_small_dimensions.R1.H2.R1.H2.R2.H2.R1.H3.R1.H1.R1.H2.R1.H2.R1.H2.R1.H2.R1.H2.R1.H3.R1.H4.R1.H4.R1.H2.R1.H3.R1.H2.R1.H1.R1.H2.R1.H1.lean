import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232462889)) (.fork (leaf 0x10615d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762744d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d432835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c678cb)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ce1dc37867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xee15c1b817)) (.fork (leaf 0x10e1a1) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcdd94242)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de37c688cf)) (.fork (leaf 0xd219431825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x5d03a)) (.fork (leaf 0x17e2844f88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x12622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11d88a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac32863)) (.fork (leaf 0x1762b45588b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3345686d)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdc5b124a)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da344668c5)) (.fork (leaf 0x1021842e859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2744a88d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43d875) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb5d64234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432849) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd55a3246)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ca1b432825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e899) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3b472865)) (.fork (leaf 0x13623c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc658523e)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da394568a5)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12781e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e3346584b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021e43b869) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1de33c6584f)) (.fork (leaf 0xda1a432845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2402803004003004)) (.fork (leaf 0x1be27c4781f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6394718c3)) (.fork (leaf 0x19224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc2d7e23c)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x105145) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2644b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdf5b724c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd619431843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043e879) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb9d6c236)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61bc35863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbe15c27847)) (.fork (leaf 0x1722a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c54869)) (.fork (leaf 0x1a22c448889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844e899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc9d8c240)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c437869) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc5b8b3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe3dc037e)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 14 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xc217c2d81f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728e3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e234466891)) (.fork (leaf 0xe21a433865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1422741081d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x122814)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de3446784f)) (.fork (leaf 0xca18c22825) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x7506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18624c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc5582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1aa25449815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a23344684d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3783f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb7d68236)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1722d41c835)) (.fork (leaf 0x15229c52889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x124818)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1962ac45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc7d8830e)) (leaf 0x3703005c8b61682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde19c2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e638c698b3)) (.fork (leaf 0x1422644a889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe2dbe37a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 6 (by decide))⟩,(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3546685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11a804)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433829) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x123816)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ca1a432845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11e23445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc4581300)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2c45688d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144e82286))) (.fork (.fork (leaf 0x108159) (leaf 0xe05b924c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619c31823) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x87)) (.fork (leaf 0x14227c4d897) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c841) (leaf 0x125643484))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbcd722e2)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea35462895)) (.fork (leaf 0xe21b435865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16625c49883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12589a)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c23827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x13a2540e815)) (.fork (leaf 0x14227448821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2744888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcbd9031e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c434831) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c678c7)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1288a0)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d234464889)) (.fork (leaf 0xc217c2d857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233464851)) (.fork (leaf 0x1ce19c23827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c629451883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13e2444788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xced96242)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be3446784f)) (.fork (leaf 0xea19431845) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x6704e)) (.fork (leaf 0x17e2844f81f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023846f8d9)) (.fork (leaf 0x18622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbfd782ee)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1da1b435865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdcdb224a)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a23346284d)) (.fork (leaf 0x1021842c851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2744a81d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb6d66234)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21e434865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de2bc3782f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd5da4346)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x15222414809)) (.fork (leaf 0x1822844f89d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea39462865)) (.fork (leaf 0x19623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc758723e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1422644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe25bd24e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [23, 55, 87, 119] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b63346588b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0x138840))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433829) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd259d338)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca1b434865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc357f2fc)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21bc3584f) (leaf 0x110619430))) (.fork (.fork (leaf 0x109145) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae2644b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdfdb824c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1c61ac32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x85)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043c871) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbbd702de)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61ac3182b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x12e25449883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd9dac248)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce1bc34867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844e891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcad8e240)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021c436851) (leaf 0x115623444))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da394668c5)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c1380)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe16c2b84f) (leaf 0x129822))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x106a0b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x104151) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca19431825) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0x13224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x11e80c)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3646b857)) (.fork (leaf 0xe21b43282d) (leaf 0x134838))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1da2c4568ab) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12681c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xce19431843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f4768dd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f871) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb8d6a236)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x104169) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a473869)) (.fork (leaf 0x16228448889) (leaf 0x141852))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a233c668c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c718a7)) (.fork (leaf 0x13a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe214427849) (leaf 0x120810)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0x108a0f) (leaf 0x114621440))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3cc5a8b3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe35bf37c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da374668cb)) (.fork (leaf 0x10aa13) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb4d62234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21a432829) (leaf 0x106605262))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd45a1246)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x14620c11803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d239462865)) (.fork (leaf 0x15623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11f80e)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2c45682d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe0dba24c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1a432863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x5602c)) (.fork (leaf 0x1be2844f897) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x20220438841) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbdd742e6)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45588b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da394668ad)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdbdb024a)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c234467851)) (.fork (leaf 0x1ce1a433827) (leaf 0x130830))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844e821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce38c53867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x121892)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe65c5250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0x10815d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d432835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x4207c0e81b)) (.fork (leaf 0x14e29451883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be3446788f)) (.fork (leaf 0x1ca1a432863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x6604c)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10d1df)) (.fork (leaf 0x14622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbf57723a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023c440871)) (.fork (leaf 0x1762b45582b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b1360)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23346288d)) (.fork (leaf 0x1021842e821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13a2544681d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x139842))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb6565234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a432829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd5da4246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1d432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da39452865)) (.fork (leaf 0x15623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc6d8623e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x13583a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c578a7)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12789e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746689d)) (.fork (leaf 0x1021e43a869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb255d2b8)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0x131832))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c4784f)) (.fork (leaf 0xda1a432825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x15226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc357f23c)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be35c63857)) (.fork (leaf 0xe21bc35867) (leaf 0x110619268))) (.fork (.fork (leaf 0x107145) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2b45582d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2644b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdf5b736c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd619431823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043e841) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba56d236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde19c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4728cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd95ab248)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c66891)) (.fork (leaf 0xde1a433827) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xca58d240)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021c437831) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba354668c5)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe45c124e)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e334658c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc738e3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e234466851)) (.fork (leaf 0xf21a433865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x122894)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ca19431845) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x79072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x18628c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc157b2f4)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21b43284d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b45588d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdd5b3364)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a3144684d)) (.fork (leaf 0xd619c32863) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043f879) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb8569236)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c69893)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x124898)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f891) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c718c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc8589310)) (leaf 0x10e1b9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11462126a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x17a2ec5a8b3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe35bf24e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12a824))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744a81d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb4561234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469893)) (.fork (leaf 0xe21a432849) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e27c4780f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x123896)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1b432845) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12620c09803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3a472865)) (.fork (leaf 0x13623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4748b1)) (.fork (leaf 0x16e27c4b893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe05b9370)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be344678c7)) (.fork (leaf 0xda1a432863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x4f01e)) (.fork (leaf 0x17e2844f897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220438861) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbd5732e4)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdb5af24a)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c234467891)) (.fork (leaf 0x1ce1a433847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844e821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x121812)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c428831) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c678c7)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe5dc4250)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d236464889)) (.fork (leaf 0xc217c2d84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c234466851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c62cc51883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c63867)) (.fork (leaf 0x15e2444788b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xcf597242)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ca1d432863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x6a054)) (.fork (leaf 0x1be2844f81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x2023846f8a1)) (.fork (leaf 0x14624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc05792f0)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc5588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdcdb2362)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da374688cd)) (.fork (leaf 0x10218428821) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2744681d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3785f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11b806)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a432849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23a473869)) (.fork (leaf 0x14224446889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd65a5348)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ca31452865)) (.fork (leaf 0x19626c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758730c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23646a859)) (.fork (leaf 0x1de1bc3582f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17a2ec568ab)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe2dbe24e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b633c658c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e434859) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb355f2bc)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433849) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x140850))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de33c6384f)) (.fork (leaf 0xea1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc3d802fe)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3582f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b45282d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144681286))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdfdb836e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd619c31843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043c861) (leaf 0x125643274))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746a895)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a625449883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12581a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1dc34867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844e891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1de39c71867)) (.fork (leaf 0x15a2744888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xcb58f240)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c434851) (leaf 0x13683c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8c5)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x128820)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e3346588b)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43b875) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb155b2b4)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xda19416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd159b244)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1be33c6584f)) (.fork (leaf 0xea1b434865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x610a212422843084)) (.fork (leaf 0x1be27c4b81f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce394718a3)) (.fork (leaf 0x15224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11e88c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x103145) (leaf 0x1da3345688d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1aa2744a815) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdedb624c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xce19431823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043f841) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb956b236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235469895)) (.fork (leaf 0xf61b43582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xda19426845)) (.fork (leaf 0x1622a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c64869)) (.fork (leaf 0x1a228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xd85a9248)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1c2344678cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda1341680d)) (.fork (leaf 0x1822844e899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x120890)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23646a859)) (.fork (leaf 0x10a16f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17e2ec5b8b3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe3dc024e)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1021842f85d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x104a07) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb5563234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e635469893)) (.fork (leaf 0x1d21c434865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239c728a9)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd4da2246)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda19422825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239452865)) (.fork (leaf 0x19623445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f88e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc3584f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2b45282d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683504))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe0dba372)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a233c6384f)) (.fork (leaf 0xd219431845) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x5702e)) (.fork (leaf 0x14227c4b81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x20220430841) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11d80a)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b435865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20238440861)) (.fork (leaf 0x1762b4558a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb035e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e234467851)) (.fork (leaf 0x1ce19c31827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13e25c0f817)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x15a2744680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c668cb)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xe65c5388)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9219aca4509c60d62199c32f14910cc60d082d110161f2c419432f947e138c16a432d9cb6124472e41b1948620bc57f882c82cf3abc0d88eb082b305640b386e4864720744138862863f1d4c3a881948637068c00685bf060b0b4c4f54303942a25c417f8a57136e1cb44ef43018f2217cc31641e583ca28fa17fc86f10e2295a177c2ef14850bf63168adb0c550bee522886115fe217a176c79105d90bae4e082ea85f3245c523422185a6088217bc8a903290bd61ad8a4485e71d2c52542f183621462177c80b0f9e20ba176c90d0bfe18b2175c42b096d0ba651f817109ba081a15cc31705710b760b4826885af273416ac1df147d0b4e4aa895703290b46439886d03410b1e50d8a4a8577236c15d42bd920e240c52b42bb91be068215cc30f0325048e090812303310ade1b0836703310ad67678ede8413082469742b1841234b2157c2091a550aae1048d28853f082469341bb8376311214cc1bb188509f60dd8c4084f306ec61f425d837630f20e0c1c1186d096e0e08c3484b307046194257838230c212ac1c1185d071e0e38c188497071c60b4249838e3052123c1c7182509060e38c10847f002c604423d83ce2eca11dc1e7176108e60f38bae8457079c5d6422982662e420eac1d51701089e0ea8b7e83af075c5b9420383ae2dc20e1cb630406070c5aa422584062d42110ca1b0fda262a10fca3b0156105c089421b8722064a108ca4509b60b9c1a9420f8cd619b452b420d9a82350c105c7ef05d22912104cd2300023492103c1db147d07e651d8113005a04620ecca430672013c1a041d397122e2c0e8c5cf148d071e60681a7181d07066158c2d02e705cc51f41bf98362a4460e41bb987206ac61d41b58c022902084cbf917ee2a245e6410597c204145f1400b80162fcc5f08be30282002c0e681e717e604245d18bb3178a002c0f3813317e604245fa8bd917b62f345e08bb1040e2e820a0cbb7150e2ee2084cbe317c22e6453f8b9a8017082408481e7176a07345d381d9172e07545c38141037606fc0e081c7036a002c76e8edb162d002e0058b24836b06d459941c783a22cf20e0c1c7169506fe0e08b5a837706ec5b5414183a62de2084c1e7039a04cc0ea81d717922f2c5db8bb917662e8c5d28b9917362e4c5c08b730212070c0df8b5316aa2d3c5a18141168104265b18b5d16be04240fc420983ce07340998bdd17be2f341028bc517662e94103cb91171229e45c54205979a2edc5428bb88407080c59f81a31681080e0df8b4283f3192451d41e7975206a45d541cd826607645ca413383ce07e40e681c3037e2d945b38b5f16a62d545a78b4302662d020fcc1d716e9079e0ea8b8283b307640eb81d316ed07660ea8b8483af2db40018b6e83ab2dec0d28b7c83a706ec0e68b68837707040dd8b588383071c0e08b48838f07440e38b3a83a307440e98edb1db22c520e9c00b164507460da8b30839b06ec0e18b56837707040dd8b468383071c0e08b38838f071c0e68ed91dae2c4a0e6c00b1641071e0da8b2e838706ec0df8b44837707040dd8b36838307040e18ed71daa2c420e1c00b163d07060da8b2c837f06ec59a81bf03823b4c7688b0c8383002c58d41bf836a2ca20ddc1bb037e3b547698b0e837f002c58e41bb965606d651b8b26801728cc58c400980122b2400541b380122b1c00541b180122b1400541af80122b0c00541ad80122afc005400780122ab40054005800a299c00341ab800a299400341a9800a298c0034003800a298400340018002297c00141a78002297400141a58002296c00141a38002296400141a1947228d45294199946e28cc5284195946a28e45274193946628dc5264189944e002a0c3ca25001506164ee800a83072754005418193a6002a0bfc801000d05f63e3800282f71f0400141798d6a001a0bbc6b3000d05d6357800682df1ab400341678d56001a0acc6a9000d05562f4800682a3178c003414d8b6e000a0a5c5b5000505262d78006828f16b400341438b4e001a0a0c55b000504ce2ac80028263001c2ab8004825b001c2aa80048253001c2a98004823b001c2a880048223001c2a78004821f001c2a68004821b000c2a580008217000c2a48000820f000c2a380008203000c2a2800081ff000c2a1800081fb000c2a0800081df002429e800a81cb002429c800a81bf149400440dd8a460022062c5130011030627d8008817f13dc00440bd89ea002205dc4f1001102e62138008816f109400440b585fe0012059c2fd000902c617d8004815f0be400240a585ee001204ec2f3000902661788004812f0bbc002409585760002045c2b90001022615a8000810f0ac40044085855e0022041c189000902060c3800480ff060c002407d82fa001203dc17b000901e6060800480ef02fc0024075817a0012039c0bb000901c605b800480df02d4002406d81660012034c0b100090186057800480b70214002405381060012028c0810009013e03f8004809301f4002402f80f60012016c075000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x40c31c8a3a820b2ecc5d08bb1178e2f640828bee845308a45e0823f02122f5211dc23f021208ec5ec8bf10016302a213c41918a506fe6338c65084e31540df442783aa309412d82990497106462841d58496109c11c8bf103aa08ec5ed4427980e08e45f58be117c630145fc8a8b17ed08e60ea8bd717aa08140ebc1c3177907560e182291785070e11c8427085e07540eb8425038510be0e98b8e884f10445cf4425884e109451d8b5d0b362d7a213ca45147e2d7c0358b5c884b2d740338b5e884734540038d168643353c0028d50862b35741908d5d062a357a190ca43084635741908d5e884729144088d5e8843108451d8e1b08363862210ce1906a2386a20fce77009239e20a8c1511495107675f81b31d8108f676380091d9108ee1148bc7047a10440e68ba2845308ec20e81d3045110762088ba08833311c52086c31891105651f81ed00b20b52146cccd051a333a208cb99015a2e6a0efcbf717f219e433981a083b736446d28da71b2e36646c58abd1b0101ee51f81db00f6077a204c1a1080f06a40cc440394862434521857d102620ba200ca4b11320c6a1ffc13b03310fee000830d058a0afa1eec3fb07ba18c21fece5b093e39721f3c5f10ae215aa1f2c89f0b8e16fa1d7c63b0c610e1e1c3887514850eae1c4837f033105ae284816b073b01f41b6c0a3033105ae0b5816e86b737a46f588ef148d0d5652589eb160a27ca10dc38f043502761dc809d077d0d263618a408663198c0d042fd948609b4137827303320dec17e8a548647084c10a81928607290c1a081d908e211a405a8302863728144a589f4860701fc0cc43018132066217eca4309760df41a042f9842a0232033c067147d0bde261843108d10b5e246848f03310626522835906ba29cc1a88a3a830f221444681a082ff22f4523416f84de099a03ec25f04ca01f40acc2710331053633a867714ad045e4cf899b133226740d0866f0ce2295a06fce5b1342397206ec8eb11e20682027c23114ee08d2024c4c5149100e62e3862c806f1cc439a8a56806b28fc522834909c60cbc1a981db013201ec0cc403391560bda015ca410d7e1d443bc4025804a292a014c8130329009e753850b1d5100965248a3f004e037c01a8037148600cc02780490072000c00d8029005600940d1834914821e442f9839d07560b5c08b89b7137e037452189bf136e202c4aa87e905f20d2c1eb816f02fd037618f877d0ef20d543d187b10d9a1b3c35f81e505aa0be40ca817301ba135c180834b0b82053433386430c820f5c52b83fd06060bec1b681a0822f290c51f834914820be4180835b148d009e0138025005e037c08d8a3b14f6045a0a8ce9f1d42282c52340df804a00a40248033066229043c88037148617cc1d58a4502b229241ce82d701be0d441a38039034626fc001801b02a20d543d181e502e6061c18f87790d9a1b3c35f81950312053417e86350c820c8a0c4c1a3137e0d443d18187063e26dc18d83e70696199c1eb8a5713e226ac0c4431b834626fc1a887a3030e0c7c52285f3136e0ebc489834d148a244c19183fd0c9606842e0831a875f1e441a882fd0696170432083ae82a3291452085f30f220d440d180110efa0c7c0a8880b12aa1fa4434882105a21f244f3816e830f291440589550fd2061a0b7c16f13150cd652087a70e961df2198c40f147505de3c8877882b30ffc0ac8791148105661f28331006600dc02480350052009401c804f000600ac0d1817702b2290c1ce8a41149217cc16b833704161fa418f877d07ce0cd417e43ff881a29121f3c917148d0b5e51f82d709ce078654a81e0866300cc01b80490072000c014802503460cc43c88a4086630d44521839d148217cc1d583e7069619840d083310fc60c7c3be83550c820b5c17d43e7948217cc5218913123e0f9c18f877d0ef20d543d187b10d7e079416b819502e60ff40d086610b8218d21fec7e3066e0fae4d189a914ad0f9e2f98a4306a2202c4aa87e9066205441aa87a30f62079416b8173030f21a419b898b030e0bfa0a8c66106a218d4207815086630cc452143e5881e28ea1eec5cb148d0d5e1ab8a4487b7320c64c43d9999a09d4667417f948619841eb81a105a21f8c41a817f13290f5e332866706990f3649989008237046c51d43c7918a291a1e2c6bf07771a44344415182a2055432c43b19d1606bc74643af83421f8c20682fa875b1a440ca43ab947e0eac54a81e109c629221d5c32f14910e9e72d8e5d135e26c40d0439d947e05c40f084dd14910e6e3c88a40873336ec6e843759c4a06b471343439d560d0a1adc7910362290c17787d70b96171c1ad436d92d627c40c4c1890d6d0dae0bb8159132105be0b7899486b706540d086bf02e90c0e1a586670cca0d1c1814349948a138c1ab416782ce3ad21a1c1671d650c0e1818348866b28fc1aa81e505aa2a5c0b9835114860cbc273833514821e441a18ad7148d0d0e0d8834b0686055432081a105f605d43f486bf032a171c52343558f6629021a8c93f083229121a6ca19142a295a1a5c7910be618ba1a4c7910be60d1c31781550cca199c0d08a570fc628544d48994868f28643d88a3086070d1c52b83031356264a1a3c337131626ac50c8a5682eb1ba40ba86e686871f8c0bf8337931a2c2c4c841798bde16fa0bbc17902ee)) (q (ReplayFast.packedGroup 6 0x37b46ff441f9b8a377a20ecdc51bb1106e6ce8db2883335c46c343159ae2363214fc29f062910466698ce68813334c67643c5995232f21d8cca919850dfe1bf8c988483090463a438d98b631d2190c24118dd095e62d8c6e8477089c2118d9e844f08341908d88841b08341138257047634e2106c20d1ae5089e1c4822709e633fa1c4c38909e233a21c4c389084a33521c4c389083e32fa1c4c389083a32aa1c4c37f0836326a1bfc25d0832321212ec24104ba31c2120c25504823172175c2eb14910d6e1c4887911020dfc20441a7834e254c3a883c484b7147c1c641c38386096a101c1c317ce080c2088bfe84ab070c12a83b117d105461ad815089eb13d40a845359cb239a2299ce571cd114c672c8e668a5f395c733452d9c76392a295ce3b1c9114a670482b08a4f379c6fd45259bca37ea291cde71bf114866f28df88a3336ec6e945179b2636a228acd951b51144e6ca8daa8a2309f46be420999e60822287ccf5041114366658cde89fb332466f44fb9996338227ccca11969002e0058c908533002c647425b97ce09520e1c25b03862efa12dcbbb17a508f675b823c84973adc75d40cb819631e2112c0cb18ed002e065800b18f507561128c5e819713e4125829904b6032c0ea8c2689f3089463144f7844a318211eceb90479059e756816682a33a6c0a844439d2e110a1adce7506b513d6739835a86a339c41a844219cde0d42158ce1705610abe70a82ae86eb384c1ba84211c3d0dd61ba8e2a88473614190c20d1add09f669f827c84f334f413c42599a76096218acd3704ad083611d8315064234d41068d4486430c846a94315862a3582104cd050411091e681824684573404115429f99fa089a11dc4f3053e108c67d823b1a15108e2118d1889e73394278ccd1084b32ec20fcca7083b325c20dcc81083331b412ec24118b109565fe82028483104420c825d04aa307c5fd824088331064625441197ca0ec65dd8bce83a72d3c0e942b5969a074a11ec2b5047a1074762423d847a3b3215ac2b50762107476143b1847a3b2a1adc35b1d12107c73f435b87623a4a1a8c3511d0e107c73e435187623a42158c2b10842388a158c3751c5d0abe15784211c410abe1ba8e2c85570aac2108e1c85570dd4714427d84fa0aac1068d4c85570c846ad427d862a35a213cc27904fa08346a5427d8642356213cc3151acd096612c8279041a352213cc3211aad096618a8d6484af095c12c820d1a8d09661908d5484af0c546b142098412095c11d8d1284af108c69042478562091c11d8d10848f108c68f422b855e08ac11d8d0e8457108c68e42278556089c11d8d0c844f108c68d4225844a09f40658c2304b1089620c8c4e8407080c13c8257048e3082101c4191899074e115841103a6089c101822508490d0674081cd1d050c061a8841b14750afe0008a430682076418082be837f140c0df414f834e066c0b6814e83cf37a46f5835b03cd13be00088170fd21f22276c1a50b8616fa1f3c1a50b9216fa1f2c1a507c90eee0d285ef07c90d1e0d183e68637069c1dd408d834a02a404642f9834a0be20b7c31b149505360b4816e822f26644cd814d022d00e62fb803882f306940bc400980120d1a275c62f15ae18d2274c77b1481030e0d480c289cf00043e444e5800a202226fc77d1481136e3bc8a4089b3230c52344d5917e291a269c001057d133e00185b2899b06b44a444cb906e290a263c835148513164348a44897b218452244bb834e053a214c1ad085112de0d2808c86730ce45214031834600c20c5c1ab031512ce0d784fc83bb077451f44b1896e2922256c1a70d110ace00382b289570d04521433f867e290a19dc33b1485127e4168a42893320bc52141b3836628ba24bc83314850d761ae8a4486a70d4c522449593e6292a249c9eb149512463bf8a40891727d4525448593e2292a241c9ed1495045608a8a3a8227044c51d4481834a16fa23fc653147510ee32d8a3a8493195451d42398cae28ea0ebc77b148105063bb8a408097012c5218582819709240658c0102122fdc5fc8c030cd22f8c5f38bd103ae2edc0da8bb8819710ec11c8be317c2050411c8be10876032c0eb8bd3177608ac20881d3044e080c2128225169a29b45a74141979a2f440a081d681972edc0658bb888fb29043c8802a88f3292c50e874b06a911d606980d1032511ce39982ba869715f41a5446594760a9c02f811288c310cc0c94119823228ea22aca49157612da212c42516c108e611c8bea82a30544752444382a23a8a21dc23917d9074e0e98b8c882310445ce42fd84e209bc521819905920bf41a0443981560a9c12f442f9062290a213c233152608da1bccd9706d236621accccd0ec6333a19ecde911c237aa156c1f9033108fe5218339014a0cea11dcd090292341a114ccdb19ba33346678cc1155632e2102cd9710ea36620f3c8e714ad078e19e8a42839b13944e68a44838f290c1a08a6b0679019e033859b147507060f18a3e837f27c44498a46829329040a482ad147d05263d98a3a8287290c0a18149105906ee1ac8a448267068c2b541059136225c0ca41039b2e0de46cc400b837e109c0dd81c103aa30a40e3823b0452002c09981cd03ce30245fb8c0b176e08140818bb917f218445c5410397222e940828bb9176e2fe45fb8b991736) (q (ReplayFast.packedGroup 6 0x224c52546538ba612aa0bcc5c702f1046e51d811914e2046a328c3750a5508ce6b68d7480db031c0c785ae80cf019c51f406180c201b4119464f9be208063048e01068104be3c88382806f31f401b8c7e80f331f41008c7e80eb04bc3348a3a80e701cc03c823280e301c403a82328c9b18c4565863288e731f463f85a108e5163e010801f003205642c74625815a1892325cbf917ee04bc2f18a3a8c7301c431c46498aa238f2323ca0f03650e0e0eb8aef09b50dde6cb83771b310dce6cc8d9706e60e0c211ca45040a290a1c3cd97157a36621bbc38706ee2912155c423055518fe72185bc8c7b29040eb84db02922bbc1324029902a00a231cc075046118ae520879f0f12137a314c933121224020a0ca4102822b7424840b381660662313ccc119ad13de72984f683b7076c2e24041808207b60f681b68b5728242d5458f8246163a0acc26f02b1189613880c28c47228c2ef84808b4f12fc2d341bb948a06ec55883568a83286c0b74437886e1502310c5710265187e486857d0c5d0bf617e84c11485187605384b68b73129c0cc89af0b71186e7028e53055e18663008e448c2f138c278461582262a0c08a43bd877e2ac41de4611814a0dc40cc4177948212ec0bb40fd820203f43088a4085fb0bf4521461381560efa197ca45147e0174271835700b60cba17ec33f00860bf2308c78b0976136a302c8f10aa2000e00183cf033116e600181a0845f0a5411745b7869212c214ec29d045d02f605b80bd14a90bb62be82ec8a5302ac08a45119b0229146d08da3040a35b420c43318c0a15e2092c661066101ae092812714a9019e035806714890c165258a1d06090be630386c10b260be227bce630842110a26ac1ab03410f1e52383c709a90dd62db8528855716e42db82aa868316dc1ba429f868213da106c58b053d074e1a0858b03a608346c642598b16096213cc58b04f113e62c58510844b0d0411241d586820752120c1d306820902065c3410195089e1a0858b03a6089a11dc1d30682162c11d8db28643074c1a0832087130d040e9838886ff0d040e9837e84bb0d040e9825c84ab0d040e9825482130d040e9810889eb002c27c42b5856a13d20a8c2b502a10d4615a835088430ad4210452d8b7214b2295c5b90a550abe2db82ae856316dc70582b08c1316e471b46018b7238e22fcc5f70bf60652165c2cb148d17c60c9821b05ca0ee22f7c3d919b510a62e9842914a916463f485908bdb227444f81948bd728ec06481188bd30f2405781988bcf1bb457086e883cb077454f81e486b7365c1ad8d988b5724242d543d1948600f419f43c987920f4452a430d861a0c4c0c945e594961d2c50f84928bc72fe43348bf68bb714240b882608bb329043a58a41066a1e9c57387768bab074c1a0837f18d5174e1b1836514a9174649589008993292426481910961173e0498271046d17360b1804709a206da2e4ca4103ae1244303831e8b8b360c5228da51b4e170e1bc8d8b1ad635d22e0c5b90b6e38f46c18a451aee362c6d38db91b9a37846fa8e05055e38e472285bd1c8238dc1ba8e011be237746e48db70b7f36846d183791ad610622dec2b51caa169429a815108420a660b38443068616d20c4c80b101e065202bc20b0311002e1a082990b7a31a42dd8057001516f6112800a8b77167c62a45b9949238c421a8e328683306c0b28c1c856b0d0452441d383a615fc15a458b8b16291a2dbce0f099638322dacebd0479015e0ea80ca804b015c01280308b670c0449783c285af017416b45b18c0a18240ca45af807600c22d6c6650cce295a2d5c5cd02fd0f1e56b83c680ab009402a80308b53176c0bc42e385c6134a265c91d148d05160a284ca86df0dbc0cc45a7897229522d2ce631cca0cb47268e5084071f3427341ff98fa07fc63f41c398d6095a084c1c30212080a2d1cd751b15168663e872f18fd167e63e81f118fd16766f483d51bd5166e7208e508b3328ec0558112859b291c1658a330599165e6528cac81bb37a406e8dea8b2b058c23745918f9e139a2c7c09f0185162e69882cb1a65161e3ed8968898f1a2c2564145959e131a09fc13f028a0662259c4ad032907f60fe84b28577068415d87e111ad16166f08df48b07018c2a140bb8176295224bccad198110be2178af3092d15e62ee84808ae7245c2be85cd0f3218b22b7c173131515ae2848171087115a643f887d14ad0f761fc866107b9033606680cf0325159e52184c9008e0ce22b2c263152a09921d7c5c7075e05e22b1c14115ce137a2b0c5730265157e13781690a95157608b85510aee13aa2adc0ad015611fa25dc6c10d7e065217cc575026506361c880cd05f1055e0ab818d09750cfe19d8aaf067d156613880a304c5155e2e586610c61151e4a685468aab142c249455383260c8c0a74551933a267c0d044ed8ba213b22a7c34902ed15360a484de8a97099c540826883c328fc0f082d48a930c44067853c8a8f1f4c277446188621182154c2a1055229522a2c7a30f0e13a22a1c03b019e063c018454185ca134a29fc1e903da066217cc0a901220be229ec03d033a00c229dc603090114e61928327032514de4a889530329147e4858a4682fb05ec0be898a85970b2c3ee8a4289e737dc6ee8dbf1b9113c626083090961109671f8e4e855738d470882aa8847) (ReplayFast.packedGroup 6 0x1a4a27bc2a105650d0e30c84f706851c766e48ddc8b7f38f42e286a71b9a37546f085270ca239342df85c10dc237a46f5859d0e3a23c41b74739954e098239ac21302da10e2385c70b1cb91cc623a861c8e5f028c2b2472d84162652395c3db078914b66cb8d990a5a221c52b44d59bd237ac2ce84d48e53106433d841a8e4f35dc6c544d591e21352392c3c50d911c8e6f88d8b0e43377438fcda10dc2372238ecdd51b9e1c5a38dcddd0c9d0db61e183bf05b60db2115cceb045512de04784b68e33290c022836703c51c5e6f0852709e6194438ac6590e2714bc30c87119ca6398c210829885eb29141388159056e0b6c17a470f82722952386c0ab08c9194e3298a4a8a03140452a465387ae16b44fd848a85c30b84269430794860c1c329438987120832089c0d1014e044a385c4a709520662384cdcb1bba36fc31943178142046a063c05f018e0c5a383c481032a1c162c981328c2b02ac30a4703807a00c2380c3791ad51bfe20c841a8dfb290c1fc83388df7157c1ce46f981460f2406146f79b2e15a46cc46638aee198c27542038fbe080a265c27304da290c30084ca8deb049427540718e9201c2379c17304bd01f604e807c8de3242431640718bbe01c2377c35105311bb62e3853b8bba14ea375c59d03320f3e6f483cf1bd516fe6c18a451aee362c2df426984da09a2001cde91bd6167400180dc8b53171c2d446e78fa61fa427346e58a1605ba371c6930a950a1e6668287199d1b5e0d481a08acf13ac2bf828b8516159c31846b79bd20f2c6f5468f934e26b452b468d90f20682017cbf70c9600bc0cc468b9c9a3944345444388860d0a2cbc503140a11a2013c0270b2d18fe013863e8b7b009c2de45c1804e1a342e045d58dae1adc2ea441b8d1a106a0e9c6d70d6e1a3c0e945198d1a14621ccc68d0731090635b824086431adc19043898d6e1b5c1c4437f8d6e1b5c1bf425d8d6e0972084c6b702110f6e36b83da89eb1b5c27a400b8dae002c6508cb682cf009c0b34343804e0d0a370c68d1b6d1b7e36b8c9e8dbb1b5c64e46a78d1a36e22c0c5030905132e25581d9016a0562026c4cb1486013425544cb922e1604316404d89960132329c6010ca5027e04f81148acf132c19c446d807e1a9a05dc46d0176031623480c508d908ee52183f90acd089e36b868d0d6e089c20d86d904750a6601381510531001e0038a548db71b5c35b832107b616ec1bf428385062952204c40904551b666c083871b050a2e3188acd0c690a1e145828703311b5e6498217192917be65c8cc50bdd11c62388a9308d91b5609a81148da70b1423a46cf8c32394a366c81710320652364c41104190136026862c8d8f0f0454083c28d8b32941ec8cad0c4d1b0e55d83f08d7b03241f8415b948a138c1848352829f056c0a746bb948a138c18e83528d730564134425584aa1ade5db81b517711ad63048d8e8b2b130c2ca46b3832602a41dc46b1856e0a042e946af82c208c212ac2550212178c5f145ab859616aa017c02f00a6078a300c3f30c0113561e788eb09a917f62fe85608757365c1d58d988d5b08ac66b8cea8cf7365c33d8d988b5716ac523422b8d1e08aa106c68f0419091e34782468a1f1a3c28742098d1e0822113c68f044d08ee347823a8d570f8c1f483b88c5317d431446a98bea243448044d589aa066216cc2d909a51a9e069805f006116ce18085b300de02ca352ca4908561a8e26184b08d4305c4243406f878601bc1dc469f922e15f431641db9b22076a2daca4b1142124a2cbcdc91bc6149c328852f056a059c2da8343088610847318e530c3219646fa84f306b30cf46ea422999b608a41ac8596886b10d4524469d98fa1ccc63f469b9b2e22046cc468b9cbe398406f8e3d08490dbe72d8e5d13621a2a081cd971b32040c1b7447f829211fa34bc005034101fe03f84708b1f024c2c7431b92a60c6a349c27304da29522abcd97030e3662286c50d1596155a33ac0ab081e0ee2337c66f0cea0e9a347ccf90f3a33da065c0cb18d631ca346cdaf072636b2345ce5b0b723972344c5fb0ac112ce29b84b2828f051c0d046878be628ea342caa704591a0e52184c1058a0ce2240c6030c0e06520f7ca4500ca104c1a9407383de07ac52a40718b8e1202030c07100e6018406141dd9476103c0fc402d805a01440ee41058f9e041427346818be61e0a33fc2010c6737c46f9833d1baa1072300c3f714a914362e586610c6513ee28684fb199a333c6628aab1971162e48288991201055631781550c59005e008801704360b8420683b88a5b365c6cc83791116290a295ca3b0436103c04e82ac86eb0dd429642b1856214b212cc2b10a5508ae1158258844b089464540cb81963232296c6010a590d063008e4684fb0d046f68e0284f309e42c5827d1afd19f613c8d7a8c1309e46bc434186821822157ce07055d00d619780348c2f185c52445cd852a17322c8c80b0b2115162a28a408a7b292c502894b13d913c62788a48862f0c5c29e406d80be01b2198c8a3066119ee43c83ab110213522dcc4a90b7107960f28a3e885f10bc521442d885a0e3c17283fa8ac7158c520466d8e7a1a3c35f84ac867f0cfc5214547912e151a1c6c29f071919ae50d848a8cbf2824242465d943e121232dca051495196670282ae8caf15f42bf83388cab)))) (q (q (ReplayFast.packedGroup 6 0x76c6ea81f70d6231fc39e43e78fe639342f985630a9a1ec43d1852d0a2a0e6400b829101160174032806317c2086c0c98109000202240e18257032a1b141158d7503b61b7c01383810e7e1b246c583c51b060f6c3fc8c7d18fe1b1c0fb85e8811729dc148818d081a1a640f0807b0116064c0668025006205640cc85e901ce028c06140179412140c2f684af00ba018c0c98001058606540ac822d03a20f9c2bc8016895f2824281869903c201ec0458193019a12ba00bc0ad002d022e2f680010112022c0ca835306be1fe402d473d841a0e022e7c243049e08d226cc7910f4912fe34c87c300f6064c257c0250e790f0650d835483e712fc22f84b9148624140c6814f081a0b2c27185551502141c4aa82d30b6212bc1f4832f0b9e018c0c980890586056411a822d049e074404981c10af213640cc83c103e61d222e7c19b040e093c2e747f994361fde2bc89390fda17743fac8b511ad053e109814e849310ec56f82488fe70b9c35047f18126030a3f7c0f304591f9e0c98323029d1ede0c687b703251f86348897312d11f7e525847912ae255424085d88fb3245c2be81b088271e443ec4145948607bc209818902891a063c886808fbb37f4328852f056a059c22184211cc6394c30c86591bea37846df86de8cbb292c3a5865c8a6b1b343144253809e08c40e8869e848b094c122804e85330abc30c8e530a6a398c14c8e6b08410ba63dc819300c60ba23ecc5f909b51f560fb81988fa705243e247d181ce030a3e6c271009d09a61508268836724540d947cb8c1624bc014858a8cbf292c3a0865e8e4308043908df08f930be42c8831e8e2b35d40ed8d910dbe144c6f085190a4e1c523a3c74707890a76342829c8f8f00940cc46a583221a922a0ca4b112615020d9ca0103651f163c885f309d11f0e1658089058a1c423e0c199056e01741af47119486241438847bb854e0ba2351c1910d451ee60ce87ba8f6b0124258471194860d4c1af880d10ea05160a28a428aa705cc10342899b9237846ee8df51be21c42142c289050a0662135c16904d5105e0e185bb0e89053651d8065054e05320cdc417033600d20a9c1530aa5193673584208abb222c52b41178aba045c2e5864c80c3024c0304395872a0e5c1a94627995a189c11541c3871a070c36e40a5812e02941ae408382c2013c041846e8d33025c052835e8c2b09bc3dc44c78d32131a20bc7b506a5053651d84170c2902be0a680ae8f7f1ef41ce40af873a02bc1b6475f8ebe396a3dec05d06ce06ea3ddc19b03251ee60b0804e8f6f018c2a4441380ca104c0f7887506bd1ed60448193033a00d23d9c1590ac91ebe25f84b908be1a4c02747ad8e821e2c3d2459192aa16423d5c4851616120a3d2c4db15be12423d0c5ff09b51e7e525894b08f11e6666b82468ed336fc013476397f22fdc09a8762821b0dcc08647139be20964157871280df04240378be28ec7192c3b1873a8e0b18243b44405826a066211ecddd1aee08f21fac3f5080a1b0a0e6c1cd1491012e02587048f2f369428c47959b7e10723c7c2051ad91e063ed883886330ddc1fe878085c30c641704789948a360410286fe800f37ac1e980068f0b040c0d485568eb3043c06e430b94860c2c3ac4783948a360c1bc87568137026c0c947818e7e1ac211ecd8b0e3d059e0b3823c897b019c25e473b8e762fe23bfc20b0fda19d23bec3250e6214e21e6c60b07991dee6f882ae8ef31c2415747778cfa363a0c3c187093d1dce6c18a451aee0e046c58d6b06f21cfa11dca43062208ea3b7c2a70156103c03e476d817229523b5c10904ad1da66c783079b4a1b7a139c27304da0c1a38bcd6b070119fe20f867e8d631d9c38b46a79bc637d2323c40f0c1b02ac08d450f88ea11921c0c3150e7e0f0c1028d8308310a36306864685071a4c1c0837a84ff1ac413f85d280e317dc038410d999a333c1468282820b204c086810484f3143c13c4209841209e227cc50f09f1092e10484f882cf059c12545198d4e14623b3c6a71b9d1b7e3538dcc844b089436f40cb81961b7a123ccf1048d1b7664486dc8b6320342d845b3925e16ca089c11314751b9e4a686e680df01bc52045fd902a17f217cc80f05f11c263848a468ecb107c6f8468f8ca21702323c9050ba117ae51d806b0bd512de3478e5c831f0c4c0c7409b813612da236c91b0c8d063e0c7846c8ec7128c25081988e171c2c72d475f934e397238ac6511bea1c5204fca3b00ea027a026c04d03c50dee1bd81588ebb00140ac43b187b60ec2370ce410b79001e35b800703cd0f0e6d186e080df17cc3d3806e85c71424173840d05c60c64359405b80b60f0a3adcbf9026a2fda39dcbf70e1f04dc38744118e7628ea106c4110419101e72d8e5d074e12a425384068c2b185451d46bd881e1af2309c40f0c251c4632c820105620d0429787108eb300fc0f1469b8682394a208c72b08211a366b68a43148a360c1bc86fe8b73365c6cc869b0d1914464d885b8870f1b841c385108eaf362c39f45b1926616c42c547559bd237ac3a4c3cb07a629523a3cc7f07b51cde0d58198816733bc123406f8e6e1e3426f405b80de016c0594745990e1b72359c21b0d650d0e157834285c70b9c10d82e30d651d0e1f48dfc8e7f3684370473d82b20664049822c8e770a9c10f437b86f6) (ReplayFast.packedGroup 6 0x85c2068a430f9212e422f845b04a609bc13886930c2206ec1ae805d012e0662016c7df002e085c271808b155e0b243e9802d00ba05642a581c9096100b605b808b1b7e1f7c52580170e8232940a782c50f6e2f3412a829f019632c42718c6b18e6105c2f78cb909ea0f6427e8ce3016609e41bc86c5045619f428a8399042e1f4c2af85f30f22198c2f182c9081a39ac35186170a36147462a819d0f72095c10d80a9010a1f246b68d7503b61b7c05c834501a20b9c72683451b7e338c5258741194a2f3412a829f019632c46358c73082e17bc0598cb90d8a08ac33e87c91ada35d40ed86df09ea0f6427e827906f214541cc87d30be61e4455787530ea2085c74a82cb03fe0f6c1e286c9062a1cfc0168a4b0596116450285410dca07f41e383bd0c7a0f2c349402d9c7a061c169801905ce39341058a4b042e157c3a98e95063e139c27788511bfa00b41da86f3044100b66ea816b05ce39342068e950a161b94282839f02fa38f40b9831904d200b40a1416b84be0ef431e817304da262c4c889e1078e18143a48e3d063103461ce819902b20e7c047808d01860f7c334833f0afe13aa05cc55f06f20f6465c840d1d2a0d7c3e0836706ca0dec047839d02d6101c2a5808d0dca39340dc80d107de38f463e8be11bfa074c05c41878be61e4433181010ae213ac38386610d9a0e9c6fe80268287180421440b98e7e009a042c55f05921ef40dd835305ea0e740cc836506c614141da808f14aa02e40428426816f022c6df87df1496005c3a08ca5029e0b143db8bcd04aa0a7c0658cb109c62abc6358c73082e17bc65c84f507b213f467180b304f20de4362822b0cfa14541cc82170fa617cc3c886630f8a178c16487511d2a226444983930bda27a44f38dfd0ae213ac33086690c8a19045f083470db60f143648d7703b602dc02e81590a96072425840b7874e0b140a781a3032602a46ea82c906f2085c20684e31cd6146c28e80b905f221344288d6d062a1cfc05b82e71c9a02f205bc21706be0ee41b3836506f6142405b40bd932a192435840b98152157c3de835305ea02bc0cc839f011e030a05bc56f0a95029628487f281171f7c65c8a4b002e1d0465284f507b213f410b840d1d2a138c5218d6b029e02946b58a430fbe32e452580170e82329427a83d909fa1d4410b8e9509c62264449889d0bda37f46ea848105f215d46c180b91486292c00b87510bda0be40d1839311261d040a782170fbe1034271818d0a3a064c04482c306a60d74363805d016e0564045845b0f5d02e65e687910bc61f4c12a869f09d6157c73586a3053e22bc67187c518aa032c6df8deb049631ac32281c319622f842f786c506fe02cc11583c50c1235d43648d8f03b60e0420c85130a321b7c6e485211bc237746fa8df10cb2080415883410c7e170415589bd083a05d43c2841a814b1f246c180a51496005c3a0814f042e1f7c20684e3031a02e402e806303260b0c0ac80bd011502e60a784e30d320d4c04480cd0f72064c258802508be116c05c40a5979a1e442f985e30fa6245c2be82550cc61a7c275850d1cd61a8c14f83a719c61f1462a80cb049619140e18cb117c217bc36285d5016608ac1e286091aea1b246c781db0702144c28c814300ba02942be804908be116c0ba818704a5029625881c90a9602940ac41438ece0744521857d122e0b2c10881bb06a639340448143137a1ed471e819d0f72086c04683ef1bfa36fc01341878eba04920a1ca4302ea061a05ec45f08b6013a05cc159009d022e25881cb0392152a00bc7df1972103474a8a4b0596138c26c8ae706921b0435f85b71cd631ac2f680490a361474671853d0f5638f45048a0113f61a8c27884510972117c6528c55148635ac72d83d9029e13d40ea84fd0196092c6588cc519b602cc30481f7031a070430589050ac615343d887a30a5a145400b84d915ce138c1a486c10d7e39ac28d851d0b6e292c2f684510972117c3518c5509e2290c6b587ab1412053c1658049140227ec0fb81c10c1615341f4818d0a0610342aa850503e62554169829114ee16c452a832f0116018c0c9808906ba02f437686c681172a0416584e30d321c440dd819b02b20e7c05c80c2802f1fcc00b8e4d0522022c3aa806700ca018c5f08193021236fc00081c304ae0e642d881950d8a360c276822b1b1e35d46d28d8b0dbe1cfc2918dc91bc637d412c852f056a059c22184211cc6394c30c82af1be2377420f8dd5083624bc50d85790bba106412488b511ae1b240a187e5078a06842d083da83ef290c36086bf0bda2b9c2f989170afa158c331850d0696126401c849f0f6216b425d82d30302220c0bd855503421fcc1b541c19bfa338c52585ed0f5628241ec87df197232940ea80cb1962331466d80b30c1213d427e824b1cb627ec500853d1c7a31ac2068e95031a36fc1f38dfd19c628241ec8ca503aa032c6588cc519b602cc30484f509fa092c6358c7313f6280428185ed0a161554284850512aa0b4c72684810ac615343d887a30a5a14541cc81c105221d5452a81ad006e1d14362822b1aea076c36f80270a461cfc6c58d830fee37543ee41c18a1239341ec8ca503aa032c6588cc519b602cc3048c6b0b9e0704103805d00ca018c5f0819302120b0c0e1825702b21b14116822b03a2024c6ba85790332)) (q (ReplayFast.packedGroup 6 0x32c46628cdb01661824525804901d614b428a8d7503b61464290853d1c7a16046df86df1bc237d412c8e95053a164417f81951cd610bc015880d03fa07da14ec2210ac6052400b81d31b7e338c1ec851b194a3a540b241f79bfa1c520b2ce6b0509025635f802b095a059404a40b79496286c6ea8b0b098235ac0248e9511322274582889f0bda37f425d81f71b7e39ac2568e3d02ca1c5405b844f1cb5093e11087df042e158c63587b10f4605242608d6b19c60f6465c8ca5098631540ea80cb1962331466d80b30c1213d427e824b1496012407582691c9a053c28d8e95002e138c1aa894b12ae255471e8e6b02d610340e980cd0646068c031802500620b4c2f6807b040e0b542bf80b90f561bac12781c304ae27ec362852d045636fc28a8d750732076c36f852304fe37546f08df504b20a142d882ff1bfa10bc38a88531cb6397414dc407134e083c39984ce850b3754271807b0dd60b5428e840d098235ac25c8d83006a362c39f8dc91bba37c415786190b7a3904100827d1bfa10741f4841b06da10641e486c903f61d1a13fc5790fee22dc45c81bb093e221c2ae42698fbe005c1348171029e138c0b5818d03a6029428480cd0326123424785590f8d09a60a78221002e085c10a8563029205ac174422f82c608ba04cca4b112607cc10b87c903760d4c04c83b5076e1eca12dce5b1cba11043e68510844306d42f98a3b00ca10420fece5b0e16114c049809483ef1f6c3f0831a83eb14dc24141f394960b4c1e041d382d606343dc40d3856e034c357407f80fe11a20e5c16108d211ac25185a683831e443d041b98292154a0d9c7a70e961a020cdc21702ed05f618f8482811705640cc80a3011505ae1c782e082a70a4452a40af86c202ba0a6c3990a41051649586cd1201050e4dd846c81a70d841b380d2826b0d94141411f82d20662089c15906e21a4a075c7930365034e142827e815f0b6c1ae409783aa1d146358c72812b1e7414e404f8be61e440ba87910de9005e18e804f002e0254028ca3b00ca10cc23a8410809f138c1658017086a10ac027805101a636fc1648379012e0f6465c8bcd04aa0a7c0658a4b113201846528cb1198a336c484800b09fa17cc3c886630bc6112c71e843f1cb6393422484450866103404a8e9519c611f40598c6b04f231cc20b86c5045619f428a8399096a0fbc1f48e6b015e085c3a985351b061ef46c784d502b2369412982310dbe35b40e885231aea18c43c186691b9203046f18be11bea1b6c12c83c50a5e1b2415a868d02ce107c3198342815f292c23e8909113215541aa854d0ac6286c1d785350f7a02bc191806300620cac0dd40d38be61e445258a4305da187c2e380d108fa00a2068ca430afa242452588990d52126449a89bf136e194a028c09707b232e40278bcd04aa0a7c0658017085637f40698061194a32c46628cdb01a236fc1648379001613f42f185f30f22112c71e843f1cb6393422484450866103404a8e9509c6338c0598c6b04f231cc20b86c5045619f428a839901d635b46ba81db0dbe12d473580270e7e0c5436483c50db62f8403280ab054e11d408f81e100f619a402884eb033215fc31c8031064503ae6df809719722f3412a829f0196005c2158061194a32c46628cdb001613f467180b304f20de45258c6b18e6105c362822b0cfa14541cc8dfd0bc617cc3c8844b1c7a10fc72d8e4d0866025474a89170afa0d2c01c866901822f8436d83c50d9235dc0ed86df1cd6009c3c187c90b2205da069ca4b113e227425d88931baa03446df8379012e32e41ec804f179a095414f80cb001613f42f185f30f22005c2258e3d087e396c2158e4d1d2a338c23e87ad03ae31ac2f68ca518e615c4658841709d617bc3628645016608ac5f082790cfa1b6c28a83c507321b246bb81db1b22034c6df82f91cd616fa069cd6d062a1cfc73586b081a3025c65c83d9009e2f342f98017089638f421f8e5b085639342198095148615cc48b834b0cd203045f08d6b04aa0a7c065800b09fa32946588cc519b613e452185e31d2a338c0598c6b0c1231cc73584170d8a08ac6ba81db1b22144c28c86db078a1b241c087671b7e009a060c40d00ca02ac1538475023d013e00b8449088a10cc206809707b232e404a84351d2a292c16584e3031a1edc0668ce308c21ee45218d6b0346018c2a1802500621a6462a815903aa032c00584fd049602dc0308ca5009e32c410b8cc506aa336c50d80b31baa182404f80b903861b1411580d10c161c442b1820b02920414199851d097e081c03d879d052229dc14d80e7049a066401580c30b620f2406081ba81a3138c20686991ad610cc04a80cd089638f421f8e5b085639342248dfd07e236fc16682cf1cd6096c38a8a431bd21adc26a86eb072e0e54439816903160d7c0fa838a817304245f080ab054e03ac08f40b79132227c44e839309760fc43d6809f81f21fba04bc017086a11e2045c79f0a7a1b9410b856480c3292c3a08a090f5500b60ac80610331005e2068017029a28ec0328411054e044c05581150f2206d4525847d005a053c36940859476027c202402d9476034c27180650d320a9c1658a430d3e245c2be85c70c5e051404f8135011206640a98474802f00b41a4861709c600b428e851b1496005c3a886c10bda1dd42db8ae70e82) (q (ReplayFast.packedGroup 6 0x13ac48b801702d6053c74a84e30fa6075c2af8643001a39340528dfd0d6238f43ed89bd0286179c02783d7000a061405b839c8133292c0188017194a08840128bcd0fbe32e40a783d90f221a7c2be84eb0cc6172c1d382550bc60a7c0b5866901822f8412084170d8a016c3e48d83019632c46628cdb09ea13ec12382790ea61d4410b840d1d2a138c0b78e3d1cd61a8c62a8ce30baa08ac1e2867d0d92363c3b985130b8a1d9c28c80b902de38f43c886630d3e172c1d3840d0fbe292c3e58dfd013102e66ea80b912aa0b4c25d81a303ae0b8c3208e4d0bfa37f435840b982de38f43c884e30916026445c8dfd00521aa40688643098216dc27440b78f7a127a052c0290d510036171800d05d1026674a84e31b7e009c72681710a120294108855905ad016e12a829f019632c46628cdb09ea13ec123827902d619a40608be114961d442f18e951132224c45785ed1bfa37546f58dbf03460be41718d831c9a338c1158c6b0cfa1b6c6c783c50a2617143648e6b07321b7c3b98521051100c63c884e30132292c2718221004a1e442a7803112aa13c40bb805b148500c61aa8a1514321f7c1ec8ca5179a095414f80cb196232e46628cdb09ea13ec6358c73082e1b1412382790062375400b816b029e178c74a869f0afa1ed42e384eb01d619943348667006e14b40608be10db60f14204867d0a2a025429e87ab1c7a22d445c8dbf1bd60e6429087a5097639ac35184f10b22100c62a8d831bfa0e246c7868e8133290c26085b70f49025644e817680b7171c34f40359486130428e8171091211dc26582668063292c50d889306aa1bb44aa8176804b00d4218843301ce00d421a8479086610c40668a4b0132142c206818d08c21ee40d18063004a00c402d821713ce0c7c3e480f90d75016e01a843508f2338c65c8a4b0132286c0c684610b063154031840d086610c406687b9006202e40e186c504560a7c0658cb30bde02cc33e83d9194a13d427e87b71ad6092c01281a31baa285450c850b0856393428d82211d2a138c2b181490f4606e403d820705aa147437580b70a7a1eac2c08e3d140214b46df8e6b00b635d46c8851303b6146450d8dd50dd6148436f8de11bea09642b187a30a1610d4553824d012a396c72e83fd0e1611044d384a501260d3411681ad02a502562978715056a37f40b383e90d56110c04e820b084206640828e630126394c04a86190b620abc6c1872280b70e7401082db0e160d7c38a874300b5039e3db8a42816f10ac72684350726226444e889f0bda0fc46fe84bb063603cc6df8e6b1c7a025438a843d1cb5026601a843508f2338c1ec8ca509ea32e427e842b1c9a10cc21880cd1d2a292c2718355042e1d443a9840d031a1edc23087b91ad6068c03180250062160c12581950bda026405c8c550b2239ac0b7848b1baa0a7c0e186bb1c7a140c0658cb30bde1b1410582db0c2a02cc115810503321bac33e8dfd035236fc12d8714806b005c0a78035148605ac3db4035806a005c27181d308a900d61348e4d0fbe338c1ec8ca509ea32e427e814f0442292c00b84e30982130c6b58c55049607540658cb1198a336c0598609016e00d42858a1b161605ac206818d03a603340c981a300c6009401880b903861b1411580e713ce0c7c3e480f906a5039e00b816b0fbe053c0c98063081a375474a84e30ac605242af839d05aa1bac01082db0e160d7c02d83931cd614f46df83e91c7a07da01ac0b70972053c28d8a4b002e138c01a87510ea605ac206818d03a603340c981a300c60094018831f05a617b42c8848b03760d4c281851d05b61854089802d033229dc14880e70df103e610582db020a05642b280a3075206641f8816101e603e411b4035816e13046b587df19c60f6465c8ca5098631540ea80cb1962331466d80b30c1213d427e824b1496012407582691c9a053c1108e95002e138c2b1835502921e8c3d8894b12ae25546358e3d1cd605ac206818d03a6157c06681930346018c012803105a617b40dc82d50dd615fc05c87ab0386095c4fd86c50a5a09fc1158dbf1baa35d40ed86df1bc237d401a82ff0b6210bc6fe8853109a214438a829b066d00d62af86eb1baa0f6465284f5197213f467184c11ad6092c2618c5503aa032c6588cc519b602cc30485150732148412c84e3040e103428d828506a600d45408243073e024c3e88426816f13046b587df19c60f6465c8ca5098631540ea80cb1962331466d80b30c1213d427e824b1496012407582691c9a053c1108e95002e138c10b8aa70ac605243d187b118d6093c2858a1b161628546ea816b081a074c06683230346018c012803100f606e416a857f01721bac0e182570d8a08ac05b853d1c7a36fc0fe81070216059417f85b11cd610bc6fe8853109a214438a829b132105963ef8cb904d2393410b82210ac61e8c3d88a4b049e142c50d8a15002e05ac19181a300c6074c0a780cd004a00c42618c5518d6103405c825719c6070c362822b0a360f6465284f509fa13046b5824b03aa032c6588cc519b602cc3048aa70292138c03d81b90dd602dc6ea804901d614b428a8d7503b61464290853d1c7a36fc36f8de11bea096474a816485370a6c72d41fd8442158c0a484e3002e074c03d86eb1baa0f6465284f509fa338c2608d6b0496130c62a81d50196) (ReplayFast.packedGroup 6 0x7841d085d3010213fc178405797c20c82027ca4b006a1d44006843508f20f646528025179a095414f80cb196232e46628cdb09ea13ec0148d6d09f2290c1bc801704421e443318ac1013210ac72684330862178c74a84e31132224c4f385ed1bfa36fc6ea857109d6198433480c117c2090420b86c5048e182428a83991cd6338c274822b18d619046ba86db0266076c1e286df0d92378418a85270e7e13cc35886591c7a0ac42a8852f00b621444268994806b003421a847907b232940128bcd04aa0a7c0658cb11972331466d84f509f600a46b684f914860de400b82210f22198c56080990856393474a8a4b09c6153c1aa8c6b143628646398dd5082e1b1412386090a2a00d436086bf0bda39ac29e87ab19c6158c71e8a01045636fc6ba839903b61b7c6f085270062013c0bc85c70c76159a027c7a31cd6292c35f86c10bda393474a84bb0a6a1fa46fe871501ba13540f389a500ba270c0dc8336806b1e443d240318f7a1e0c26a8dc909e637743894029801a10d423c83d9194a00945e68255053e032c6588cb9198a336c2158e4d086610c427a84fb04421e4433185e31d2a292c271869f0afa171c2e584eb074e19a40608be10482105c362824704f200c410b8751009e1b0425d85ed1cd631ac67187cf0b221b6c1158d83078a19f43648d8f0ee6144c2e287670a3200d42858a1b13c2375401489170afa10d43c88a4b089a111c4de81430aa225a412983d70d2a09bc0d08005110602dc04540299c7a1ac46fe802901a202941f4810504061ef402b820b034206ac2d94035949617b42c887cf0b8e245c2be848b006a28046fe802901a20294082893500ae194c1b489b71071013e52580310ea2085c006843508f20f646528025179a095414f80cb196232e46628cdb09ea13ec2f184330f2208842be84eb0cd210c4271869f01822f8412084170d8a091c13c840d0cc6172c1d385c7122e10ac7268e950fa639ac02783d9194a095414f80cb1962331466d84f509f6178c12084170d8a091c13c85cb085610d43c88899160a224c2f688b11bfa36fc17c8d8319c608ac635867d0db6363c1e285130d920e642df844d088e26f42a8896904a61a540d0800502b212d4197404f8f92360c67184e9045631ac321867d0db602946c783c51bfa144c2e286c90a321dcc3b380350a16286c4f080f31baa1ac471e87db137a050c2a88969093e0f5c34a8883034100d674a816f1c7a1da2018c00d086a11e41ec8ca5004a2f3412a829f019632c465c8cc519b613d427d85e308661e44110857d09d619a4218869f01822f8412084170d8a091c13c86650b8e10ac74a8a4b06aa02546358a1b1432285429e87ab0db628041e2852d1b7e102433e8515073200c435f84bb1cd6164467185631b061b243218d8f014a37f42df40318f221e92006cca509ea00945e68255053e032c65884fb04421e4433185e31d2a292c00b84e30fbe32e40a783d9198a336c0b5840d0062085c3a88753009e290c6b68379098213e42db87d303ae338c2af80b318d618246398515082e1b141158d7503b6146404c80350a16286c58589e70a3a37540068e4d01ce13ac330864517c21b6c1e286c9062a1cfc07985351bfa39ac35186170d6206743dc8e3d0d6602a40a185510bce082c12f83d7030603e201ac017044200943c88663009e290c26080990fbe0f646528bcd04aa0a7c0658cb11972331466d84f509f635b427c837909c6338c05986090a2a292c6358c73082e1b141158d7503b614642db81d70f6200c410b87d30abe15143a98751081a05ac0a785e31d2a00d45e68255053e032c6588cc519b613d427d8d6d09f2290c1bc84e319c602cc30485150a3231ac0eb816b0cc6178c44c89e9112617b46fe8dbf1baa00342b886df1c9a13ac6f086610c82191429383a702662f8436d83c50d920c5439f84f30cb20ac4297805b109a214473580bc806b05bc71e8471006a393473586a30c2e31540ce87b904ae086c08982d30ae213ac3228be10db60f1436483150e7e1d9c6df8027030e37f405787bd07de023c0cc41139c9a05bc2388e3d0f22198c04c87df07b232945e68255053e032c6588cb9198a336c27a84fb1ada13e452183790166182428a8d7503b6146452585b70fa6157c2068e950916140c50089fb1b7e1b7c05c8dd5022637f41f083ef011e0c0a089cd7503b61b7c72683790a2a146401387150f0637a46f5859d079e079c47887c10a22270c39640f982e62642079c55f015e1efa073ca430afe195c0f183f7056e04d4397408f811e023205cca4306f235b419e80b90a460f6c1e286c9062a1cfc6e480271bc637f46fa853504b20a6434687648173290c2398037122224a4333862f099a15fc1b481e28133290c20383a707ba076202dca430f7a1a3426a8709083a0aac1008e430d160d0472a85a50ddd013e52580310ea61d4410b840d002e05ac3ef83d9194a00945e68255053e032c6588cb9198a336c0a784f509f608843c886630bc6138c34f857d122e172c27583a70cd203045f08241082e1b14123827900b61f246c18099161639ac3518c5519c6175411583c50cfa1b246c787730a26171428c804f069212ec3da84f10f9e03ac24f849907ae06040bd8883111606841ae82e706d5013e5258a1b1baa1f7c28587910cc61a7c2e583a70afa))))) (q (q (q (ReplayFast.packedGroup 6 0x35b467183d918d6075c005860b0bb232e427e824b049e094c05986091b02363c2898399033a085c71e8e9507de0154520860b148e226449989011cd6205c1658d6d19c6094c05986090ac61e8c3d885d91b7e31ac0dc87910b5604d40bb825b02fe0eec198822b140227ec31d8dd51aea15a431b81db1b1636642bb86d10d961b7c39f84d518aa31fc6f08dc90a46095c1ed8df51bba009c12c8df108320abc20d8619083a013a134c42b08a9099e2b18a410f220ebc0bb425f91322904305857f007a242423e8791007214d2045c2171296022c523425b81321b142ec8cb884a731ac0eb8099196617bc2ec424f821209545f080c71799093644c853c814b0b1405241c38a1217c202fca3f033a017c0e14249860224cc36142478fb2290a11cc503148e2264093405380a602d41ff82388487168436b8034847302fc3b641dd9496227400b40a79476029c0ee406d864e01b211bc4d709c229520afc1e902be06da11ac0ab0d71089605685e104c504ce2c4813284232284495881904220894480417d82fa0d6a114c311149108964848a4684431ce412f421f842e124a108c60f1481081e48b857d137a1e02101c66f00c907fe03a80c2828f13ac0aa814683fb0a0407341f78e821e342a64009938e002203bc93300ed07d644f83ae801324f400441ef8c6a15fa0f3c80f0ac107862f985cb122e19842be87910c6d06fe0df8a4a83b30c041a782fa83af089463e80cb03aa31545508c7e810b19a404241d3912a0a320e3c4131481070e3dd8a3e8383137435241bb8d4629220dcc1c1148106be3e28a40835b27d452540b7816e2922075c9bf01d5053e219814e8343092451d4187870629020a1c79b028506163d28a40830722742c84071912a01c20c0c66b1495007600e8019006905f6011801f006905ee0a487a704bd05e63868a3a82df183451d416b94760a9c0b2ca3b015607720adc7171485054e26081d8806300c452541358b8e05da095c17d1495049e3d58a4a82430b0416c41139cbe3a54377410590e6133a07cc149054e172451d40f384de07a40c540e7854a04ac159408b940a022a069ca3b024e102c08c40d19be60802060c26f04d501360e3804c817b09bc138828306fa0e140cc40b9839e1152019c2d3032a00cc27740b789c60c2426440af851e08d2052c16305ed01de406858a80d301dc03483be81330a7c51f8c6b18e6105a04accad0bde331c114408f89fe1652045ca4b1132120a003c0071bd1021e47485ac8103063402b407b9476048418b4065896e396a031c9390bae235a02ec9170071016e26e82ea80af11843f340519ad61e22027c27d0dc100d663e8c7f147e07fc3ea40318e96124a014ca4b143616d2013cca519720f64392400d863a292c00687410f16018444e889f0976136c525800d00c2227c44e84bb0e821e2c0da87ad092228ec0a48065043d00961da839c802f292c50281f4801b003451d8065002e00940b58411029e11d2012c43100a100361108ca509ea3a54525801709c600945e687910bc60954331829f019632c427d800d086a10c42158433158211e47268cb907b2331466d8029148635b404c837909f200d410b87510ea6103402783490d821dc425d85ed1cd631ac28d851d19c631cc05984170c121b1428a822b1aea076c28c80270a16286c6ea805b0a6a37f40188065054e030403d866901ce13aa018cbe10db60f1436483150e7e1ac471e81430dce214c42782390ab60f5c2b281af04e5009e23c83d9194a2f3412a829f019632c465c8cc519b613d427d8d6d09f2290c1bc80b30c1214546358c73082e1b141158d7503b614643c88663013239342f18e9502de122c71e8dbf0dbe00c429a87e91bfa009c39f83150d920f1436d8be100ca0a9c06082070cd205cc2b3898b1172214427340318a0610343318099148602bc3de878302b213540138dc90a4637f46f1890907c200c425586571baa13ac316892f0fd619a40e888b511ae034c0568625074a1592027c40d149600d43a98751042e003421a847907b232940128bcd04aa0a7c0658cb11972331466d84f509f600a46b684f914860de400b82210f22198c56080990856393421984310bc63a5427187d30abe013c02b850b1436286450a851d01e6039c6ea853509d637f4334866701822f84735824119c6105c0598c6b0d8a182436d822b0a2a0f146ba86c903b60c5428c873f0ece1ac46f08e3d0a4e13cc0a18659006e0ac429782b502ce110c2108e631ca60d041008709044e315438c808b05b60d8418586b280af013c006843508f200d410b802514961f4c2af87530ea20f646528bcd04aa0a7c0658cb11972331466d84f509f600a46b684f914860de400b82210f22198c56080990856393421984310bc63a54271816f091638f450089fb1b7e39ac67184e9016631ac3d8860918e6145420b83990d8a08ac6ba81db0dbe015c29a8dfd004e1cfc18a86c9078a1b6c5f080650182191427584b50a3614742bf80e705aa078c28280870ba5015e6b683d9194a2f3412a829f019632c465c8cc519b602cc3048c73082e1b141158d7503b61b7c27a84fb09f2290c1bc85150732103433185e30f7a03cc3c184d51b92148c6f180311baa0ed405c81ef00ad016e27180af0f7a03cc0ac8a95054215942ac80a903321184031815b06ae) (ReplayFast.packedGroup 6 0xb3e74a844285430b3c525429380220d820b6c16d149109de2fd831c821704040854115822a0d7a09dc1eb05260a8409d827686bb17e41b3424184821d12195c3990a4507de5218d6b03ed07be6ba81ef1b910c0630587a70ac503ee6c08a451ada03ec52142038602372207dc32b0b4203ea032c2030ce201921a1c8990c510c76360862085bf10ac28482df091a0c7219fc1c5036d0c266b58a43148a3604102870485ef0c2436441f79aea07ba0b6c4c1043d03f615382f680c3291c03085f302d9018651d8a4b14121d0407e833f03ee02ac0b685f700c105b6525874101fa0d0a030c06105a619b40b6835c86cf065425d86208633168434e831886cb375427982d91bc10bfe6ea85251bc236fc05042d985aa0bfc16c436397f219e45fb4361947602ac207850e86bf3604522877706a507de153868703ed0d760b98220853335dc6c5829884eb333c13a8ccc862f008c01081028263043c0888316825b04b4098831686af006400d810286a70c1c3c780a0869f292426e842b04850c6634b803484030c64100434d847e14fa1a4c3f500e50c2e62a85a106150cfe19f82ce84ef09dc15943459476103c1a2434785223722174cc7305d10796033817303c90d1651d82a70b310cee39f82d882fb17fc0be430182061cfa08ac777067502866ba830080eb28ec050807502290c061518300868711f4030ca4b0bda018219fc89f00c10b3e1698478852f033c02a4227852e08da0bec8a1059d03ee13486c91ada290c37f817d044d03d607a80fb084d083665c83d90419019633783a70cee019219dc3070b860b6a199c3d90c4d056e14c815a86630cf46ea8ddc865f192c01a4041852a058c261819100810cae12b872b0d92360452286ff0512089a167c90d059d0c566bb8314811b0854046431d89ba1a820cfc19f147d0c666ea8708862f155c2dc8a4306f22912081c1030756108a16bc79705fe0b5a187c5f30a9d0c2e3b5872a861307b43954301860e0b6c17fc6d91b1509ee2bc81f284cb028c282827b04c90bf617e80bd14850bee27f8500816b02d423342f7815615ac55385da84ab095436e8c6b04ad0bd6635876a85e31b2401a872a85db0ec41ec86ac85d728ec5f085e306410ba63a285bb02110b9e39585bb04d10b8e51d82a70a510b864de858681cf0a3c07342dd99720f6466087988213042436e8c6b0ed5082627a82088483026412042db9b4e1b7a16ccda70ecd0b5e6d3851885ab36943b3425f8cfa097a151c67d1b210a7e304825e83af075c65840cb819632c2005c0cb001509a62ea83c484ab09541c6424d84aa0a7a084c1090719026e23a809a83a720340e940fd81fa29020d8c4c10361090e1518a48843f09a452441dd864a090a085c10b03b9084e1268a4a80270e440094015913e00520abc21302ad076621a821e839b07340ec41c183822922167c80d0ba103f62fd80fc850317cc5f1420989f60a04104406f80de075c635406f801601bc65884fb19c6092a04cc109053d01be6528ce304960b3c16a806f013108ae65c83d904550b5665c800b07b213f2167c00b196613ea166c4d102bd0b0e0eb8ca5001632c427d42c18a0606b215ec94b02d90ae60da817680a3014452142b7839a0a8c51f42af858a0afa0d8ca43009215f40d840b1816211a2152c1490ac501de30580768547130c0c88454853b292c52085f30bb10a6e2be815485331e0c1c3873e84d31374134409b8436026a08dca3b014201a408d42918e7e0f0c36c8418851b29040068a3e802b1d3c2d44013802a004c39841338ada04ca097ca410bfe04ba145c2d314950a265fc8bf70c9619cc33d42859476103c08c42839496224c32f4089811219d2140c095016509fe2ff86f084e7142c249426b88ba118c37e406391be018a133c4350a1606b212fc5130a2a1b646c7425784aa095a12dc64b0eb61cdc0ef425398e61d12127c30f09a5090e52183f90d0508ee15185ea82a7054c521422b998a336a0f7ca451b0208143ab41b3897606ca0f6c69d0485076e40c812a82db142c24a415782da055a0dcc50b132905fe13782dc8117140c09340599476016436a404f83de0a2a022c2c305b100de02281ec804f0f845238899042a084c520860b042e009c0c9800103b6290c04584c10426085415c802703260b142308a3f1482291c0068a451b0236fc11d851b18aa00dc52184c10426085415c802703260b1425584611482182c51f8a47001a291449982170ac61e8c3d8889911ea241c02789fb0ad20af44e184c50416086c1fd404f842e049a01bc51d07c60fa41fd820b1482182c44c8933120239ac40c84ab08e235b467183d918d6075c00585d9197213f412582170ac61e8c3d88e3d154e049c11c806108f628044fd8597060632947268569043a05840d4859d19623664662851719b60e6405986091b1e369436f8523006e028c45a83d50186014c282817f077d00de6cc812713f6280452080610ac61e8c3d88e9519c600dc1d380650ebe013a01bc1b90bb232e43628097006e199c26641b9845635d46c5873f1b92378c6fa82590a5e0ad40b384430842398c7298619055e37c46ee8dd503e6286c0dc41db9212099a0dcc5dd11ad05fe19881f2809f083c2664027948e2424521808b0982084c10a82b9148e28fc520800d148a097c19c833b1b7e)) (q (ReplayFast.packedGroup 6 0x13c2bf8657027204dc0f183f706fa2952017ca49147e053c149801300ea03045238d6d179a093465283970196315412a809509f2338c059829f1b7e0e6451f8dd5148239ac726800d023e32e413a80a1074235d46c08d8b02a637241c08dfd11321ad41b28e3d05fe096413e814f07b2146c28e831109822f8c10d80bf042e0c8c162804518d6022c03f802e803b37545e68a3f0742004c65c82751aea362c0a98dc91bba38f41268ca50196095404a80b3072e13e414f839905fe1ad41b2825907b239345f18a3b0cb21b3c1b5853304ba09a400e86c9021e04c437f841d040239042d28e5102a2044c0b3836f059e1674155402f805e03ea05fc21b147602ac153855f015211c451d82a7081e1e442ff83ef07c205bc0b2865709561dbc27580bf028d054e5f1873f02b60c5c144825d010d051e282870e823f29043c8874b08f225544ab85f902ee137c3b083e4818301d45208a3f0742004c01cca4700e2053c51d82a714360c442608791081e02ac149821b0072030410b8aa7064606fc1aa8001058a093c02289570bf204d4234807f0746013c10e805903fe0662060c14f0526086c51d80ab081e146c28e82a7062213042af80a908e200941a281f907e20fcc06084d7039e1b8a060c4550392152c11a849b0d250096188847507be093c0228153004902a651d840f058a0b2423a809b055900e6449831109821e442ff890907c200ac0a281a50072015c162865680e3224c50d80710e960d54182895512ae1b040e3407580ea0e845208a4703060302042c085015208540bd411b83060302047c763011e1cea03ac075149102763a988a7092501d651f83a114821e442be8a3b081e291c02e818309760a9c0a78075036a17ec18f82a105a607cc055816b02f20e4410d811b013a047c1104075830e01d2043cca519720f640ba404988ca015a009ca4b074229040098a47010d004e5248a4b002628fc1a78a431482291c51f857d122e1e4401c8a3b002603f43a5818b148228fc0098a3b01fa0e845218a470afa245c3c8803900920bbc25d81470bf60a820c5c21f0a9e17ec150417d98aa2f3418581de82eb0b5436440878012290c0c189170afa1e4417c81e101d60d2c01c831f05a6065433386650976131c16881250fc61f5c1f5824709ca26dc04341058b1a0412009c0131496290452183a1148e060c060c5f30f220be434f831f026902160cf81ae80d328ec15380ab0526030429540139496004c524406782c607a40c54013947e053c51d82a714860e845238183148235ac5e6824d194a032c2be8791001a01746c08ce302ea32e411580b30d6a004c1d08a43040a28fc520800d1b022f341268ca5072e35ac671824b0a2e1e5c2be879100ba0f640c189171c9a05f419e8dfd18d60b646568cc10d5a07dc11982b9148212ec73587911c7a0a6c0bb802b063e062409983a706fe36fc6e44013881e02ac149821b00d2053c149821b1476103c520857d0f220174153869f033613ac0bb802b03a2157c18f81890efa004c13b805708c2019c022808505c501a60da85fb02de0c7c169839100d2079e11081690a5501d60a78293043628ec055840f148215f43c8805d09760a9c34f819b09d607442af80590efa004c02b8461008a066403a813500ce079c18f42b98bf606c618f81f282eb290c2be879100ba060c3a582a10572203c13b80670689051e48b8049036205d437487d7028d07f60f5828f03f90eae52487b902d90d0608a834087532f3412682d918d50e960f6820c870b0a3452443819c7a0d843288ddd07020d9c32c8384815f09b405743519bba0d5c38f4275994a2f8c0848cad198209d435642ab85560d421d0ca41147e2914524800d148d062e254818a86c70d8c19043978196002a1c2c6cf1cb6397429984a913620ad4001838502cd0d066ba85851b16196439f871d0681041e083874d06090dae1b1875b06d50d06291864f0ca20d02175cbcd05d50bc6652859d079e09d4178427d9baa37246ee8e4d1c7a1de420e86cf0a660ad40b382cf0842398c2d28e5b1cba390425489b1000609f20a2c5ff1212051214cc2991b910e5621681928723142c1aa401d9c9a38f465286590d9e0dac299801d06ae083437f841d01a239042d28e5102a2044c0b38e5b1cba0b3c4d8835101ba0aaa1b5ce4d1c7a1b3c26a84070c9e398c7208e3d1c9a101c1b5438d913214d21bdc53706a9062e137818a868339041a0437194861f6c4de824686db0c84106434186da0d041bd41df83be09a2155c2ab06e10e161c282ce821b1cfc0ad810d0d910e2e32780d10b3a1ca420e436b9ca2044e1b58112861336fc184407b9476103c03d432f8ad212f214cc29903ed080e32c8585063a16741018ddc85b30e2c12a42d58e560cbc173423385aa08cc16c42d78f2e0b5c119c20504650dfe29186a704b20dfa1bdc2b506f50e2e2dd825287133774098871e848304242dd8240870f14cc1b5832d1c990e1632784211c8216921b4ce4106d10e0e6c08a450a2e1e3c14f41ef948635ac0f7438186c23774328831d06ff14bc32c82b50d9e0dee0b38e6308420b3a13ecdf104f90de663986dc86e310947304341868214c21b6c3411ca90dae30c853086d3186472a43679bc637da1b0cde10a490c766f08df68017002c27d42b59d2a0ad20a8ce9502a1) (q (ReplayFast.packedGroup 6 0x36046fe8dd5023635b42d1820319c60f6465c8a41147e01846528bcd18d6039c24b86ad1b02292c523811b1ada168c0178013054e02ac502810f1baa0934065822b072e02cc13c825f1b7e0d7c05780fd1c9a37f403e837501fe013401b8c5504ae0bc40898720806f29240a7807d09820a9c28e8dfd1baa063c0b1821b00ca29240c8807d1bd237ac35b84d507a600dc20a828f044d01963278ddd0e3e0dcc1bb810303fa146c52a83c900fd013e5208a3f148e29240068dd5179a09345208a3f00c23294065822b072e338c059827907b232e463580e7092e1ab412f8dbf009e1b2405e8353015e28ec5238dfd149601f40838ddd06ce1964158811b1ada013407f80651c99046e08d8a408153028405786510a5e02dc0b382cf017e02a4367412d8e3e044e18b812d02260bda0a2ca4b12962264502854703b60d0a07fc69b0a6602dc07f8166827302fc16740ff859e037e05f80c101be166a026cdbf020e377407f402b8bea00ac02641378cb204d636780be8253161418e82f10479037e06f8e3c823f0d6c3904113862e0d5c143410f82d205fc1108217057903fe6df80fe815319642c2831d05e202a2086c78f0b45040618a834681ff040409480fe820f360414c41019b7e291c327875901ff36041c58a4481f70cb4726859a81530c541a38ddc814f029c3c780a881e7292c07f810681cf093416c8a3e818b28fc04c82e88183399432640bf9cc6193205ecd77054502de73582b4816b1e5c1b040af87320d82054c2911b95029e39f8dca814b06c4525409d8c8e28ea033c16900cd026e1808a408107020c009400f801e0a4a047c2790705023605982090705021e366835c800b2f3462a825719723294002407d948201f40308a3e810b28ec149840f0156070a03fc5050c250096520802480fb292403e8a3f14822914523800c809f31ac51f8a3b0bc6013a03ec013148e0dc2038ca4b00e2124a010c169004101d65258a1b1296281444981ac80e32c242424069897606540c48688804b018451f402182ba03ca00ec0190042156454a86fa8027004c52540058d92021c002817c802728fc00e8013004a2904032c509085a05c4524816d010a0eaa027cbcd17c20bac173402f8be61e4433140259492146c28e8a3f148e00741c28d8100ea35b401783d900d2004c5208ce3197232941d48cad19821ab46ba8d8b179a09341cb80cb045613e4059829f0d6a0e8416b87910be600ac0268dfd18d6198c0a78311098239ac7268e3d1b7e0284032873f009e365c1b9835705d602f420384d5054e063c20785230436194429782b502ce0b3c2108e630d9e19642c28dd50fda286c44980630cf6007c0388475014a0b1421881bf042e0092038c6c3065201c421881d9013501c60b181bb018a02ec03980e680d339ac03a8d6d179a09346528397019600bc11584f907b232e45238e4d003a0e8462a838504aa360465682dd19820a7c35a8a4119c617cc3c886ad18d600ac6ba82d704ae362c0278233009a37f4032404d921201341c640658cc601946df8dc880cb38f41c08dd50fda286c449833d00c60e9c1bf404f994a1cfc0ad8317025a0e92026ca410be61d4c0fa84de805f0074523801514820a8408081b2803b0074017842b149100e60b98220803b01d46b68bcd049a32941cb80cb007208ac27c8a3f0742004c520801d005e291c726804d147602ac153843502c6224c50d82c103b2157c057804e809b375451d80ab031e0a9c3c8843509a2058c6b68e3d149239ac1888431086600342308ce30646026c23a821b1b02029c0468dbf0166157c03481030a2e1ad4385819903a21bac054850b07320c1c290858504b214bc15a8167059e108473186cf0cb237f42ff8899009a0b0405a404f943628ec0c7889303b210d4160840f09a2058c5248431086611841aa809d013611d410d80a9014e1d440cc8467028a128424d86c30a3a180201cca41005e291c21a8478805f007451f834f147e007400980b71b0201d46b68ca5179a2f8c51d8a491482291c28d824309ae13840478241195a00e465c8cc119c60f643568d751b1609340658095016636fc0508157072e092c14f8399062239ac726802f1baa063c268804f1972338c5f18ca5179a0434173832118d5013e6e483811bfa02fc10b8323014a22640454039947e004c1d08a41003a291c3a5847912aa255c2fc862b1b7e2f341268ca5072e01d46b68ce30496032c5f18a3b1492146c12184d709c2023c120809501660a7c1cc8cad016e3604735802f1baa167c71e879102ee071c2b1813518d6227c36887a90c5a18d4190812704fe246c459806505da27ec6fe86f71bd60d02017c01300ea28fc1d08a410072292200eca41147e0074009842d147603f43a5816d0756291c2a781a50bf60a8200eca49005e10d46718a410f22315451d80751ada004c51f84c1062210c42198475003a00bc00984351c9a01d46b68bcd049a32941cb80cb18aa095404a84f919c602cc14f8a41074228fc71e8a1b013a291c0068893067a01c41aa8d8103b232e43a886b504ea05146ba82d71b16054c1198dfd14760a9c219843108ea0a4c0b28dbf013637243858e6b06fd00762078a47001a11e46c082a7052605bc0b280ab08c2086c191809b00fa18746df855f0332141c28281d1003a02a46fe85ff0de2) (ReplayFast.packedGroup 6 0x3541f8402b94860be2013c0a3027e030a00dc2c7001a291432a87ed00c624e40d5808300c200345228655003601dc07d81330c2a140c0298112803701840a7816904de008c0068a450b1a24e432a82c70036010c013800d148a163408e89390caa0b1c0d5821703b2055c09281a0804f185428181bf058200ac32e805901a6098c01384810ab5020e15d8083015a085c0df4083858e1fb432a8063127206ac03082bb0c2a085c0414031806203cc08b80d3090102b60b4826f00560892041c1d902ad00ae5238061001a29140aa84c102c2195428581530106291c030800d148a053c32a850b042e0bcc04d80590c2a140c160811301a600ac09486c1015a05fc3c880f88253010c51d89390902164c23f855e8107124c24281bf02ae04a404182c50646068c063828b1476180c2bc89390fe9055e260806102c219542498485037e04a404182c50646068c063828b0bba28ea0aac65500c210d413385030c2a085c13941538fda2914006415182122f8c00aca410f4e005425d81ae82930b3c0b3414798d628fc03082c2828b31ac51f8061194a075a077c0ef1495050e1bd8a4a814b02945254139943a292a015c02b1495005600a8a4a80ef01dc52540098012292a099c211149503e607c8a4a81d703ac525412f8306292a094c5971495049e2598a4a82470c6c525411b8bda292a08bc5d91495040619a8a4a81ff0cdc52540e5942a292a069c955149502e644f8a4a81371d4c525407b913a292a038c94b149501a64ab8a4a80b31d44525405394961d4c44f81268097107c33f802f0ef603fc1b48e4d070e0cb40344045851a2922021c31107f2031c019c21b0d79009e0a486fb147d001600280750025004603883ed0022085c0138a3b054e157c014c00f031a118404d40279482292c00887510ea61b345238899079a147c03b8a4307da040426080271482292c00887510ea61b345238899079a147c03b8a4307da068c01e8339059600ca013c08100021a0c18f84bb00950046525806100e2290408082a5031a0fb452388990426049c281814f0022146c038851d149610d401381610abe09bc0b4811b1476032420780ab00b2098407285050b4e17ac24e846e804f01c40a7851b1496290428e818d07da026c03b8a43004e0fe426082fd07d2152c02280290d060fec1628043060612ac238839d0126028c1328053022d00a626080570f7202e42a4401186aa0e44014807b00ee046c521861501a6130408f801100aa03740cc411f948613041fc814f031a086c0408461055d01ee51d800f019202ac03d81e68237290403b8026822f0e7c0614045808a037204dc14f001e022410d80450101022651d80c902460272038ca4b011229043a58a1d00e222a445584bb025d022652580610202146c0a783ed031a1474520874b054a026c51d800f0192103c055821b00ae118404e805901ca045c0228123047205840e582450111045e0808a4b14821d2c50e88a11256179432e8a470fda00ac2ef87f50c45044e52582d30301043618f8a4a820b0e3c02241018bfe290207ec2710126039a077c1d304220292072c0ef01ca08ea052c1830149033e0cb80cf0b5d0156067805481f7009c52540b18986058c0588594816b290c52282051b0235ac6ea86b5061202d2073c427045a140c10b848481bb290c1fc8193061a00f411f40d38a16287400e40319496287401840d1860e0b6c36c810c811b025404640c18f2a034205ec325086d0156193819d00a9004e05e801280c3018452040bd948e00145208a4b14360a0a043c0bf01f60302034c0b700d101fe5208061147d01a609c816680bb168c6ea805c80cb1c9c08087010e3d00e601c8658806b083c01a405d8072044402640598156034a027c003023d01366ea8dbf148e161418e835109a900e66df80a10b4600de6df8a470b0a0c741c480dc806b15ec082402f8d4e0cc41b3402b84220b4a002ca49148e00145228a3f14820032012cdbf025100165208025002600143cf8a46800b291c51f802f01fa292c52080050bfe11f43c88025002600ac48488990802084c2a38143001e1b9450c82170ea61cd421c8117010e1b3410d817312021dfc42d8336805f29040028025002628ec0a28a46800b291c0028a41149628fc03080130e9628744a58354800b00bc0558a3f054e290452580050ea201840098a47140a0af401c81a6805f290451d85f3000a292c23e4005948e28fc5208a49001a36fc67183d91972290451f8061194a2f3463580e7092e1ab412680cb045602cc1af804f148e37f46ea802f17c6001432c8585063a37a46f5859d079e3774475825b006a0db40834005947e013c5258a4100c2004c017800f17c60a9c0558a47140a043c6ea8bcd049a3294065822b072e338c059827907b232e463580e7092e1ab412f8dbf06be02bc07e8e4d1bfa292403e837501fe053c10d80591ada01340028a3f0b3e360467183d9197229040308ca5179a31ac07384970d5a36fc5238dfd1baa01f42d1804d006e0d8c106405994821e440558a3f01fa103c1538a4b00c2004c4a58917030615f402e85f9033605542758189097606540348059040e04cc423883d0ede15440dc402f947e29040308013054e02ac5258a47140a043c6df8ce307b232e46528bcd18d6039c24b86ad049a032c11580b306be)))) (q (q (ReplayFast.packedGroup 6 0x2f8406280950166023451d83111ada38f40e08dbf1c9a0a7408e804e805736fc00f804f1c9a009e02a819d043d007e14e80a88033292400c8a3e80371fc40024019948e1954163801b003239340a7801f148605b40ce80548033291c16386550032006c00fc045148202fc523812f004e043449c82c70fda195409a80a5090a22d403a401b801a001403f814f031a14e451d8029001e032413781610066027407680e301cd00660068005148e290400f819d1486130418883f9029e0634021821b0102118400c8a3b058a006c15f401f81de011406f8005001a291c05f80cf015e35b42d18a4300ae31540ea80cb058e1fb40a78dbf19c60cf432a8e3d0032007c002800d017e291c06f80cf015e35b42d18a4300de0c4402b8c55058e1fb40a78dbf067a195471e802b02c2040c28b871f0052010c0318be106de026408a804c80572904002807f148e146c521831107f2130428e82fd005a0b1c0a786550056024c0178a41148e1e7416386550a060b0411182190cba014c21a80d30976115407c81bd0a9500be017800500fe290c260831107f2146c21a845508d214740e282c505fa1c0c1918230805f0174118402b80fe0014521831107f2146c073851d05f9007e63e8097012a02340598115014219440218a3b00c619ec1b7871f01590066523800d01be033c002807f008a290400f8019015e35b42d18a4300de0c4402b8c55029e36fc19e86551c7a00a40218be10062026465c825f022a0284328804b0262101c0618659005e00aa025ca47019e037c0778be1035236fc671833d1c7a1c7c017804b0cb21bfc06183a70d3a01f202bca4700fe00141638655052a058c261819101b200145238a41017e064426182c70a36195402b84ff058204dc03484351476115406484e100d6027202bc0451482291c03f8005001a004c0c884c302c60a540a780fb0182074404880570a7202c429f8159026a06dc04f8a3b007600ca06cca4307f20c442e6804701fa0d32057c0ef147e053c28d8ce301b2047403c8c6b001a290405f8a4700fe00140c6814f0a7203145f18be1008601b4521803300d203dc07d407981de00345208a47000a338c08e851d18aa02a404b8be118d631f463f8079008607ec5218125015d036651f8005031a053c29c80651482291c32a803080cb28ec00782a700c902de1158144815b14bc05640a981de31540848ce30239009607780bf01be01fc0678dbf148e32e408e80a9022a35b402082050ca2009405b405d842e0d52027c04501be02fc0678dd5022a047c2d1804100ba396c72e86510cb226c4254804f01b1026607780990196042404a8ce3016503be652807e81bf01146c040bf948a0112056c0bf0159022e09d800480f700141fe81250e150196006800514760324055803301e20a12022c045148d012652082f3009202e403d84bb028101860b8850905ca01942288486809300340028a4114920bcc0a78abb0ac600c40da8a3b0092003c01980ed013901260028a4114920bcc0188563157606d40248161005101260028a4114920bcc030808b0062037c002800d1482292409c8061006228ec1538215154e09440738049081e28ea024c1190092038c1c783f081bf185401440cf9bfa00360068a4080ab00140c68394809b0284067403780aa0012008c04d022200da006ca3f14920044522800d148d004600280111491015602a808080573604671802b0ed631aa03ec2f5041900160028a4680573294096802a807f043c525403b807600fc03e40bf817e00bc30d40d98d3614cc06f80ac819f033c017c02f148d031e38d8086814f047408f409b8fae091a049c0cd01b2077203ac14b11ad015e0168a43000a02441638a49086a11840d1800d148a04bc0868354805b00140488a7703a219541638a4900ae10d4219843108c20b041aa8005149201d40638a3b00361ee400684c100c2085c09a802c80af292400284c100c2024453b865501de04cc0498217013604340898001029e015c28187b90c2a00b2049c13303a219540f980a7000a292403a8093058e06fc26080ef07f20c441818091058a031c02b40a78a7628ea016c0dd014e00b2099ca49000a00345228027026628ec0a7804281df0014524800d148a074409a8a3b01de053c0214135948a04bc32a8135004e043413d4137858e1954160843508aa292426b8a3e80d30b1c32a82c10a0601a4097802700a6065209ac2f90c060292043ce3d06d20e1c04380ac825337543758584824b0f242c741218cb6014a050c0a1065502be62a81d5018a094c0578be281f7058c14a8685045d030604980fa806f375401b40af83c20c62053c313052d010605783590655004e020801280a337545228051014e3774060411f9baa36041af805d015e033a08eccb90665045e140876a81f709c411640f384da13da067c651016d030e29780c2816f14bc05b40c3826a02b205ec33b01a2168c6e0800d1b0102de09b80ad816e0522041c2bd149501de19380ce80cb0e3c05e402b80ca041a013ca3f0056292409981a312721fb403a80050caa0b1c1fc822900360be40a7807700ea001447082f91492006c49c85930452181c09981a3029e0fe428d818d0a3a2344040821b023e00cc23082fd08760484049802680ef235c0c68081023e086c23081dd07f6024c1d183b30c4a) (ReplayFast.packedGroup 5 0x393426e8085002a115417c810d061d006e00d8c6a802b10c426e80608027001407780df008a033c52080bf1b7e00ac1028ce3000e35ac0068c5503aa032c005824b0a2e00640c68a49029e14e4001851b1c7a047c03c806505f200b2006c07f000a00340c68a49029e14e428d829502c6130c0c88013004e291c05f8a41000a003427f850300560634524814f025e06442618163052a147428d8015086a10c423080cd034600ec09581b707260d2200ac005149206442618163052a090c012800d000a292428e851b09fe090c26b818d029e14e40e082b7002606442618163052a04141c78159003e06dc01080050146022c1e4801505f500860cc80670042115c269820b01fe00bc06d83f4805f001405f800d052a2924261819102c606dc12184d70a3a00ac28d80bb05520acc0f280d501d20734361402781f603040138005019e01140778019031a29240a78539038239346df8ce30006001c6b58e3d0346003c036802d17c202dc63581470166031404780a6804f0204230821b020a090c2ca81990a7e128c0af80e101ae03cc1fa8236804b020403b803b067d007e00281eb0a7e01cc05183c90029006e0778a4103aa032c67180b3013208ac04a8be306f20e6c08b8100802b04f400d4003800a396c72e84a7095200945238a41017e037c06780ef19c6006472d8e5d095226c4001802b025e129c0038d6b040a292428d8dd51c7a0be451f8c6b028a051c0a7851d049636fc28b814d002a1944059801f005a047403c80c500262f840cc808b00f500960448a3e803f291c02280cf01be36fc00c8e5b1cba12a44d88003000e35ac6ea81ef1bba193c01c8086802b291c00a822a800f36fc0228a4101be03bc0068005148e033c05f80191492338c0a28c6b147e053c0218be1018a02540598a3b00560be4013802d023a1ddc0048e4d011a03ac2608e3d000e0a540b180470322004c06882cd036e04a402081f10cb219440618e5b1cba1d7c20389ad0069001e06f8005001a02fc5208a4701de01140678e3d00322924671814518d628fc0a7804317c203140468095016628ec62a876b003e1ddc06880410ca200ac17c80eb0a3a146c6ea8009005a009472d8e5d07fa1d7c4d784a7000e07b42c2820d0cb2041c0634025808a03bc002800d004e393400c8a4919c605146358a3f029e010c5f080c5012a02cc0468dd51c7a0092016ca41148e00c405c82a0804f292451f814f0982009a015c005001a03bc0228a471492006471e8a431ada130451f8c6b028a338c0a7804314762f840628095011a02cc0158045001a001452380ef003229245218ce3028a31ac51f814f0086)) (q (ReplayFast.packedGroup 4 0xc5208a470016000400681390242004425d8791030900460028003000e28ec04482a7015600fa007ca41017e000c03884bb00220be44af800e8023290405f8a47000e000c17c83ad05c1003e4b98126801b291c001807106a9002e0028003000e291c520808103460034372800b010500360028003148e2904040800f006e053c066818d0f7214e4090879f001a290405f8a4700fe001400181a3042e043400e812f0332290c30a803d04d5003608580088017016408d40098976290452380070006001405f8045001201c409081a30216050c00b8185032a03941c987870f26048c348898112e626141708a4307f21c0c1e88249065d001e001865b148d000e51f800501be2904067804501de291c05f8ce3000e35ac01582051492146c00c818d1c7a053c29c800d18aa0754065800b0496145c00987b90102068c007800301de02fc5238c5503aa032c67180b3045602540978150800702d435a80030ca2393416f805b005a31ac02f807917c2168c05e876b002219640438051041a026c0f6400381de02fc00280df019e01145208a47003229240098081001e00ac1028ce3000e35ac0068c5503aa032c005824b0a2e053c001851b1c7a36fc08f80790f4e0122009c0bf14820014524800d18aa006400d818d029e10c4000802b0026) (q (ReplayFast.packedGroup 2 0x1ee408681210011001e0028003017e291c52080070002008c0c68a3f029e14e40388105005202040d18121001604bc086800f0929002e0028001031a28fc0a78539020a290c26080dc800328fc52080bf000a01fc0c6851b029e147429c800b0002003410b82f3021a004417c8a4303ba0fe417e80f4801b) (ReplayFast.packedGroup 1 0x149202fc0028003148e29040c680010046001c56084310866118406e80cd0a72068c51f812f0052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000480000000000000600020000000080400200890000004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000480000000000000600020000000080400200890000004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000480000000000000600020000000080400200890000004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 84, 87, 91, 101, 114, 123, 157, 173, 174, 231, 234, 250] 0x4000480000000000000600020000000080400200890000004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
    exact (j7.mp hpred)
