import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822e45b899)) (.fork (leaf 0xf21642b819) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2b44888d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be344678c7)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac31843) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b22844c889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21dc33857) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae15429843) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61dc39833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d236464889)) (.fork (leaf 0x1ce19c23827) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e638c69873)) (.fork (leaf 0x17e27c4d88f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x1762dc59893) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x11318f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x13a2544681d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43b859) (leaf 0x107607262))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde19c27847)) (.fork (leaf 0x1822c457831) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842f859) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e27c4c897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d439835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622b44682d) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722dc53897) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x109159) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e27c4788b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1ac3382f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1181c5)) (.fork (leaf 0xea1b434865) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x114a27)) (.fork (leaf 0x1762744d88b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc568a9) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16a2744c895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d63346584b)) (.fork (leaf 0x1d21c434865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23746689d)) (.fork (leaf 0x18624c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc21742d81d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16228448889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c66891)) (.fork (leaf 0x10c16f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x72064)) (.fork (leaf 0x1d22e454889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc33863) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43a85d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbe16c2b853)) (.fork (leaf 0x16e2d459893) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac32863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc758af)) (.fork (leaf 0x13225c4a889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1422741081d)) (.fork (leaf 0x17e2c4578ab) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13a2444688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1722dc5a8b3)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21842c855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be3446784f)) (.fork (leaf 0xe21bc3384f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1131a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219431845) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33857) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2d857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d638c6586b)) (.fork (leaf 0x16a2744a893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c234466851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19e3346588b)) (.fork (leaf 0xd219c32849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x12622c41803) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6565234))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1a224447889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10114b) (leaf 0x87)) (.fork (leaf 0x1722a452889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xde1a433827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e434859) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xde1ac2784b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619c32863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b2354698c5)) (.fork (leaf 0xea1cc2a835) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2b44682d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da3446688d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844f891) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1da3ac568ab)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xbe16c2981b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744d895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c698c7)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xba15426845)) (.fork (leaf 0x1822c4578a9) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a815) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2b45582d) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a23346588d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d84d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1a625449883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1a233c64851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4b81f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631c61883)) (.fork (leaf 0xe619431823) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644a889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x15a29416825)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15629c51883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2344580d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ba354668c5)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2744680d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1a432863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1822f45a89d)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16a2644a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233464851)) (.fork (leaf 0x1e61cc31833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e334658c3)) (.fork (leaf 0xe21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e634c59873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043c871) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1101e9)) (.fork (leaf 0x14224447889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x85)) (.fork (leaf 0x1722a453889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1bc34867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021e43a869) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xba16c2684b)) (.fork (leaf 0x1622bc48831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1021842e851) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x10f1d3)) (.fork (leaf 0xea1cc32835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1822844f899) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15623445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722dc4b837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe1742d81b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e23c4580f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae324638c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4578ad) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1141bd)) (.fork (leaf 0xbe16c2781f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xda1341680d)) (.fork (leaf 0x1622b45588d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a432849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ba3546689d)) (.fork (leaf 0x13224444809) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d452895) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfa1742d855) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c437869) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021f42e83d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba15422815) (leaf 0x20238440861)) (.fork (leaf 0x1762d4598a3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a631461883)) (.fork (leaf 0xd619431823) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722644b889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d42a835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2fc588af) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f22e45b839)) (.fork (leaf 0x1b21e42c855) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be33c658c7)) (.fork (leaf 0xe21bc2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xda19431845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d81b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x7a0ec1a833)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e234466851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b23544c859)) (.fork (leaf 0x18622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f62ec5989b)) (.fork (leaf 0xc21742d855) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16224446889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c2344678cd)) (.fork (leaf 0x108a0f) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x6704e)) (.fork (leaf 0x1722c454889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1101c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x102a03) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb215c2a853)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045e8b9)) (.fork (leaf 0xce19431843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235469855)) (.fork (leaf 0xf21d432835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1962ac45883) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1de3ac578ab)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xb614c2581b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a473869)) (.fork (leaf 0x19e27c4780f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ae34c63897)) (.fork (leaf 0x10c177) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea1942a845)) (.fork (leaf 0x1622bc54831) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e2644b893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635469853)) (.fork (leaf 0xfa1d439865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b45282d) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61bc35863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19226444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ba1742d84d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1a625c49883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234467891)) (.fork (leaf 0xee1cc31833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12581a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3783f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d459893) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c31843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22644a889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea35462855)) (.fork (leaf 0xf21dc39857) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43282d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1de39c678c7)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822e45b839)) (.fork (leaf 0x1b21e42c857) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc2b837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13a2644a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61cc31853) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e638c59873)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043e841) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x12223c46889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5)) (.fork (leaf 0x1622a453889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17a2744a81d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43b839) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee19c2b847)) (.fork (leaf 0x1e22c457891) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842e859) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xea1cc32855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2c45682d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1c237c6789f)) (.fork (leaf 0x13623445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d454839)) (.fork (leaf 0xbe1742d84b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e324638c3)) (.fork (leaf 0xea19422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c4778b1)) (.fork (leaf 0x17627c4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be3646b857)) (.fork (leaf 0xee19c2b837) (leaf 0x131832))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc56891) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x10f1bd)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21e434865) (leaf 0x12681c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2e45a835) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xba16c2a84d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a228448889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c43786d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x79072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14227c4d897) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43685d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x18e31461883)) (.fork (leaf 0xd619431843) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1422644b889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d432835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1822844e891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc5a8b3)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1171a5) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa33462845)) (.fork (leaf 0xea1b432863) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234466891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e3346584b)) (.fork (leaf 0xd219c32829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646a859)) (.fork (leaf 0x14622c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec59893) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14224446889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c668c9)) (.fork (leaf 0x10716f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10914b) (leaf 0x5702e)) (.fork (leaf 0x1d22a452889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10d1c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1101b1) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x118a2f)) (.fork (leaf 0xe619c32863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235469895)) (.fork (leaf 0xf21d432855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2f45682d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b435865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec578ab)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xbe16c2581b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e27c4780f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be35c69857)) (.fork (leaf 0x106a0b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xda19426845)) (.fork (leaf 0x1e22c4578a9) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xbe15c2781f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2644b893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635469893)) (.fork (leaf 0xf21d439835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d61b43582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4e899) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3746689d)) (.fork (leaf 0x15226444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722d44a835) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d89d)) (.fork (leaf 0xba16c2681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13625c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234467891)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12c828))) (.fork (.fork (leaf 0xda17426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a632c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea35462895)) (.fork (leaf 0x1ea1d432835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xea1941a825)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x128820))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1be35c678c7)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc54839)) (.fork (leaf 0xc21642a819) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2444788b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be3446788f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e4748b9)) (.fork (leaf 0x10e1a5) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0xea1a432863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2744d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1822f45689d)) (.fork (leaf 0x10915d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1aa2644a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234466891)) (.fork (leaf 0x1e61cc29833) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21a433865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235464859)) (.fork (leaf 0x20220430841) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f63bc768eb)) (.fork (leaf 0x16224447889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x7)) (.fork (leaf 0x1d22a453889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce33c63847)) (.fork (leaf 0xde1a433847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63d479873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021e43a859) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e22c457831) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2b45282d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12781e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1141f5)) (.fork (leaf 0x1c22844f899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623c45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1622bc568ab)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d44c839)) (.fork (leaf 0xba16c2581b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4d81b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x105603262))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x20230440841)) (.fork (leaf 0x1622bc56831) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b45582d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21a432829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ba3546685d)) (.fork (leaf 0x15224444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722d452835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63bc758cb)) (.fork (leaf 0x340580a012223846010) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c437831) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1be2844f897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd219c32863)) (.fork (leaf 0x1762d459893) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19631c61883)) (.fork (leaf 0xe619431843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b22644b889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1942a835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda19416825)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227448821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45a899)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac3384f) (leaf 0x129822))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x10f1c5)) (.fork (leaf 0xca18c22825) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762744d893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33857) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1aa25449815) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a432829) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2e45a895) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc21742d84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a224446889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0x10a16f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x6a054)) (.fork (leaf 0x1d22c454889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19231c62889)) (.fork (leaf 0xee1bc33863) (leaf 0x124818))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63dc79873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646b8d5)) (.fork (leaf 0x104a07) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xba16c2a853)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023045c8b1)) (.fork (leaf 0xce19431823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21d42a835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc558a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da374668c5)) (.fork (leaf 0xe21b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1f63ac5d8ab)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11a804))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c64869)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x17a2844e81d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x1822c457891) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17e2ec5789f)) (.fork (leaf 0x10aa13) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xea1541a815)) (.fork (leaf 0x17a2c45682d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da374668cb)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f89d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61dc39863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12589a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc59873)) (.fork (leaf 0x1be27c4d897) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc598a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c634c61883)) (.fork (leaf 0xe619c31823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1722844c889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21dc39837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xde19c17827)) (.fork (leaf 0x15e29c4782f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43282d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x231c52c435b965a0d645d0836486b30da459643578f862cca1aac455165904860908b3086a7221c47a430f861e0c240e240779662125c24f80770992072a1a8caf90fcd0d3e0ef87bb0e021bea1a6c71d038d0d2e38d878284df0764137434987e60fbc0e5434392422ff4492433d93f227ec0e3433b926224ac0e6432b935a0caa196c1a113120cae4d881cc86531c6c4fd86fa864f1e345f18786860f25444aa81c6860b248c59641a1965e26140d0898886070e2c1c381c486030c4c15142ff86da0dbc0e542fd9faa3f9212dc25b1c5d0bee12d8e2c85f3096c71542f784b638a217ac25b1c4d07e60fc8d4685e707e46a242e583f2350a170c1f91a810b7e0fc8d3e8413082469c42dd841234da16dc2091a690b4e1048d3285a3082469842238446346a164c2231a310b161118d168587088c68a42c18446344a15fc00b1a150af61218cb88577090c65b42b9848632d215bc24319650ad606c8c96845308a464342b38452321211ac23518f1091611a8c76840331a4122820118b50ac61228c5681432c8c0504061964e0182157caf5055b229450242a992ba114420f42a388661082150c78d179e1e2a14ac39703890a3e38a878a851b2cb4287828185e20d8213dc6e90dd62cfa036c06d038909ce7208e4304bf229c1798b2c84b7388c0008e2484ab1fd43fb87f90ff60734129c94712962cfa127c9fd13fe071a11bca79141d089e6478c91013f196404f8b2e8447343c0ef8d10841334b43908d2e83fb34745bc8d1e83f735240af8d4a83f334ec0f48d3c81f333f467d8b7119a5039e07c8ce68017002c67b8ce703ee002c10c824319ee039c6548cb91996002c12180d919ee039c67c8cdf19c2334c6638cb7049e329a0fbccbd16de32fa073cce7193e2d8c650400b84a6039c1218cbb043232b411b8c9d045232340fd81f903fa082411181f700163f8c7f08c1c8017002c61541f783ee30e2111c223188508261048c5083fb07f463041f983f231c20fdc22718fd039e121821901b208a411a8ccf19a232fc65c8ca91956328464c8c8718f2095410081fb18b2316c62a8c4901ce311a12acc690d7a3192129c243043203646718ce519a609246658cb91956093e64b8c8f16ba3242124ccd3197a2da465f4245848a31140e78c46848b07ec6244243995e0794658421981b208dc64d40d98486091410c820103f631ac6368c6518b2316c62a8c4901b2311a122c23518f5090e1148c88846f08dc11a822718f908de1148c8a846b31cc0018c74845332040e98c82844f07e410c8c6e83f307f40fc8c5e83fb08240fe8c4e8413088c1048c408447088c1138fe11fbe306a113c00b1851088e0fb8c36843307e41008c5c83f307f40fc8c4c83fb08240fe8c3e8413082410c8fdf1fba306210cc00b184d08260fb8c34840307e40fd8c4a83f307f40fc8c3c83fb07f41008fdd1fb6305a100c00b184907f60fb8c3283f707e461d81fb03fa3f647eb8c1283fb002c61041fb83ee30ba0fcc1f903f63f6c7ec8c1483f7002c61141f9986207de5938c2c80172c8c60f400980122f0c00541f580122f0400541f380122efc00541f180122ef400541eb80122ed4005400780122e5c0054005800a2d3c00341e9800a2d3400341e5800a2d2c0034003800a2d24003400180022d1c00141df80022d1400141d380022d0c00141cf80022d0400141cd96522c9459d41cb964e2c8c59c41c7964a2ca459b41c596462c9c59a41c380162c8400441bf960a002a0d8ca97001506be54a800a835b230400341ab917e001a0d4c8bd000d069e45d8006834322e4003419d916e001a0bfc8b5000d05f6459800682ef22c40034175915e001a0b9c87f000505ae43e800282a321e4001414990ee000a0a3c87300050516398800682871cbc00341418e5a001a09fc727000d04f6392800682771c8c00341398d06001a09bc67f000d04d633d8006826719e400341278cee001a091c675000d04363398006821719c400341098c7e000a083c63d0005041631c8002820718d400341018c66001a07ec631000d03ee317800681ef18b400340f58c56001a078c629000d03ae313800681d317a400140e78bc6000a06cc5e10005033e00385df0009032e00385dd0009031e00385db0009030e00385d90009030600385d7000902fe00385d5000902f600185d3000102ee00185d1000102e600185cf000102de00185cd000102d600185cb000102b600185c9000102a62d98008814f16c400440a5860a0012049c3030009023e1808004811b0bfc002408b85fa0012043c2f900090216162800081070aec00040818572000203fc2b3001101f60a4800480f7051c0024079828a001203bc143000901d60a0800480e704f4002407182760012037c10d000101b6085800080d7030c002406981820012033c0bf0009018e05e800480bf02ec002405d816e001202dc0b50009015603b800480a701d4002405180e60012025c071000901160378004808301ac002403d80d20012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1254598449989322cc224ec49d166116260ef86fa86c70d8c596458783ea2c721b5c36b16590d861b08b2c8b0b2b2c599456f959e2cca1f8c009163d0fb65638b32858b2b4459942b9959a2cca11acac9166507de0e98640838300242e040cd858a03346828cfb0dc633f2066c56f0572339c0e082b919ce15bc066823519b2330415b852f044e0acc122853d0562314c5a98c548383334c66b81f70469033665e80cd197d06f61f2834907e20fb40de81c116790c8618c8321038903765998af70f8612a206dc0dd01b60712050c09f014116066be87971afd12e623a81c4851f1e441474327864e12e43c981cc8aff29ec2beca5d1806295229ec53d18cd0ae615c8cee87670ecc7d4457987663e9a2b7c2b919e1089e1138c928a5f14bc651452981c2078c294456b84262dec10b45699f0629f47c2407d823a01f410a43719d2a0dc474b452983a60e2c294456783ca19544e686848acb37343fe8dce8ac73b9c4d98ee88ac337344018dce8abf1e940e881cd000a072a2aece0910ce381a2adcddb1b9a2e546e745599d2a24cc74b45578cde02c43f34555883e2d9c21445198a322a245964553965e0d242a8cb2f06fe10cc1e34521867614840e6454f95b62b5c59f454d86fe10922a5c425174a107a2a4cb3105ae15dc24b4547935e26ac59f444b885a112c214454582ba09dc13643518cda0d422a1c51702a613a22a0c8cf0bf623d229fc73d0e86071a1bec27d04cd0d9e38f8782857f057413342bb94f60d2a15ac0f5020223ca124c6190c36090e1b38b2c84471d443a981c68433073c2f742098e9a1d1c0e341fd9662131c1b741f98e2e1fdc3f540e787e20fb459e40d99d2a0df474b400b83fa14fc0fc8209045234ac11182bb056a002c06c82190486342c67d8d0d197a09240738cbf19fa1a6464840e7992e32ac0738cbf19fa1acc65040e79972329c65b8ccd19be039c67942b5856a331c15f80f919b50aee15f80f90576337c67a800b1a1914fe0fd8d5483fb359c6b2853f03fa355a29fc2291a4e0b7417982c983f6354a114c2c90a7e0ae467a82290576338229fcd09057233bc6738d0719fa2dcc67d42b98452337466d8249046b0804661422984020ad46644201857214fc2a08229046a14f41004541844e325229fc52f194914f6632861b18c514ee70a80071c2d14e672780051ca114de72e85371cba0c7c72f4537965a232c72f45359e2e0fec78c45339ef229ac7bd43b396620ecc59945319f8a07d47e342bd9f9a00247e742bb856a333415e852f043232a215ac2bb0a62089c15a45318a5e329a03bcb3108d201da297cc9f0cde3282295ccfb19fa1bdc37881cc80871814591804286bf1c7c42d835e8a530254044452783ca072a292c2e706320b1a291c7150f11148644488fc8a371fe43fb833a8a07000418885028a1b24f459f4509965a2474493860d09f6073449b8b3e89f724d427d4503859a0b1a268cf5d09a23d7a27dc93b039913de5978655139a12fa277c6890bea17ba276c95b0c961902271c6870d12071a09bc6610d9e04dc3f644d3965a2a0c1a584d31142133a269c4831239133e1a581c682fb194c0e9895b0cb60f220bac17d02ea12fa260c7870972040c0e644bf965e12f4604898a897b260c59744b98f0604ec3c344b790c61c643c144b58156072a257cee71dd20fd44e58b2e89532ccc5638c09159d0a561c982948947295c5f68a5e89372ccc57a89f1158d116e596845b00ae0d82086c6d1021a124e36e81cc8923037c22a8422891f2d7c10a448d82a604640d9818a891708ec08c821683bb0774044448391a623540e34481966213d4239849688ff132426581ca88fb25144a781cc821b1b4408686cc88f72614597423d847a072a23cc9c7139a0732108c21116b2085223bc11b06dd11c603981ca88d7110438f8af7067a28121d9cfa31f4a0ecc56f8b2e88cb15dc1df446390122cfa230ca1314322cfa22fc9f513e6071a1b2c365165911766c18d9888b337341208dce88af1b7c37083dc88a719843f64447979a1b5a222c98d165d110e4528a8706d9110643186670f8e0e8221ec4d3167910e657b87170fce1fbc333814515ee0cf4217ca0917fa283220ac941082907c67c681f11f1d09be420884f04de109e5c8826687eb3b9c1fa8ee888333d747af8a1f1442073220ac6e113dd104e0e68889131910465658bf715a1103e2118baf083d103639c8a5a88173ae476744098e722a0c46383bc88073c8c0f58f2487fb3ebc1fe43db965a145c1b243d587aa0f6c50541f383e63ee21fec1f31f6d0f161e28b2e87f727b422e8b2c87ef1ccc38d834e87bb2bbc5748b3e87b7069c0d588f287af09a45c6826487ab05d40bb88f285b30b6459843d395ee1c5c50243cd93da18641ce43c98d0e19021e2c3c3173a0f121deca5b182229621dccf5d099a3d7a1d9cfa30af23e921d6c8f5180223ca0f9cfb303e63ed21d4c71f14090e9e43183a0874b1f2c3e481c687470cf456343a195ee1c7c3f3438f92c20e3a1cfcb0f163d0e763668bdd0d9d0e6e3e387c5038d0e565d8842087231ce4530438f92be071a1c4c7f117ea1fa21c2c78317ce1e121c1c92d125e2cfa1b9c6a717ba1a92137c84f04dd0dbe24d8b9d09390db6596891f180224721b4c37f084d0cb61968b2e86bf1f0c57b87e686bb)) (q (ReplayFast.packedGroup 6 0x17cc10c467d8e261fdc3f74413828a04fc3f740fb91ea03ec47e432d965e0cb41958655082519ee2ff86dd0d5919e619581cd1112168a33bc4f50a8519a633481f68ceb1414274467393aa180c32b88490d4d19c63a7837c8cd71c7c3368aff0fcd190642086408af715ec59840d58db6194435540d181a203540e2465f8fde1fb438986610675196638b87ee8c9f27f4127822304311936537864794c6297a320c7351071061e0c38b7703190fbe59782d507de0f1a31fc16f02e20a520b5c33b100a05aa31ec5f7043118ee3a48745038d05660ac81c48c7317f42d8463794ea1e543c344c1852e09c20bbc5a70b2a05dc26045fb8bf6086231ac46f08da07120b6c39701a205b2319c74b15062952318c6530db61aaa317c1cd0676226c2cb462d8e8220e2315c6610ff21fc45f287ec8c5309e406b81d904e100d618980d5006912e623984b88c4f2cc408f850105ae15245db849485970b2c2cf462585da167a311c11b03151886167859e8c3f06cc0db8348825704ac2c6461d83062e040c24615836606dc0e541dd813a0efa0b6c0b10122077201ac03502da00ba304c323064a07120b5c3830ffe0cea0a4c14902d628120b9c17302a228122e0cef31dea0fd476d8ebd1d8d16fe7618edc8b5f3b0c76b455f9d363ac2139c2731d0915767378e848a7739bc74545378a7614da29ecdd31bcd14e66e98dec8a670f246de45319b5236f2297cda91b850b7e16f8d9883f707ec6ba452d9ab635d2286c1fb1add0bd66ad8d6e85a70acc2ae8e9c856709cc29c8e8684e709cc15982d305ea38e2139c2731ce10ace28682b30b8237fa286c5090b7e37a2284c4150a7a375220ac3c90a6636fa1e4c3c90a6236aa1e4c2df0a5e366a16fc2d105be3612168c1fb05a235c20fdc2c103f635720f5c9d103d610521d9c79d0392157a179c9610c92074c3de8669079101962968064809314b402441d78b5e075a100c20105e509161008ceb048a143468142c184020b042848cec83e307c41d945c783e2171a2e1c5c30b8d17c67ac8f6a8bdf3d6c7b445ed9eb23da22f5cf391e9517a679c8f488bcf3c1c17c45e59dc63be22f1cee51ded17867718ef68bbf3ae476845dd9d223a9a2edce931d4d17667498ea88baf0b9473d425b9be6096a2eacdf504b5174e6e58dde8ba337246ef45cf9b9637822e6cda11b69002e0058d908b97002c6c742f399d60b02100c2f304023312179ccc119b10af67de82bc85bb3eec15e42c99f7a3f02158cfbb1f8103360668d78845303346bb400b819a002c6bd40cd85620b2417982dd019a08a469442b18562358a2e4c2b11ac10af67df82bc83e73ec40f943b39f420eca2e3cf9f076515e67ce85788b8b3e6c2bc41f19eee07c22e1cf7503e113ee7b984fa8a6b3dc427d42fb9ede0bea17ccf1505f10bde78982f688073c4420185351e39100e2018f288abb3a0c29cc2731cd90b9671f82e485c338f417042db9c760b6a29bce3705a509ce17a85370a7238d41398e448a7314e472945378a6e398212dce0504b50b0e70182c2856f380415b453b9bfa0aca17ac5c105ea14ec6fd855d1c1514ee29d8e188b8337942dfcdd10a7b36ec299cda70a63365c297cd8105bf35b4168c1fb1ab10b06680824483f714340fd82df05a2348467f82c083f707ec6a6450d99d214266608cd4844f315411342fd98a6089a15ec2fd057a14c47e542bd857a3f4a17ec2fd0a1214c47e44509857a3f420f8c1f11f1614cc7c041f183e23e5227dc4fb1f1214cc7bf44fb83e23e4a17dc2fb1f0e14cc7be42fb83e23e4217cc2f90a6a3c8217cc4031e590bde17b85351e3d0bde2018f2a85cb0b9417b82731c990bde29c8e5a85cb14dc73442e185c20b941398e4a85cb14e472c42e18a6e399a16dc2db05c209cc72442e18a72395a16dc5371cc90b4e16982db04e6391a16dc5391ca90b4e29b8e6284b7096c169855d1c250b4e29d8e2085870bec161855d1c210b0e29d8e1e856f0be415b855d1c1d0ade29d8e1c85670bdc159855d1c190ace29d8e1a85630ac417280cd1a4a0b6a158c1fb1aa1091612282e105a60b0c691424583f6353a113c2b70a5e089c1598245056214f2277c7f5165a1fe43fd87f70a12226c0e6860d124213ec28643558a7e120c0e3861309dd059646888c706aa107a087c1df02ca04ac08745bd84ee047c10a45238f22148a044c1d3012202222ddc4330a9916e61fd84248a4b000429245b783be11bc08a810e89db074c34384ec891f08ec08c848f091516d60e784ee8997074c058808883bb074c0ee44779662132c23b42c780020b3423682c6873f077c0b1812d021d0026004839e8887110c59642ef83a60f2211bc2ed05ce0bbc11b8b2c854f219c153432983be0ca22d9c3e517460f9a2d8c6a917a61aba0a5c267170a09aa094c1e9099604a40d9811b029516b60c38b75031116ae4348009151a27ac58f436f86de2cc21fbc9fb07ed03160f280c4800f001c43843bf877e2cba2d4c0011101169e48e8b2c83eb07d42db45a583ca1a122d1c98b165d16864c38b2e8b3f0004163459d93122cba2cdc0030c6d16660f589ee86870d0c5964597924e2cb22cac9211659125e24b8b308b1b077c08743c187822cba1e1c3c3165d0f1e1e38b2e88cf07ac233458b83a60222017c1cf005d127e24f8b30892b) (q (ReplayFast.packedGroup 6 0x19d606b87b489d713ac33a48bf93aa2774597837f085110ae1bf80d7089a10aa438cd7d1afe07240e881ca89271b6c2494819966213cc2a4473f823e1aee01b83a382b60612103cb3315ee0e8a102c207040a125a2fdc3030d75179e34a873f0c2617ea2e4c1e9039916865978add103115a659788170b4114de43885e685f715a417d440390e2100a17ec2fd0b911426358853685b71ac416d422785fa089c2848dec85c31ac417045d78d62175a0fdc22705fa07ea066c2fd01990ace17e86b1044e0aca139c22705fa1ac4139453385fa089c299441585fa089c20a42d3844e0bf435882d31d61143611382fd0a191bde11382fd0a12379a16fc2fd044e0b7a168c2fd044e0b42160c2fd044e0b0207cc2fd044e03e21e4c2fd044e0f246e145cd801617322e1c5690b8507c62b481f08b8f15a42e344fb8ad213ea29ac5690a6917ae37b85ea8bd31bdc2f442f790e20bda17cc8711e120be245ec6f71e69222e37b8f368b0f276c2c342d991160b6459748bb825e163226dc4db14d60ef245cc1c5052a0bb41ef4167907e22a2025c1850096062a0b1c16302ce071245bc4db14d60ef245ac0e3097122ce344874d043122c659781c7113a221c23d48ab8d121d3431e45f982de05c40e245f58bea17e427a88aa915f030c305810c915b113420f48ab82ba0612454c85f0e9620e2384c8a10e11229e2d08bf90b3922764ac895b038d0fe61fc808b03950f16597837f06920f1244ccb2d0c322a1c2d344019b9a092c6e743f987f2100459e4897962a052a44acb330f862be41f6454d886e1532448c2790295223e57b871f0fdd18ce58a8632911b2cbc21b83c48dc733f43718cfa910b32f43468cbe88a72cbc75f83f508a5220e14b826c9103222c1dd809f08f51cc62bb873090ff0dc4744887d9cd639ca1b4c43706d121ee74f8ea106e239ac2ae486f83e617141fe886e8f8329e450288a110f5080642e87c1040121ee43b88798446295243bc8c51192071a35cca690d7121d633087ea90e7231c52d443b862610ec1cac3950845172e226837f07bd08a61fd840e80170bf42e5800b0ede35a2005c22900151bde79789f71e610bf668e81211a3d089e113860505f91ac635886f7165d21c678689dd1e1521be7e182bc8cf319e4597486d81920a7437d483382ce09f441986fa906303240ad883090d70574434c50f09d121962c08d5690af00cc27a8855823e0612429c0d70d7521460ad882e809f2cbc32a89cd097900c60278031005d188e0d98622869b198409b87e70c260d3234dcb2d12621a6a04cc09907de072a427c883106f225c2d446e78dce2832215c437085520ce4178033032a061a418c057105f00cc017482d81d603f4367482b96662be437548298dba17fc33d882797a21aa2411c6df0dc22cfa40dc6db0cc21b5a40ccb2f1116195c23d481797a6111240ac1a9033a1682409c1cd0c1a04320bbcb2d1506186410481768da71b6c33086d2809b00c4026802e9023113459683fb06761b44317480f8a2213a23cfc9f115ee29e438b879f1419201647d88fd0c0a29ac0c240a99662126424b80a9098d0bbe33382ee9007212430183728d9711345968a830d950e4653483908fff294452583ec8fcb229450847df82d21f6614e83d6835f29b40d78a0e8707211442583828d8f27c40e38711140a28e436347cf859e1f3a3ebcb2d150618642d347d591ee067447a47d18c0a056c017470d838e082438686c68f9f0ba42cf47bf806e00ba3dbc66d073904f609e87848dcf05fc50246e58dce1b9459f47b584fa057413447af86361eae226855480f701ec0e547a995ee1b22366c6cd11f91e9e33687f28f430ddc0e5479f828a1fba004caf100111e5e3c881cc8f1b3d947b383b91e9a3d423c0c31506221c12398c09d0e611dfe6e688071b9d15c62b881f488a73b1c76d8eee848b0cec28d84528403199c3f340f9840203e4122477d862a0c4438047799002001a3bbce731d111dc633381c681332cbc04c83f307891dbe6be81bb1afd101677384051dd11dae0e586150072061a342cb2d12621a12363c24f0d8d1da638a8a0d02861e2a3b2cb3114d61c8a3aac2b105b91b661b3871f0db11d0e6be87a51afd1cf66e0873b9b4a36b239bc25f07d11cc608f820e8e5f24c434e472d8a7e1bc2395c199030d1ca64fe87088e4f37344058dce88f33b9c23c8ee88e4b04e409a859c8e47047c24e400994fe0022385ca6914ad1c2644385a88e0f0c7418b81c48e0b07b40f781c48e0307840f181c48dff2cb42ca8bfb06091bf630685948df709f40a78268881329a420446f99afa1e746bf46f79c620b6471946b19c62222c71944c7898e1ac2378c6fd0b111bae15c8c110b091ba638f8a7b06ce1b66075878a8da32cb41fd860d06851b0e3fa86c28d9b2f2447d46cb965a0fec30c85948d931fdc32c451d853e14740e046c7838e1bfc2c446c38ff62cfa081cedf1de503c608180f10f190bae175859e8d832cb419d81cd1132165a35dc43708411ae629f8a568d0b1a1459646b394f60d9a358c4c516791a8e3fc81cc8d430a7c59e469f884a2e9c21046858d0a2fec34d469d8c021a6234dcb2d0c1e2a0c182469994d21a3e47b8bf911f11a16596860f15061652221c61908851a0e06b843708491a061328b8304d519fe44381c68be7) (ReplayFast.packedGroup 6 0x24647404a7d9f562c047d6455b9b8e156a53ac33b08fa2cb4287831b05e211341b54a7396662c544f8856e856b1aac5e386ae82030ad40808c0311f5091e1258247039504ae08a812a94e3364c0f38d94928b3a544a28e968eeb08f42b547738ee61dd43734a6f91de3d52206ca69081905863a5857e82b305840ac4a5d891e2972532c55d0a7b14f42844a5d847a072c04d821694a7226c1824a4b87ce2d941f44a47910a1b8c1094a458532037c340410f822e043a521cb2d0a2e0c6c1b042d1910a339c37182d0858322141604a3d92063a324ebcb2f0852275c32b84bc8e472cc427a87229473233446781c6946b027c1074a31838a02c41ef4a2f8e3e29ec37342c18dc60b02516cb310aee13d408f89e509721272260c169098128ae5058bff141919ae431866a874700cc1d145c987fe271c2e44a29856e375c6f54a2787be2eb41f04a2588a6100a508c71f1421288e0ec826c877f045424b4067877e019c1e34a13965e195c50946b180ba0f9a097c12f0b6d0ade35882b68a131ac428442c38d620b0a2eac6b10ba9096e358825a85671ac415942738d6209ca169c6b105a5287e5988577023e12545db849694332bdc4c34a13965e2b7423d45c98b92072a504c9f114f2297a039c4b909e613a2038c07300e2062a503cb0b161e208a261c29704c904c609884c28c4b0a540e286090c4927d613b84c093df2bdc38e86e693db275430186a693cb047c13b8701012a083a4edc0bd017218644ca473b9bb6156c2b2873a918309a421388c093b315dc10749d394d627dc24b49cf8c221a424e5c8630e3e1fca4e4cf5d1ebe28844d347a19d2a3a5c06c87a0938b030c06586789387183c3c98786938300140e643298652071a11fc61112f908e611f8239167926fe3dd87bd038d26f674a847d1d2d26ee38e858893730e641f649b78af615ba379c979178a18c2376c6ed0de61062358cdf9051237da066c6b1019a26cc6b940cd819a362a4d9cd7d1afe2e246b449ad9d5a0e6475549a79eba20547af46918d2218f207ec0fd0399248616a84948d2b2e2c1064041807e0a140c6403d808200f40c641b990ce21741eb40c58d261a540e34069837206d459e405b80d2248402d80c49347297c5f48a54934305a4138498186fe11344c0499f81ae09f4213c42704d1267622a8707081d26061858980933709dc380826693332bdc3d986c90d461fba0e4c1190392062a4cac2090f05264e30c897c89830764260498f90ce0a5c3f6462d962a2174345862c931b2c54111885d0d1620e24c5ceef1de2158c76985ae931329ec3cb87390f1d261e38f8a7b140916d605b85b4930b3db44c280e101c612e459849859eda13943e181e704ee099a4c1c27901ae099a4c0c433085125f643183668877035c21d49798ca61b6c35647b793ce1eda4b7c21516be085a3efc0df0fbd16d629f85b492db09dc24646a99b9a091c6e745d384ce2dac13645cf8ba6173c6e68dcf1b8a2e546dc41338d5204cc35349698022005c14a82e7089a0f7a445cb33046a2fd416245eb822e0e7a2f4c39311590be617c85ea85b70be42f442b7856e0b6a358c0cd1b1917ae44585ea85cb222c7a342e185c21ac41728e7c92670b8473c490385c239da46bc0e1126514661ad85188c5f18bc596439194f627c41c848c59666079c3da48af84f21c0413548ab8642071425c890282cf1a2c0b347cf862e0e1c3e741dd965e15dc0ee48a7818222ba384c8c50e111ca646687288da3113436846718e9619c2428c46d05da188240bc8cf1155205626b88d6899711cc1c082cf0a4907be4538b2e81a7034c42841a983de03841cb84ca80132794004419d833a2cbc0d488171029259e236839305da140a296c2fd0a59259657a82c492c729a43ea495d81be10924abc7b9046925560718420929f01641b0494b8bfe23ea49fc11f041924f642d87c30c810bde78182f6927718643c1493980b200ba49bcb3312a62b7449ac7b3105524ce07181c4924f27c459948ab8c2222aa492c6110c7922ce30888b292471b9c0e646eb8dd62cca2c5c8670d0114de070858a86f714dc2f4437986f20dec59e421385a20b7c22e876f1ad1016e02d805d042522f67778403917a3bfc201492180ce01ac109406980be01a4109491f8d562f1435647978f261e5a48ec85d10710dee74a837b1d2d0de674b8e9506f2246e2ac8b2c92333a545d58e9686f724cc1bd8b2c922b231c5358a5e922706345aa818a8fd71fb45f087ea855b29e415648cb82ae056c0e2431f863e232c5964063841e018c10a49119b7215946e08dd6921f0384304490d836e063a11ec23b04791c5638a8a870f0a2fac3c4490b81ae2242484c7910e261e2a483ca711502151a03bcb310aee0b5403b455b9bba156c6dc8dc081e323dc3ea80f10399090e5968243173e0d92481c2e707021882268c77f0e4e073221ecf5d1ebe134421e40af815e162a46bc4d50396287c46b48ef91163d12474cb99078523961f28b9f07c511c60c5804b08e1238e16a81ca8e6f228c39b48df90ba1f9a28cc36506b2146412f8a0491b7000c1ff81ca91b3271c0e648d7800607322d4c8a30b51213e42781cc91a30a1410748c394d22982157ca87055d230643387ee80a70a24460404580a601140c448c18226012a1c6c437071a1a7a3dacaf707d9)))) (q (q (ReplayFast.packedGroup 6 0x35fa571ce9f15412b865998af7073612a256fcec71db50c064ea830094bf296c5f78a5e81b7262c7af40af81b602ba4e9c9d314b12b4e12f8a0495a307642de4acf88ba14c2566c37f096b0d2425a4acb889a264c59645c99dce3ba420285c89593114406f854a950b2a1459946c78cc21b1a532c25f148d157e532855e958f02c429445c9939a1722267c209099d2b161bf842891a7234c241871b13292b0e10e821f07bd2b06280834503090dde74a83771d2d204e4098aa0957f182c3c24abd8db21da255dc277029e244a55cc625000a134255bcd7d1afe21c40f28724951336bc544473f84ee1cfa544cdb9122237045444ab59e823b6c45e44b587d20f9417184b4924737ac15b453399a6339c37185328b5b06dc02885ac80c3186c030459f85ce167a3b4c7691245262e26a84d703951f6606f87d886030cec18047e19d923b6c4c587e11ddd0ace4f88b150e82230a139c2730566157c557c3711cd52ab621f81f483ab1c940ea4aab8aba157a2d4c8870b512aa64d881ee92af2ccc56e895691b70e6c1d042ef87360bba2e3c8db1762171a553c0050925292657482c4948f2bdc54b4a2f822e16324f4c3a5115117f62fe86dd0b6126b651c83909187231c461462d8f8618b2193c7c50e321622147c28f039a182c193450d9ad214320bbc177166124960f387c304ee099a46dc9dd084121ee1fd84510da51436286887a8b8f277421144fb89f6171a2bcc0e30e010ff60f8857907f922ce20281cb115b3b9c1ff8ee890f71174432821290273a045968e751d1221ea1f8c9e907e11b4e3698812914f3b9c774840511b611e2445c64b05dd1e762c6821b04291c563ce871482ff05fc55147258f3a1e940e646c78196031c24986d7179a1b4a312cdcd048e373a2a1c8a10411137e24988a70c1613765ec86d68227044c2c643cd95fe0ab2180c68f0bfe148210cca49149e08d20bbc30103ce2ccc26e84d9023e291c5578b3304320c040f384d909ba047c52381d90a862cb427081b909be29ec1cc895b12b20aa420f83fb118e189428881770cc20f32312c8c707f61e7c57b85f5869a20422a1c4df046e150a180c219135a138413b826682830dfc180413d828204f2292c295083d08de1cc88ac8433047c2928b2d0bea2ccc312872515762ab45288a4f13e225644ad83990432195c06b868d09ba136426f84e114f6275431e889d03be235c2cf825f046e2a8c36381ab0676124c06a82891531189659985f512b2256c07180e10d1a13742878625165a077c104889d090618f2392cb3313e208643d98af70951149659985f50732137429288d703be205c44e41a183421c940e645f59666086456e85698f66150e57b86ea86ab0a5429242bb902e22c210cc0e301c21a3459984dd09b2137c53d811f04ee291c15d81e70e0207840008aaf0732256c292859f165a097c31289f115ee12a454b8a4f14a2086215dc9ad0a8a219c13b811f01c6038459984dd09b2137c2708a7b0ad20e644ad89591552150c59682bb032e067c0c5858d15ee0d5446b80b51166167a2b4c9ad0a8a138426e811f01c628bc14a858d033e1c840ef837f01c22aa459989f110ce1364523868d14f617d45278a51124a1e0c3c5860b0ad2151413b811f01ae1a3410d856b13aa027c54c81a10db6124c3cb8aa68ad311042358af7038e1da43738147039a15a43308aaa8beb137408f8b3313e21364523888a8433184c2fa8218955f2bdc37548b384be2a5a15dc95912b6082430c82bb113a120c2fa88b28a8725644ad839909ba136426f84e114f6150c29288d703be163444e872115212aae09c8388954f1e740c54a2f935a151426c84dd1666047c523827701c6138453d8a2f165a2aac5288af713261bac0cb819f0f8e1f140c5858d154d2aae26e8b3313e2136408f8a4711152a9e1aa800111ad28be27084dd135a03840718aa9166627c42a2886709b2047c13b80d70d1a137c53d85430a4a235c2c68721155629443c1860b15ee1da451781cd0926194c5534aab93e2136426e811f148e222a554c4bb0b6e1892553c9d51533247c356860503091ef654c81cc85231eec3de88b084eb09d4148826c954b285c50e8b3e952f2a5c0e34aa3965a0c145e6859694fb09d4149826c8c7b184c31e47b18f620bba3f1c275052609a23f0c3f51d791d563f187e114090ff60f983fd0ea929c6390842e8b8b17141fe4a478af6125a4d6cb3313e22c5406e488594e2291a109ca71110a084a2afc9ad0abd089e4428a71044d177e4d685de881726b420541fb910a07ea139c88514e209ca299c88514e214ca20ac88514e21052286c8850a191bde4428a710ded0b7e4428a7105bd03e644280f888bb29c422e43c994e222141e445cd94e21732005ca71001636846db41f394fa07ca1feca7d07f92a864d68eb4953f29c46cf4a9d94e23672141c9ad1d6d06d614181b503152a6e4ea86050d4d2a66596889b0c5e2f341824a9788be1c745024a9586761bfa549c8a5141d2a463088994951f115406f841e8d471fdc3514a8d822a1632437caff130d1f5e4f387d6824b04942c642d381b6107a159ca71135a2214159855f12320b4a2e3ca7d0b8e21ba545c4591b712a266ec8da50a6115fe4f8857e8be7181c2f945398a720ada542c9f101b92a0608b89d894ff047c4ec49199cfe) (q (ReplayFast.packedGroup 6 0x22a658a88a88e171d04385448f83b209dc2474b6784be22941f14227844e248a5b2cef108052d8e39082009513054c54443bf877e2cc252bca7b0a1e281438d49419662047c2404641981a295a12ac64112820952187c1c5061e058c49c48e9965e23a41e0473b9b5a371c39d4b61863e103a5a0c61b0c320a32545c68d083d2a2627a86229097164c1f543c994d629a40c5422785820bf46b98aeb1b5e0f244258226942f114414a8554929724c44a549f593ea3d723cdc0910f3527e6400816a9293194c2784363965a0d8c5d48358927f20fc2bb809b051224fa3dacb330f861ed24a1c289023e0612210c7c307d90346068843706fe1082468c1e31121169e0f3889087cb0f941fd85a690af0a1442b457191ae1c1426144ff89fe15c229cc8c714d613d4504445d95ee19843f9422785820bf46b98aeb05ea11745448da5082a089c545853890d713d443546418d86250c12a44f193aa180c352411d96c227e204bc949012d016e08e805a857b217c320428b89e20a2c15e479b823e23420edcb33067a076a183c307142d0d9619e89ba810f0d94043836088270e4c5a04145828a1fc420946a185261a821bbc6c30fdd0366571879b06ee0364312853c96c32c54599432d95ba0cb25afc25f14852d7659987b915ba0ae202dc23d00b6072a0edcaf50951043e0ed810e93f32ccc4f880dc929b275430183ac8e2305a42744097929a2cfa02dc09700b508ee09f81450fd1047611d811c8de31c4437844df89be3d72169c45505a508463018a69147223d208ec11d042100d602c8034811b023411e49c187321eaa368c9310da11c264fc870885730ae460782348587375c1614247900e27041234b5b93ee2952552c90315492d6646b854a96ab19b43f64b538862112421249a18e022682539cb330f862bdc5394b5184fa0df406b81e711811dae00d8019003a1daa5a7cea3050514ce6698ce70a661b8c2844b4d91ae266a284c53d0aca14225a5c31713352d2606b86fa968f13d459cc2771671274e4e98a54968b27c459d4b438e3e1b64592c7e7164a1fba5a0c3170b3d1be659686f90e862aa259dcaf70e3e0e8444786d9164b048c5924b39823e062a59bc727166b10044644b2b8f4207944de40af812202ba180c8c70601151e0ab829486570cac3d18546965311442a64b27850a2152592ca0d0dce104c0e64b2384fa057442b899a894313d408f857709412ab64ea8a12857b15cc55641f383e60af258bc7a9162d2c8634682890569110e59689e70885226659688a513ce226258fc6170d212aa619d87bc8cab19545544b1d827a1fba15bc0c1056d02be19180af0c112c5e3158a93965a0cec317860d0685279614b84dc9223217c58b488582ba267a3fbc9331d1907a60f489bc8cfb1c4c3fb867c8dff2cb419d86c10c1e1bfa3f8cbdb0fe103fe6dc8da51ad2334c442853101fd1e6e7408b2d1cea15747448e6b06e22b8a31dc63b038e185c42d836686bf217c1af871f0db22bdc33087688f331c7c37342dd95ea2a4a158c2b105b9157e22e85310abd11ee325847a8cfb1fc45ed867c8eff2444491452b8f321e6c59f40ff8a7a1dfc20089e519fa33ec29580ff000a1892572c0f905e92a967468aa19d46273a441c14f11052a7e30c88630f6d288e735855c928b35a46ab8ae30aba25141bb8a22951336946d6852f15112a767708ef28abb14ec5718aa10ab23a042ae4a23956e105429e45099b4a105429e8a8b0a1127966ab853d0a121c9c464cae51af918f6305878685df02ec05682ee8c5b005400689e48bd7210431645df91921a2431e45d588de07842f542e18baa0b8212dc25b05c1175e2ea85d68593096c2eb41f383e60b22158c1f305610a0e14185de93d30a0c76649cf85063b2a066c0cd153d0b0e6f882c2938b362454e4851962a27a20bfc17f16590a465f982908e1b26fc38642c5858a2cca159ca79056515a62b48b328faf1f5c59647e1819e27123e7c749139d16d605685b480ef008400e80768f6311a40a984f5101d040632487b081eb03d4080446d88da1f3a2f3c8c90bcd1ca64ac872887030e0442844538fc2114a50bc45f163927d65528f5e91bf19b446f47a795fe1c743d343cd8e3a0f3237bc14f13e9142637b850881b7036c7ae44df942e3d7a15bc0c309bd089e11382b691e723ec60188f289bb09dc511410d892613740864b1d947216a40e34b1b88ba14ba58cc531156e1172248c30b09212c5e308878287fb09042de42c596162b6416242fb8a6a0bec1fe498795fe228c4f989868313062c5a88188962300fc3474aa19d422a82425c5651bad0aee1f482ba8b0f2c2c533884b0b0d0fa643183e8893f2cc424f8b77093104ae0a6812a961b222449588fa92af2ccc58a8956961318ac36481cc83f32f5c0fc4b0790ce1e2a0f4c1e90f412c1641182b48a4f3d747af841909ae1354293489b956e09ca0bfc89b02fe283a469c8cb04cd134e4698b0509a513be36189e309dd22166698d5711092c1659682091607228444c4a15942a208a40aca2110290df606b837c95fb3a245714af18e0209c2577c8c7063e1eac5964a89951211646eb49db8c2a061a1f4c71913b506ae1bf80e707d105fe0d5817e8d77140435d4aed9bde0b0a223c6d30926111a575cd8715392b9e0ab812e94630a545184ae58766) (ReplayFast.packedGroup 6 0xe7e5968e7f0ab22bf21adca8312750d4e1bf8b7a8143113405042ff87ea2cba15ec31b1701098e3e1856e84c329ec508425780562cc203cc60d146101d603a80790315064e0e686a30cca1fca092c06308e1042657d886114ee0fc2082c11f009500ae071802b01c227dc5998b1509720582051c44d15990286596830b05fd01c628086230c3e0d2401d818680572ccc092802b165a0c6c58a89f102c1014e4ea8352805700ac58a8b3280572ccc159811f04c614e453c8261024a0384029802b01ae105c18f869704ae012c0c580a1063e077c546872100e2217c3e78619032622743c187150f0a0f1440f87a5013e0ad436d8aa88143235c304839f010626845048109020a27c45338a63092e207c15a8457136d014e18f80a08057014c01540a1863626843a5405381ae20fc092841d0f5a105c13182610d2e095c59986910142014c32b847e80a70ba4556811700a5028609280e1063e235c30480831412047c535849680a728bc15e853908e100ae06b80e1024a00ac18f826304c21a5c12b8b330f86014c1308b3301ae0494131869704ae02840518261166615dc092831f04ae207c4d0890f0a7229fc1dd83be814711fc04f864b15020e7a050c5771666049420b841d05d22ab42bb87c304c6095c1ad4053965e1a4408f820f00c6027c050847f0146207c420804913420c4c487853900a6010c4a146918af60ae223fc9ed153614e442a439f81c20c7c46b8609000221e21adc2bd0a72047c03d420189e621a2095c4f3101d049659987c30e960804596812b06b62cbc4638b1504c6098409288d712822682092c731151a1c8442f8124840b1d4c2ef412b84022cb434880e101c6231c1ad8b2f04c6098423f8201165a1a4458a826304c2081441287510446000446b812b022a2a3457b839f0e421f043f387ef14821d52102c201165a1a4458a835b165e098c130869704ae2bdc4db8205123911fe42f874b0c6618645b1847f03651d56450875496c72cb44638b1512822682102c8c7107e29fc2de811f040a29e453048bb92c219a2398ca8d02562bdc5b1420186b62cbc130869704ae08040b388bb103e1cc453f809f056922ee1ad8b2f02ce080458a826304c21a5c12b80d714fe027c08f88bb13ba1aac27a857e917722ec226842891770d6c1bf8b2e840308041ad8b2f04c6098412b816714fe15dc08f85bd040b026c2bb8a6b14d201ec16a820488ef29fc2bb811f0136012c23b420195ee098c130835b165e2e0c46b8a8d0e420454226874b0db61b7458a82570402217c0b381250aee16f45c288bb0bd61f0c01e82470fdd0806131826106b62cbc5c188d7151a1c840ef86770256080451c8640970b29ec4f8876891bf1f0c46f455185ae15425c1c2cf08252e0622688be955b2cbc1bf83ee9177098c130846d1176235a553c4f302ee13a243dc44d10f62cb232cc8070cb127f655381ca921b1134214435b96662c54542418d80762432092c61913f900f601e835b00aa0632088c111024922ee08b88ba90ef071c43b8aac96df097c1788a189173164c45c49f3859a167a4d8c7ef02461f9a3dec2770c3919ce380898289e319cc424865717ba13c22d4c9f30b511b2633289b113510916596862b0d9209143de491d8f8624725b6c15b133d270e54189c284d3219c42d826888ff1c844fe447788ee11fa58fc3130e212bc60e680050c29295613b8af0946324c41a141b3838a12e4546411b8366046c0c7448196620b3c24049fd95061e0a37ecb2d12621bf24fcc25f06d926864f88a7914a92636597837f05d121e64f88a7910f111fe59881cb08fe2dba099c6ed13e903f62d8813301f91a464fe824f0c261a4247ec5931461029630c8a870695022e04580a5092923e659884f508ed196e47c88fc8c8b113c0e04285850a1cc20c4c11b03660622146cb33071e126a0fbc6450cb607da09ccb6d0519049e09c81270fd109765c8825c92432484598480581ae2682387c7c313191b36366880486cb02e438742df816a0d92113c2df044d036606c8b2c82cf1ee40b34691815a1a42174c2e9165d070e0e189f8928721044a14145827e051215ec68b05792ab63a48b1e8cab19545974951955a2cba2d4c9510b512b6e599856f181608d2208c41116650b1e18482c68fe31fc43f7410f88ea043a123c80b048d1c264ac87088b0f2b6c2c345b993ba16e24b2c96516652dfe00e801910e12a66011801f10e1191e53686468d571aac1448a9896fb16442c1806896f70d24525407b893a01ec0c54b79862e0c7438283170e0e232c0974b5794d21ce41de406d810a00b4036479d9662047c280854888431084599425d84a209743ce42ff85fe0d66596835916ae0daa15cc2b9166526d659782d708c907ae4da89e103d5059e58a8166831b01440c64941966215dc59882cf128113ee7b08f9709f52dde25c867696eb24c42cd4b73886a10b40344b71886a10b42634b6f85aa127a490c98b1242072a34ac11f0aee1a5453f44a188d2072c23f82d5094109ce43882728dab124c0e686630da901ee025807a96db0c6c5964a95966211a4263836e90d711a418d886a8e5b2cb45418a948e1f1c3c39648f9978e23e2348c8cf04461a424d0c27913412dae380854496d30b3c24c46418c822962174c09b07e60f0a163c2e9058d0a36596844d0519))) (q (ReplayFast.packedGroup 6 0x256c23d408d8af616f4046872280b7227420f825702ba08244fd871b0b1229ec040875d1076279458384dc806300c411c80ef082e2cbc36d89d512921bcc072826e806303bc27a80310472105c597831b09d205dc16c87110e7221a453d8b3313e2016c2268249082e2cbc4ea84f500621c44077805b0472105c597831b09d205dc4348a7b166627c4226829b09ea00c411c8417165e0c6c274817705b22ccc4f8800105ce0e4c281860314d2205c47a8a4f15c10a6e07080e3038a077c38280e505b21ce4597860314d228bc390829b06660c644338bcb02f21e2414487950f2e1dcc4f685b115d2192c50389ac86332cbc40b889d0e720a3c1c2835b0c360d8c12f87291416071c0d6864b0b450a6e39c84dd07aa15e2124c5c704de0f5c433828f0492180c534837307aa192c38e821084930cfc211423981de13d40188711082e2cbc226831b0e9e05bc31f823901ca235c17384130a060b644ea86030de613845348a7b11e60eb41b5831908fa186c29142398c7e113418d841e823b164414d85130c8903be02d831b01ae113420f863f04f2109a02dcb33082e2cbc58a8a84806311cc23a88d7063603bc0d484b90062105c59785f909b204742e6885f14f627740e7823713ee1a4c0ec805b082e11cc23a88d701de06a425c831b13ee08dc01885cd0d26076400282770ee9016e3dd8735087e10c43148279053615ac3ba823905c6141402d8375049202d239ac68b0de51a4e4ab8b2e8b9b11cc23a88d701de06a42e68b910ea11736239847511ae03bc0d485f907ad047614b811d07ad1366239847511ae0c6c1ca40ef863611cc23a88d7072a0c6c239847511ae113420f80ef13ba027c239847511ae18fc137860306e5016e39a831b14f62ccc239847511ae08dc4fb844d0a0a29a41598b1514c217344d688cd00b61a4c4284417882e132c226831b08ea235c20744178636132c20b8ac70bf215dc226840f0056235c08b825d09b9105e534898116660fdc20b884906362e04301884301ca209c35386490e7228e43ea84d90925210e226831b081d1c4618d85170e2120f61a58aaa8f77217c39a828e8edb219c42f82648af3219c147403182e200c20bcc26d0af20f5a049c61502f20b5404984948e170c7c3854769962a2a123a4c3970726058c599837f165e1f6458a8a8485830b0457589c51366070a317c0df053a09922a7c3fb08490f1658d8a290b6a11641e241dd886e077200ec44d003a0b8c1a943dd8a9e0f742b745cd965a0b8c317452b829e2792195c9af0a560caa1f7c74912210f166dc8ace80bf2cbc1bf83c507de017c0e542c39b820b0a02dc27903b220f440e869100b503e607c8aeb138a26cc572425b8b9a096a238c7bb08e107ee20a81fa8eab3a944e747459d4a27a2141cea505051cce75189e88e0724cc74744639206118a2dacdd9124503360668db08a5f03346d9400b819a002a109c2130a5d14c610985308a5b084c6d742c1858214b217ec2c105f903e607c852c816b02d405e80b914f6133a26cc0c709b10d0e47483428b53232c421412b88d204aa1a7c733069d105e18d842a86cb144420b4309861227ca16fc0bd06c9066e3e282de829b066c599412d829a04b22bac95b0ae90426589810889ef23342d444d98f2e1c0c3b6425b8b9e096a25bc8c70c65096e3aa825a87f323541fc441581f20bf21fcc6130b690ede6dc8565077507263368aff1395046e280811a83372c544f887b4814f15ec208408182ba08244fd841f03be235c05a8a7b085227745458b3109ea13a40bb82d9076e02045a3819b082a029c525870d105213dc46c89d6814f09dc4fd871b0b1204840ae8a7b082a12dc0ec84dd0c3618645e5827505362cb418c878b05ce167c28284d90392292c561804b042a029c1fc40a58e8a217c052450983f2091220ac863167504b609685b68697105428440fd93aa03f2075c34b0e361e2c075876882b313d40ac84e8826b1c84546410b821604d43f645158cca269439841c18a2a070231dca870c7506ce0ac81b291172da459840f58bfe03d4352462f965a0dd41b542a38026003418182a28c1f29ec5a245a1965e254c2d0435190c61c641a8430f838a00dc18745758f8e222a232c9d512950256597809508c90d0e1e183c113ba0b6447d4287965a0cec1a18a870c1e18ba0fac575050e10d40fa459591c2239c2ca486187f610a242ac33d1665210e382812f0389209e41386ac90772bdc4f88a7b0e3e218c2208b25041220ea420c18b14d613d4439482d905a20ee305878e904b29b45318a60869f1c641a743bf93aa0efa407ce81165a118c2ee8aaf12050a06596844d05011fce0a787d88f9f1c7c3c747c195f22d523d6c4510726107a2c0c9f111890c6659682e706320d82240cd690b0212023aac73b15d91d4613b88d28233277434f4075823201d410a45db80562cc2286c50d0a61176641d8843167d118e2ec85db12323a3217aca871325070e16082f482d724bc49681c308c605aa398cb2d118e1b0238ac1bb0f1d1a5e304855489132c0c59644819ae62baa23fcf5d09122cc2238c1df0b120714090848081432cb40108023014104ee09d8143085d108618d8161962a27c40b0441d83ce1f0c136441794f6143c49d8b2c87e32ccc58a8420877f180c4b14201861a08021ddcdc51bb5) (q (ReplayFast.packedGroup 6 0xac41ee85351eca29bc7a684c701521d9407d462184fa053c4cd80330e550b0e59689e7058518563d98af7095117be1bf885288df11bc28f86350e0e253a2f6ce7f1cd628f420185cc8aa3178c76385508bcb14fc46145d196662b7419680d70ad208dc18e83170e0222420f8c8bd1e8212d43c6853507ba07c22e7c0d70efa2242277c37b04ca13ba2e6ce7307d60ffc281453b85ee3b6c45e8f41096a1e3429a853a8b8b0dec1ae84ee89f324d45994275947a3b4c10c8e7307d63a241bd84f914de0bdc081827507fd170e53c86190412218c3e745c187f6153207dc2d901f5168e03c85091525001e42c80068b431b441a3427b84f607322cec53d14451646463872e8b072b8c067841889b3105c26c45798bc6154654e850283e307c40f941fb8ede07ea27cc5f109f113ae7a082e509461e3420b84ea89df17b4081841705ee29bc277453b87ba0ac40f8c1f10be212ac1dc8f4c8a5b22f429a8f410f19148e29a8ec7156a1e32282ce7f165a15642ee448789163b6c1bd84870bda0bdc20b8a6f09b307cc7b284d88a070dec17b85ed14de13e620b84ef9eca13ae15884d98a6a0f72172c2e50bdd12d61728f56895723bc2f744a391de3d5a24ecee11de9122e76f85e4890f3b7c77a400b8016174223bc00b0b9d105e7cb85c287bb3e5c2e243778c560dda1cfc945073d05ee1ee8b32812705ec049437588ee2cc2195c8e506e90c164d5832a854b164420b426f860a2cb211cc551165d070615281c080f301e4596402389ea08e200ec023003908062348200814302845964213870e09ba0fac4810425066e27c81f4817302e40cd426584ca0d72240c2c10a5907ae0f581cc88ff29e4439447b918e073419d869c83f707ec57541d78a02075a201ce6b08050b0e37e86c0845736e42b282c2826704cc377822a88a70c8c3d643cb965e0b3c31083cb078d112e3e68326888b13cc58f4417854a191213ac40504e91046351845c880f39ac5968e7f0ab22a92201ce73073d0c164958893060907062c881c087c30f8459643ff9da6170402d8ede87d73b4c2f285e11dbe0fd475e805e87cb29ec3cc405b8e66016c3a243e18676294c0e643d589de2cb21e1c76b080a22b445985c90c2a0624498818714d62c421bbcb2d1ebe137c20c89310dfa2a8c4f18a0114060dda1d4c45112b90d7673f8b2d0fee0d72050c2e301410dd65968b6707c90da6226836886c7231c4d040d59b9e201c6e640218046008406a40cf817e03044de401b8196033c4de40198032006c06a435d8ab22a821adce6b144614ec3a240e581ca100a043c0870c290c662268318868f2bdc122433396661b8436f83dc865b1a2c599883f0f7222a218cc31b081d0ab658d81dc800b00144ed40679eba11fc06d848700cd04fe4528a79141e04fc15642cb966627c41e6828c85730b6416b865a8537274449688f683ab2cbc4a981d485071d045348b1514b109d606a8ae284df0c4416542658fee086202fce7300bd0976255849c84af0c6c38542518056107a0aac15502a62682124c7070f5508f63b48b3281030c6c5bb405f8e060202022c04500bd08e6535835c846b29ac27a84a2845b36e43d9873c84571bb420c86f513e90866550887f0ea9077622c8a2883b736941e241d785ae0d1a0eac32d165d06761db8da50e75047630487b0822b0774597411193ba108a082c86710ba0992077caf7075103b6371853081d713d402540e59da6114a06ac7a1123502ae599895f1129023e5a7805b050501a6597806916e6101c1e1408d858212046ab408195421d5402dc9191d11011e13b81048063057413b8270804b0c6c22680470bb6103c59980470bb60c6c5978237006227c40ae84f5023e171c02d81d904ee09c40c2868b0c0a02041c98397011a009442b80ed0366086c2b5402581562ccc02385db06362cbc11b805b006227c4046841115ea2c0427a81d902ba09dc138811f030a012c040839707261bdc2e3844d0436087411e81b305c600941f083ff011e167422283630c96221c0528876815715ac04f86a71042207411a408d863613d4018804703b205742ed827704e2047c0c2804b01020e5c1c986050d16171c11b844d0af616f4107821b043a087c11e809f01da06cc171808b0d4e073c1f08821103a19a40ed40818bb6113420f405b966627c402385db165e0c6c11b8956808f05740238277084d011e018815d03b209d44428b3313e221ac08e84f5089a0c6c07180e501c212e453d84eb008e132c1bf88ab0366077c08881150e420234040872104a208ac116804b096a0d2402d408184da0a2413f80e70102160c2258b3c8103020400c8b81102e03540558af505e6281439b81c6815706ac12f8a0b102a0dba040c4b515ea28ac502825f07d602ac040408d822a15dc12e85448103262c1b7405b95ea2b4c1f54047806222140ae80e101c613d418d84b909d22cbc0bb82d909d62ddc53d80e503b209d459989f110d611345c08817008e0b645978add0cae284c2d0829112b60e644ac805a808f2ce42a28277023e219c0c2804b0c0a0d04021897911e6011c0eb808d01de02040758959113a2acc11c40eb965e22040ce848b03a9020653d808107320ae410c8a3311e9020640b8249017a02043a38af501d509260e3889d1472014c51982b88473082407540ef965e) (ReplayFast.packedGroup 6 0xb0a1b6ced307fe122c28140999e823cf45988f4d0a4e02621aec1cd0daa198c346858b0739084e32588ba83ff07fc109433d83c2078c4b3873f03890cae34685c685cb05c407183d683bb3d040ee4023965a1864541802310c615d43848817099d0b0e1bd82f714de17c428184171eba3d7c15884d714420f74453852c857f0ee42df849d05ee0afc2b180f8857f3b4c1f585af06f62d9427542af93e21864541802911420912156c9670b510a861cd882a848b1c7c4318575132908a6220821f016e015210fc2f508820822109cd6904250876534894c81db334c076421b95e616aa109c533166a14f2101cacf03ff1c9c29e41f182ba09dc2bb84f500ea057413b811f008e018c25041dd896a0b9426c41d781f60624156886503e904961bf83a880db1b6c15a40239666008c3e1806d165e2cc42bb862700462cb454180ef0e3e218c30b874d0f0503be3e38055073501b6596806d0812355c7b681dd165e2cc42bb862d0046079c3a88001102e0e6a02ac8a100a901b6597806d00fa00c4596406d8046079c033c277057d015619e8029950e03ba011cb3300462cc40158028807714b41ee402980463afc6d28cd3011a36b417e80cd0e7635a46f1825b15da14142058029024a355c0e18b2f166215dc3138f4d0a02047c3ce807d1eda18b413b8d571e7a3afc6d28cd31df6037c2198ce70dc607d40c4835d08863b4c1fa837f0916040c2818067008e00ec036818300aa075a092cb2d004600a42048b2d0c322cbc21980e301c22cc4279831309721524541811711ae0c0c109886113f100a60118b2d03e2008c5978b310aee038407184b9005213d408f894102ba09dc24b870103660b5409241f19eda10246ab81dd9ad2334c0e18de31d7e36940468dad1df6037c67386e303ea06242018ec71d7e334c17e8da5019a023439d8de315da101c12d850508163cf45988b2f08863b4c1fa848b02060b6c29d418983ba03ea03ecb310aee13d408f894102ba09dc3168047030a009c25c8a2d0e02125c03e806311c500a60188b2c80472ccc596802916622cbc01182d70aee1e7408f86270a0227dc24a840915062cbc16b857715ee1c7c21785bb09ae2b2c2a9874f008d0256597838b012900a6014802280631c7c543861910c60e12014c141165d008e5998b2f166200a40118941165a2a1c2bb81d904ee18b45688a7f0062087c10e821b03661864192837f081e0e541fd83ab16ce0db20a2c62d0ea1041e77d85028053008c5978029162a2cc408f827709ea0574345893d00962d1c42d8b2d15061c7c57b888f13621d2c38f885b10721b641508247127e0eca014c02300522cb452882f481f3178c45e837b09d500a65978023165a2a0c0ae8277005227c407788a115ee27c413483ed07422d0c08382088053250459884f502ba2cb450f82d90052180c53483ad13ba266c192839480532cc42bb84690e4613d403b862d04ee250408f815d030a0dd403d870103ca026c014820d04960174035846904d2056425284a701f22cb44638a830d0a08a43f887130e6103e65138bb107c5008e07c8b3303b22cb44638a83165e2cc42bb8409023e09dc3168ad114fe018c0c4874b162a2d6c01189d3059e0b540a24189965a09dc598811f03b2231c5418b2f0aee109c34087510e9e22dc10f821d059e0e1c24b88990c3201b419583ab07290516465807a81f32cb475f85591cfe39ac66982fd1b4a033423b808d0e76175c2ee840b165e36b46b48b33081227c46ab84b70386378c5768a3d01f6100c76381f11d7e3694669808d1b5a2cb459984091ad2355c0e189f1096e378c07d82fd019a1cec5768b2f166215dc316827715ee1c7c4638a830ab239fc73584770bae17742058b0f16163bec07c82af0d0a1f9426681890c6a056c13483a1028a14520c4c2771662047c463857709321d9444582b91196062207ccebf08063b1c7358e731cfe28f45978ed307d60ffc1fa80f883e315fc3a3874d1ce63db479e8b31051a3b4c1f583ff1df60fd476d837b05ee07c20c4c16b118103e617b8f3d06f63db45988edb01f222f41dc84ea81f30bdc79e837b165a2a0c7b68b311e9a1e64506850314de3d742f884d5082e2adc15883c501f103ee6dc8dc114522cdc1e240f987ba100c291408d85fa0232037c32d00de053c4f240999ea20262054c2090afd01be03780d7089a15342e88b2e80df2ccc3d9832d165a01bc53c88c701522b742b483991692155443385a0815301bc2f78b2e813312ac27d4085832a063a037cb2d166601bc4f88af7166214e43d9856f0af6185459789b904fa053c21b8085065a2ccc03789f1165a29e43d98af713721854597831f134619d4341886707f62c5a042c76b03120262037c32d029e035c5a4837d10ce02a4042806f01f22cc431040f996661ecc3158b2d14f22bdc18f80f916661ecc31587a9165a29e418f8315052a20442a540f98b4609142e08591165d02a659987b3065a21b45a488670f5218ac4de8b2d14f22bdc2b28db919ce1054005829f029e035c3f1837d1df62c2c587831f1cfe09f46f180a9065a173a054ce6b0b460ddc12282c310220b242e08ed30bba2cbc75e8add0b22102c2b48d57073203e459884250b7214bc1e1843f08620edc2f08f3d15da0dec203810305ee12ac46881e1040607fc3048f6d082e))))) (q (q (q (ReplayFast.packedGroup 6 0x594072801b166203bc0c48b2f09ee03fa0c4c577081e18b4236831d0e021d420b2c0e50036261c53d866b08820e6c0a4c209047d04be4c380ff8cd6205c1cd40fb930e0e6c0e440e59662008c07280fb165e11b42bb81d904ee18b42de85a911960884071827081f7006c2ba881710c62cc44a981d909ee0c1c1cd82a10f4e15ec1fe40e580362cc44c380e5130e254c4318575102e0c1c1cd82a10f4e15ec1208ad081cb2cbc2bb8817073607241208ad08147178c45e837b03b9023653d890880af018c03a8920807b2cc42bb86268037006c599401d9b4a149c20c8b7f0405006e00e80231b4a334c0468dad0dc605946f18149007a36e46e0801b0b6a1434673805701c9006e7b6801d0dc605940a4803d10c6006c43189f114f6110405140e59b4a02346d68d691aae070c07d401b8046334c17e8da5019a02346f1825b0e762bb44078e810fee0b0c6dc8b3107723cf46b48d57023e09dc0e1801b19ce04bc1c38b2f1d7a39cc7448189024d006e6ab802319a60bf46d280cd011a096c39d8aed101e3a043fb82c31b723bec7698d690a1a03fc4098e7500b60ffc24582f706f612ac20b82b107ba14d47b284a31e8203940eb89811cd62aac01080190036189444d41d7965e3af47698ec71db6127417b84ab082e0ac41ee85351eca128c7a080e5117a1014456839d04e5062606c837715c5049e79e8efb07d60dec1328e730fee36e459883b91da63b1c1ff8edb057e0bdc38f8af70956105c15883dd0a6a3d942518f41117a3ba420288ad073a049c43881e90abd03fe6ab8db901fe07fa01ec02319a6059400e8f6d0dc6052401e81d90b262cc4178811f04ee06244b782250b9506264318b2f0aea205c1278a7b01471ce45ab8a39064e1c643ae878a807b076422c8b3107720bc417e8da5019a02346f1825b0e762bb4407844d1df63a047698f3d1b5a35a46ab811f04ee29140e1837d19ce39ac0eb8a3d1ce60b0c74483eb073e0dec1ff805b05ee12ac20b82b107ba14d47b284a31e8200f45978ebd1d8e3b6c15f88bd1dce3ba420288ad139a21c40f4883c807b09dc08f8593089a15dc236848f0c5a028c5bc88cb0079052666982fd1b4a033404681651bc6096c00e873b15da203c74080231b5a35a412e8db91b8205246ab81c303121fdc1618165003a27c412e871f14f62bdc3738a0d0dc63db46b48cd31aae070c13b8b31023e3a0417e8da5019a023439d8de315da1fdc6dc8efb004608a4673812f070e2cbc75e8e7307d60dd474482fa8453355c7408cd31b4a378c6dc80230a1a08a413b8b31023e3a0466982fd1b4a0334046873b1bc62bb43fb8efb004603fc0978387102639d45978ebd05f108a60ff8813045105264f8871f14f62bdc4318739047e2cec1cd814916ad0bee57180d900422c6217cc3eb06e9097666980231eda0074371816513e22dbc53d8af70e3e2834373825d0e72218c484878b092608fc14789f1089a1d8c3ae8a5b01720c7c46681c709c622fc321891e85872d3c047837110f909760ec82fd1b4a03340468de304b61cec576880f1d022cc46d68d691aae047c13b8a450386339c0eb87f704ba102c5a78ebd0042006452e425d9b4a02346d68d690386075c7a682fd019a1cec576844d1df63a047698f3d166208a4409834b16fe2a643a188b306a6149c2f08ebd09dd08a617e80cd011a1cec57687f71e9a3bec79e8b311ad208a47398e751cd60d2c1b8898116fe2a643a187331d7a22cc293855084533d3477d8ed31e7a2cc46b483ff00b6122c1b681811eba3b6c51084d709aa3b1c7648b2b156e3af41a58aab130239aa0c0cf3d16623d3417b8a6f05f217c420b82b107ba14d43c68f4105860bfc45e4165962a1d2c2bf40579662047c17880df13e229ec57b840d063e059446788cd0f5a08dc1cb839b0dd61d44465857b0e02015c017845b030212c412e412f86fe0ea2077cb1513e210843da8399151d03b6280833c803b2ccc011844d1df62a0c7698f6d1e7a2cc46d28cd3011a36b417e80cd0e7611dc6b4801d025e1c2410f401d965e3afc1fa857706fe26047358409118e175c6ab811f03860074598837f07521d2c58a857e803b339c371881704ee18b41d68de315da075c2318e7300be102c245810306f60bdc00e82f1077212ac20b82b107ba14d47b284a31e8222f476d8ec714460d2c5bf8a990e860d4c55c8db901da14f200ecefb07ea3b4c4c08e6b05fa3694066808d0e762cc4541844d06fe231c204811f04ee15dc31683ad1bc62bb46d68d691aae070c0eb805f02060bdc79e84770bae118c205848b06f639cc7b68f4d045229bc0ec801d14ba2b442f8800316fe09041a58a231d8e3b6c45e8f411ea21e3417d8f6108321c7c43180ef08b90eb62bb874b162a176c4e9841f0d3e0b3c18e8707076a1c0454043a98aee18b406f8a8f133a0c5c0f08750873b035435488a6870f39ac2488ac90d76151c560437d92ce1aec2d4801311f904be30c81d9166200a4541802306fa15d44be874f041204bc000827711ae0e1a1c5c0e101c60ab2014c61913e22a0c2ba897d0a8600a21bacf4d1da63cf41ba8b30870f18642268a830d02109c433815702b60a5420f87070e12205c0e984ce86fb2c5454240ed959e219407643778042006c58c402380462cca0d3c1a709790dd61ff8ec71db6) (ReplayFast.packedGroup 6 0x78c0f08b2d00362cc42268707003a00842ba801f1eda293c51d8a3316ee073c02c80e30fa2290c0298a64803f2cc458a801903c2006c59681e3089a1c1c00e802119a60bf46d280df1cd6378c16480cd0dc603c467381fb0e762bb44078e81147a07646dc8dad1b82100451482c303ca007c08f8efb171a009c58a801903b204ba013c0271d7a15dc1bf840f01360fcc46b820d05ce1ac2013c3eb1d0239cc7448a3d1e9a2cb479e82750b060dd2010cb2f021a103c16788d6803b006c58a814f0032078c59681e116621c1c226801d1eda145c27a815916ee2ce402c8086803b3a047358b151bc6334c17e8da5019a006c3718b2d166200640f081e30e0e03c467381fb0e762bb451e80df0592203c0ec8db91b5a370422688bf1df627c457b8b8d03ce3d3479e801d162a00640ec812e803b3b4c0138d570c0629a4010857500a21b6c37989490ca61d643b3801d1376014c271405194f61c7c3cc886300fa2622010c14f023e2cb42268efb1d022cbc75f83f5081e008420585e30206235c28182e717063d7406d8359090a06dc028818e82b32cb45348603089a1c1c45f8a4f147623d416c8147165e15d40298159083e0a540e7805916be291a0acc0e311ae12e41aa41478e0e113420780e3115503c63a48a8e804f1b8c6698ce702c9006673586e31e9a3a04596801b1e7a2cc466982fd1b4a037c0668de30592047c13b814f0a5618bc44b826d14fa36e46738b0f16161a3407080e310ce0a7c0fd8efb1b5a1cec6e08aed101e28f40408f6d00320794202840100c628a42bd85770ada15cc1618e73165e3af41bc8e8900422b8c2f18ec706ea15e4336895309ee04cc20c86d70c0e0a8200cc01b1df6053c3178ce70a5636e46f18e6b0dc6334c00c817300323b4c7408e6b1bc6334c17e8da5019a006c371814f0c5e339c0fd873b15da28f406f82c9101e14ac6dc8dad1b822cb45988efb04ee225c3468b0b161e27c4226811f0c0629a40788efb16162c3c598811f063e293451b88cf119a22fc1cd80270aea1bcc51c80b913de1bc43b3815881e305dc4ea86f3077e1a3c0f480f1169e28a47398e89028d05de7a68e81165a3cf45988b2f1d7e009c1fa89d9081600844e885e30206027c2818f5d1ebe137c4fa8a1d108e2c120b9cd5702cb0b4400141598bfa0732013cf4d1d022cb479e8b31165e3afc1fa89d9081600842f18103013e140c099891e803b180c18f8a4d147222fc05c876706e5006600d852b025d000e7698da503ea3a0417e80cd05821cec5768a3d01be0b244078f4d165a3cf459885310b6a009c1618e7307d6036c74480030032036400e8aab07fe3b2476d8180828f39ac7a68f3d166227240f48ae30b990436597857701360fcc1bf83c0804f3a0451e8b2d0b6a0b0c73980270b9903c66e68dcf0ac21344406825281172cbc598808b05aa0f1a032ced31e9a3cf40328b3081df254c4b2406587fe3b1c17b8065090d03a620c85fd108e21344fa40df819a11da051c3050f0d02364ea86530db61aaa032cedb007729bc7ae8f5f0be2135c5108417114e00ec0f940579ce6040c74482f715c62b7c05140279d120362011c57f0e7209dc598811f0e8e1d3c53d89f10aee110438f8af7015228e45068173046a160401140258afe1d1c3a6838f130e126c3e380a88047011c02b401b8046006c013802501be1ce45988469063629a423680e90c06218c032831917021134046868d01c6038446b8b410e0217e4517881b0e4203c451f838481d30c6c02140df966211a4287857703e218b44a0815903c20c8203fc8630e3e0e1403ec60b1649009659980250046006c0138b3100fe01f418c407f86360c6407080e310c6110438f8981089a22fc45581df14f60e14308846b038e051c108404381be115420740258046006c0128b30804f2ccc00d804300460c6c2268b4110c6009c39c86b280cb11a4100816f0636113431f841f0612235a030c2891469012609986390a4d010e00d8b2f004e29ec57b89f10f321ce438f80230636218c147878b0ca61b6c3af87610d5e0cac35240278036008c013886b1661009e077801b16622cbc01389f102ba1c7c57b857514f61b9c5028a0d114601244a989f1008613741108ad1048a15ec30882a0809319b457b886301fe08ec0e384e3021a03a411f40438e3e2bdc3e188df014e07241208ad0804f2cc400d8b2f09ea05740778047168e047c13b8185004627c413b815d0e3e2bdc2ba886309ea0c6c2268a7b004e0c6c38f87c3004a176c1f7835f046e20d41034027808609dc0ae81d9084e137401380e1045e08c411989690365010e0a28b25124a107401380e100fe12e415784e90a2605dc15382ab009201940218061066214620a2c7a5157d044e40b830681df006c598802310d6006c597802304ee057457b8a7b13e21da407785d303ce078c0f084a9064229445478b430726219c0bc40ef83b20a642a240e595aa292200dcb3301ca03bc00d81c302ca2cc40118b2f08da15dc07f8817071e19b44318af904ee18b4465811303c21c1c46b844d081d044e2de8a7f013e0bbc0e3824f14720fc40a2868d01c6235c15b863502261c841c488071016213a0eeca7b0882075e51c8b568387039400d881701fe15d418340ff8f8a0d42010caa10432008400c8625145103be011845501be)) (q (ReplayFast.packedGroup 6 0x36e40bc8af71b82219c14f829300c6079c0f0870104b21824026807d039e0b2c76985e11df601d41ca841f06f6101c0bf842d0da2040c21e84d105ee28a453784031eca289404c4063966215dc31682771282047c03380630d1a038c3638a2d03662054538407d90ce1e7c57b89f1118e29e41bf8b0f161601d420f817f07f621ec40886870cc20d344c788a102d6165a03ac4cb11ae0c62032c60d16e9012600d8049073205343f94049966601244f88003118e006c3f9863280932ccc001801b16621f7c345885d0f86081458a82b3150a29cc0b48b2f0af6047c27a819b128209dc075818b1512187400c83490c0a277421682cb08a213d45978b3313e2231c53c8af700920c6c33b847505a501260bf8005016607045be81bc800b231c3cf84930d56027c085800480430fd42f18180800b0cec1a14003800a006c0018b31165a175401d844d052a0b1c5ac401d8c061a62002cb330036053c00280490ed10016024801d00422cc4001801b0baa2cb422682f104ee047c00e804913aa147c07088d70e0e11bc000841305020b644f8800515c209b446785f7032a0f2447a402184ee0014133401d99a60bf46d280df1cd6378c164801b165a2cc400185d500923a0406687d919ce1b8c0fd8dad0e762bb44078a3d00ca3db400e801b165a2cc460880030baa0124226803b052a00845a5841e803b355c3b7852b05a207d46dc83c5159e0b0c00e8075089a218c0938ebd08da235c0c44075803614ac024857501fe044a010c57500760a54596844d05e229a4301802113aa147c34680e111ae1bcc383846f0b3e0dac16c854111e608441cd82df08f901965968b3110d6000a02bc31b081d014e132805680932cc4001801b0baa2cbc596846d0aee18b40e2803b965a147c02c831d0501000e0018b33165a0c2c00d89f100922cc408f82770a02053c0c68053089a028403280811d7a189476986e31e9a334c57b87690aea12a46f1852b03ce01f46dc826d053a339c0fd822d14523a0459987691bc62cc408f82770a02053c0c6862505fa369406683bb15da0994596837101be0b8440787f7169e27c457b84a90f8a28e477d803b1d8e204c29e85311aae0e42032c44d06160204597405384ee2ccc00d8b2d000627c4024805301de15ec598811f15ea12a40f3820f013e14040a7818d0b7a254c3b487c50a5609b4433866d0616275427b84e3011a19ec12387e90e2e19e4226808080a701d40014049965a000c1858b310a02047c59983710dc63d34740801b19a60bf46d280cd162a1fcc6f1852b1df62c3c5858ce704ee053c6dc81fb031a36b439d825b1b822bb42ee8093014e3db40298ed3089a02844c086251d7a28a4043840b04ca355c24580d914d2180c4ea8b330aea2bdc79e8b31011a01244ea8ee9095e01942e440498206140c2938133009203a43ac87670ebe251c05c859b1472181c33f88fe80a72cb40018b3100362ccc58a8093023e09dc280814f014e15d44f88b2d089a0c2c02987bd15820ce4055842881b31a3454588970bd20e5c0f0830e81570f641ac40a7829e145c222847508e6235c4cd800d061d024e596800313022cba043ced305fa0334160873b01be0b844078dad1b822ccc7408b2d162a03c44c08efb1bc6339c75e8a290a62102c13287f70a7a122c4098e7506e902062198ac480773cf4245837b16623b6c243849d05ee00ea03ecf6d130a145c2224075965e10cc596830b089a0dfc214406594d2180c59985750bfa19ec423896b12ee25d412986eb11fe1f1451c4061889a0c2c28b844502d211d423988d7072a107c1a289390529014e596844d061629a427b853f00a60e4c1ec8359066e108c46b81df147229ec52d4053965a113418584290a960cdc1ac82e711ae077c51c8a5b14f5009e02c83da804719ec0e64019965e0dfc2bb82e9155a072a001cb330032000c0028b2f0032000c0ec8b3103c215dc31680231662051c596400583ce2bdc4f884a880072ccc0018769000600640298b31165a1134597837f004e1f0c42e827715ee2cc453f809f023e25bc2bb806300361a2c0a7802b00a204645b0865900c229ac320881f06e60ad43028005092501860318075009627f4355402793e2009a029c0030ed2006c5968b2f089a0c6c2f58277166215dc0a984f5023e2cb4031848d01d618740c581cb01260b8c1ac4003966601f47408e6b1bc6334c17e8da5019a006c371814f04ee174c67381fb0e762bb451e80df0592203c4418db91b5a37040a5876f1662047c0298019165a3cf407080e301023db40308d5705a214c41e2801d1ce60b0c1f5805b07fe0b6c77d800300ca018c2bb8ebc80c3180c534802100c101f65998277165e2cb400d8883029600640118b310aee18b400d80e3010101864f88ae10aea233c35c4053966600645988af500a627544a9807d0d1627c408484f7014e021c25480e5058a1f243e583a5147217dc412811f10461ab403085b0810f1a2c3a98223074a084a03ec01b0a5604ba029c01900362cc4597857700a6047c028810913e21a2c57a88df0cda1f0c42e87b514e602ac13b87170e3a1fb44b08215051a06fc51c870f0446202c2f9882503d61762029c01b0a5604ba028c02b0ded009e12b8250803300645994021919a014a00fc24d0d41007674085b50eee036200ccb150032) (q (ReplayFast.packedGroup 6 0x6200dc2cd08e62a9a00cca150925001608b81e10b19000e00d8003000a00dc00c85751662047c53c89f10e12179455d81bb0b8500664638b2f02aa1e744fb827714f22cc45978577118e08e403889a316622cbc16b8433012a050445a8018806f006c58a814f04ee00145988501023e00f42ea896702f2235c4cd8315006d00f600d8003162a14ac0028cd305fa36940668de30dc61fcc67381fb04b636e46d68dc10e762bb401e85751662047c6088709008e1c2458a8575029e140408f8a510bbe071c0ef8045009211cc39f8b4c808b0c4c0228aa706821ef2023c04b157606ec2e1403d96622c540238ed3023e053c2808277031a3bec6f18f3d165e3afc2bb8433007a1e741bf898107ea08e44c6808b1e9a141403880db0c4a102c0248a290bc23db42e24037806e02143df4047829e09dc3f98047009a17544b388d7133606e418a80510f7d011e08f8501031a2cbc023857705ae0cbc08d855280a3186c3db404d810e015a025ca6908fe1c242ba853e80932c541fc88c713ee180c5288a3b09ca11cc23a846900c2235c0a083d7165e219c14b870907362bdc2ba879f02fe071c38e80b9164a1f9c02680790eb61afc07e4047965e15dc219837f04720f44214404593aa29a44638603062605a455382d9059a0cfc47f8395008e043c46b4019965e0dfc2198b310aee0c4c40c81410102045c1e588d6800b2ccc0248769003601240028051166100160018049008a231c00289f70c65001600d8005166201240a78277165e17ac08f857700ba29ac3b286230096132400c843500a501760018049162a01144638a08808b012400d80051662047c597857708d214440a984f503361c8c47c80770bd606d402982a5152a112402240539662047c59781fd0aee21743e1827700f6062c04d820d00ba092c03587c106fe01a422785b28093006c0018b3100a600142ba804900561c2405440538036000c5988b2f000a1dbc75f804919a60bf46d280df1cd6378c16486e3019a1fcc0158ce703f636b439d8aed08c6102c029801b00061fcc54f405380a6231c5348a0880a7355c16883c51df63b4c1fa8e6b16623db42bb862d0baa0ee42ac8f3d00a6023473f404980062cc4002801b0092047c13b814f182215d401580930aea0874443806481271c2453c85c3041206ec420406594d214fc23f402b829e17543d883230055012666982fd1b4a037c7358de305922cc4002801b0baa000c37183b9019a2cbc75f85770092339c0fd8dad0e762bb4231840b00ca3b4c1fa876f0c5a231c08e8efb1eda0234203810305ee018c53c8edb1d8e100c0ed82d116ae355a046c46d089a1c1c46b840e80cb01240018a9e80c73cf407c8b3080931fcc00d4045966213145978577036a2dc40738a95008a00642d68466803b2754232897f0cf500165998003000a231c53c801b166227c403189d50e1200743458205162a297c1d28647122a21e40aa8a67023e023200ec003000a018c77d870913e23db47358cd305fa369406f80cd00361b8c0248ce703f61cec2eb8dad1e9a378c57684630a5636e400e80650aea37046ab80c7017e1c9c514853108f239cc29e8703011e15741ad85e3010e0ffc00d814f04ee2cc408f81e5000629e479e850301b606dc420820880cb39ac66982fd1b4a037c066801b0dc6012467381fb0e76175c6f18aed08c6000c00280631df63db46d68f4d1e7a2cc46dc8057003a355c08f876f04ee053c1688531078a39cc381808f00ca01f2046c64b0d56115c254408795ee279c45289530d9101f64ea88c706020cec1e486cd03762224478804d039901967358e730e06030406a84190a7a15742e6401d918e011c00e40638006006c0248005118e29e4031828313e22c54598891514be0144597837f118e2c540aa811f040a1a2c2bb885d0f8609dc36384390792187419d81bb0c3e18141a1804d01362bc2031c01b0a56369400d8cd30dc6012467381fb1b5a36e46e08b2f07ea3afc73582fd01be033439d85d71bc62bb4231840b000a000c7b68f4d1e7a018c3938a291ce6017c2f180650092000c54f40659da6040c03e86db13e2231c53c8f6d0c06268c5348b0f1616041c1de829b13ea1d643ab806480fb355c298853d0aba3b1c76d8efb0301019642c877880c7006c3b78db9165e0fd475f8e6b19a60bf46d280df019a1b8c0248ce703f61cec2eb8de315da118c20580051eda36b400180571da617840318003000a1022031cd5705a214c41e28e7300be040c77d8f4d1e7a2cc40c085031db6272476384010b39015e57b89f1118e29e44f388a505ba04fc33683cd067624a4309860d071e07340d689a8800b2ccc002805713e22c5406e4057803605a400180050e122cc402b88c7003a14ac0234057968e06ec2ba85c2809b1b74032404787f227c44638a790e122bdc2ba839b0bca2a5c29f81c7161e2c2c48289010de21c740b58875152500ae192890f13350016599804d00922cc400182b309ea006c0a9811f040a27c44638a79165e0dfc3458577005601444b68b47008e1ef430f80190c0a06e457b87c30d8e277421c8811000a015c0bf404d96663afc7358cd305fa369406f80cd00361b8c0248ce703f61cec2eb8de315da118c205816900062cc459785771b5a3d3479e837f07ea29e446389f10a5625040cd82770c5a) (ReplayFast.packedGroup 6 0x24001832c805314a430440098012000a012c5d50119008e226852480431ecc40b824f0202199c55887e6801300244f88b32800f2cb430c88c70c9a2a0c59985870f662bdc431871f043615bc1ea833315ae11744e5866701521224450826f13c61a6c5518261039a05ec1c18143000d00764318024801300740118b2d118e2ccc0048a4500ca0182004c023165a231c00e868515062ccc2c387b315f2218c33e805d00121bfc0e689df17f61ecc44782610fea118200ec01d00462cc4014852b004215140338941045e038c0284021965a00845994029804600f4599402195062cbc32b8add00a500760118b2d0ab239fc6f18e6b19a60bf459984091aae0b042978477059217747b68ed31df61b8c00e803d148a339c240855b15da28f45a780490a5635a40238e7308060ffc02d80211db63b1c0148ebe8093008c5968de319a60bf459984091aae0b0429786e3003a00f45228ce70902156c5768f4d0c322a0c4638f3d165e3af432b8add080e01247ae8f5f1442012c029403d90c6009200ec8170dc6008c59685591cfe378c7358cd305fa2ccc2048d57058214bc23b82c90bba3db47698efb16620ee401e8a4519ce12042ad8aed147a2d3c02b83f500d235a40238e7308060ffc02d82f700c63b6c7638ebf0e1200742ba870c808f355c5968a83118e089c3a186f90196011a00ecb3100d20dfc2c98ae7165a186440b8a83118e2ccc38489bf00da219c340868d11ae00741c082ed08360f7c0428a4b0cde1b6c035817d0ace1f34104832880db2cb438489bf118e02d4267889d09c607dc00e83e080d301a42c98ae7029e29f426180e301c2235c31a838105da106c28e81ab0a1613140984057804600f42958b2d16662cbc56e86571506014a025c9d5029e220c26182890d1a18c441483e080932cb42ac8e7f1bc639ac17e8b330812355c160852f08ee0b242ee84810ab62bb451e8b4f1da6122c7b68efb0a0617b40818405115a21c42958d69044d00f60118b3310c600963d98b2d0c322a0c463858700960e84447862b050e0f8428d89eb0d6e17fc2cd87a307a9008e599803d009229141798b31102e008c012831910d62bd418d815d14f613d407180e1097213a403c81c70412077c38d847114ae235c1818b9d05d5009659987b30049013e53d804e804b00f402b8049148a29ec5998af5102e161c17988630cda21bc4c383e5004a03ec38f807b0412064c5878a2b092617fc305882d13c201b202bcb31007a0124522802315ce01da027c3f703ad008e40b8b3305e62cbc32b89d515ba254c1488adb11621f842c281ef161e02f44c889970e1a0754011849300ae182c346876d0d9d012601e886316661ecc40b80ff0f820e3c3ee84f8807b2ccc5988049009e00f4431807d0e9e1134024808b06fe2ccc5b7808f09b901f653d8af707ca1c7c374807c811f08c411983de81172ccc5988049009e00f45978b3315ba218c38f8af70aea0f9453d809f132a0824305807d808e2af2027c44d05e2205c5738077165e195c4ea8add052201f434680e301c2235c41482950c6a22e40008413149619bc16c84ed097e013c38688d880fb2b9c178844d00fa056c47e83170bd101f613b8426809301243a78b3310c61ecc01e83a714f6223c4be86b50d7a1f4c3ed82b480932ccc2c388630f6600f440b8441074e29ec447804d15ee1fd4024868d0fa61f743ed85690ade0ad458786e109261ad423084cf02a20982024c27704cd00f62958de31cd6334c17e814f0c5e1b8c67381fb0a5e11dc1648b31089a2ccc1db87b310c62dbc576846301162cc4599886b007a355c1a781dc807b2cc44318b330f66223c3fe8129029e18bc0268049137a0e9c337886b1eda04b404c8de31cd6334c17e86e319ce07ec297847705920edc576846316de205c53e844d1e7a3bec240877f1ce61c0c04783eb06f602845718e891d02047c13b826700fa00f4597408b9432026c1d3871f0092013406180cf0c1619bc4c48d5709021dfc7398703011e028c5718e891d02245c04586d28147028c7b682bd10521a3403340a387d639cc3818f4d1da63cf477d83ff0b9a06044e48edb1d8e3af41bf83f307cd028638f83b916661ecc7698f3d1df60ffc02d82f70956105c15883dd0a6a3d942518f41144a2b74453856900c60e644ac889d1db616cc1ef82090b123b1c25984ad0b1e048475e836f00d213f4073407788da235c1bf844d05e2023403b869e813f2ccc50c81510ad1026e3d98af707ca2c2204cc1d30aea023459740958cce111a049c0cb008d022e13b868d04cd011e3d98046810f1c7c543878e810b2cb453c83e080f70bcc451870c80af053c3a78587165e015c011865713aa17fc305868d03de0dcc340884510ce241c05140798002228c46b81351409008e32a802280ef06a405883ab109501c646e88f1077901b612a86c30362166a011cb2f12a2195c4ea8889004501ae328806c80d310d413f84fe80cb0bcc59688c7102e1f5c44f870c80c32cb44f386190e5a1a14065835c80bb19943fc87ea80af2cbc4ea81d480a72cbc4ea85750575014607081b2809b1ecc57b81f90f51012e0608b2d118e1ecc57b8a790a11012636d86510c56219c0828b2104d9011e38f8863082101164638a08807b11b409688d6806f218c307400380062cca00cc4931436)))) (q (q (ReplayFast.packedGroup 6 0x29401e40498e262c7201ec4410c7500ae4ac895b007a082401582f5165900ae00180d713820c74015803d00920c5c45788670e020e644ad89590ea205b4044866f0032236a024c003009210844e04049962a25644ad820906c62cb201ec03d181229ca01ec02b0006035c4ad89590732242c46881e104922cb45778b3104122a0c20483bd14d62d240a78199167100ae01e8b310006035c13c805309822bdc02482a902d206e42d383990f5e2cb42aa895b12b22bbc1fd802b0f3e29e42fa405380060e643d7895b12b2082417a8b2c80932bdc3e18b1513e212a201ecb3109ce0c941918003063e19cc02489ff00060e643d78b2d12b6256444e80c50bce184c01e803f0c9d012619283230e02000c3398c090092014658a8982809f008404881a90a6e085c337824715ee1fa2026c5811665012e59981e715ee12a2012c279004901265998af704c5011e06b8047174e1532023c0d706d1010e0108b2f022a0a1416787008053035c0108279165e027421b837f0a9a22340208395079e00a201bc0b7006d01060f08a80807b13d45934037815a2a42012ca6b14d20e8a010c02101ae009418f842b16662cbc11b8add0ad10086599802500820e6401087af02c100860208399004a035c3d5831d062e00840ab899a8043010401283990f561c1c0208b3301ae00941c68b2f12b201bc4ad82090732046401e87af089a00843d98863006e29ec44780a90e3e2bdc1d083670dd20ef43fa87fb16162c3c2ab89990d8a1ad45318b3f04aa16cc4e38598808300942268b3301ae15345978add0ad100f649b8b2f01ae009421b837f0d3d0086599802501ae00f40108421046d0086599803d00422cbc58a8b5c807b267c0ab8b6d01ae0094011816d0e0d00860108025807a1d2c012403d80822cbc596806f007a1d3454183e9009d01065968a831666231c01e80d704fa1d3c21388630f66170437e8346807b01bc17a8b2c804b2cb403782f48043113406b854c803b1b9413d401b8f2618f2005c3c900821a3a001c009003a2cb44c0800b000613c4597400b8016002400e89811659002e0048007003a2cb4186800b02a62cbc5988003065a006c010400b8016007400489811659002e5978003000e2ccc4f88a7b10c61c7c57b8009003a2cb4186804715ba18542b48a5107322af40058b308043001c004831309e605a45a3873f16d6266c0cb80e100e500760018025000e0024189837f08660084029801d166213cc25c89b50416152200ec007004a057400e8b30804b000c599802507ee2cbc1fc804e8037001c00d8008804b001c30c8b31165e2a1c599815d168e27c430a88630e3e2944028401d8012001c18980210282038c003800905ae12e4553400b889a107c214827705e2002408f850101da0b1c00588d7030a16dc19a84bb06d5006653d8148800f000c196804d001210cc0928b31001201341bf843300a62ccc57b858713e2260459688c714f2205c30c871f10c6001c00e8b0f0096012401e814f00aa05fc0218a0d004a00640ef87710dad013e5998add113a15a201ec14f007a259c2b8404b96662bdc027800913022cb453c837f08660bd41f486190e3e0124431874d0f0a012c15680430f3204ec04a84ce80ab161c004804d13022cb430c88c714f20dfc219808110c21b2c2ca892b11d623b44978a5b104e1dec00c84571419012e0e980e10a9e012a024c00913021a3421983950b761e041fd86870d120122029c31512a9013e4f88b32809b2cbc2788b2f16662b744f88a7b0cae002438f856910c615d44ac839904120154185844d009a08dc54589dd009e2cc40298999071614ac03e4055965e2ccc56e80090ad215d44ac820910c61c7c53d8b2d0c320bd4028814f1662140459c405395ee27c40ba8261035a069a028c7150f05013e36e860b104e03dc3c7404d86162432025cb2d0096071a024cb2d0c3229ec0248681052e134a025c48309110126433885f0d01011e05f8092808702dc05d8054807b07b4573402586220c542b8402181c20a8a005c8cb02b6055c0708022801300240ec800b16660074001400b801207640018021001624da010cb330016000c56e800903ce009457b89f10b0a25644ad8209007a2ccc005800315ba00240f3802515ee27c42c2897112b62564104871f0006195c4ea800903ce205c4318021113a223c22580f4807b2bdc38f8a7b141a000c30a8b0f07ca161c56e865713aa00240f3881710c6008400c88b1111e17fc22586a4804b1134005800316662b741788b3110d615a44ac895b04120e6457b89f114f6000c32b89d50012079c40b83a710c62274337888f064e0f7c2d987cd096612b41b985ff00e22c244e384bf07620ebc24f400b8016000c0b38b32801700240ec8b330016000c00481e7102e0d44431838f0f821f7427c400b965e00240058043063a0c5c380400b8012002c5c0831d062e1c02005cefb10c61b8c673844d165e0dfc1fa8ed31bc639ac6dc8cd305fa000c2b2800b05922cc4599803d1eda3afc00481e70092355c16084810a5e06743bf822b1ce6017c231804708160bdc2f08f3d13e20e9c026862b16de19bc1f383f31192269c03185031db63d34763855d0a6635a40f180248093000c59988030c92013a010c8630042026a023ced307ea040a01ecb2f00122cc40f080748013) (q (ReplayFast.packedGroup 5 0x215c01383250036080409589c31659006e06180bf018211ec3008a6914ea00ec3478a3f0035009e03b804d0876293c51d847b0d3a2044596847d004d00b6010814c802f005c000402b864618242fc8004802f00ac00b816f000603242288453052a00b434b8701015d00b650b8002802f000c0648453002e00ac001823d0ce500ae00b802b165a000c0b88b3110ae08f43ef80308057000c1928830804b000c0f383570105005e0018b2f01922ca2009c0030026005c0f0808280430084005802a804300ac0018029166100660018011002e0c8c2fd400980d22152003c79f16650006003800b047a035c004827900fa00b4338826b0002017c01586eb0af60092000c0010012002c11e800701ae09e4016826b10ce19c4010805100fa2cc401586eb0af60062012cb3110ce002c11e8021000e014400cc08500a6088403b400180ba28e4598811f0012001c005823d005a01444938a7b081a017401080d70ce209e413588670dd21c7c00c815b02ae0a5400382790002232c0198039004900ce0278b3280330064032402d8012001c06b892714f619c42be4009805a2cb4003800b047a249c02580d700ae016c13c807d0e3e01ac4638b31023e00cc0a786fb16a206640b580088067002c0168b2d03b201cc03c402d801608f4493804b000e078c0f0870703ce0764226855507261c044e08b3101ae09e403e871f14f600b439c874f149a20cc134882f0066019c4d8861b030e199c3c287250412222441b402d8016249c11e800703c607843838b3101ae29ec2aa83930e0201d40168163106601641eb806f034a0d82016c00703c60784383855507261c0453d897d0c36034a012c78b03a2060c5358a5b006e117a010c90b000d002e0038b2f0016011402b805b004209e4429868301ae0c7c5d3809d165a2cc4021811f022a1a54142802d004a079c15c81b900fa05ac32f4045800e01140058043166101160038b2f1662047c0128047008a2cb2005c37f165d0026489800b0011006605b80ad003100860108002808f011c003404181020102042c0810b7901be4638a6900dd020e2fc8982810300840014053966601540ab8052807b00f4599402b80562cca028c051166501f657b8b3280f72c545994045808a2cca03cc21f166501de3078b3280eb2dbc59940738e122cca038c88f166501be1de8b3280db1ca4599406b88122cca034c4411665019e1d08b3280cb0e6c599406395aa2cca030cad91665017e3e28b3280bb1f1c599405b96162cca02bcb0f1665015600180211662078c3cd40539662047c0a7815b0e9e232c31a8a7b00062b2c14a855515de020c26d8496807b) (ReplayFast.packedGroup 4 0xc25c802b0aaa18fc14a800516610046270800c801f00840a680030636035c00480130045003600181e706ae260a004c003001a073c0088171004a009c0048003064a05c406b8395001e186c079802e801f2cc4001800d00220094013800f000605c4192800d00220094013843b01ae0e544ee88631662215c11e82e500ce01c40918036801f0c9406b839513ba10ec00780d10036000c00b886300fa05c4541804910ae008401681370cc2042c4f589e30fd60684400880900c22cfc3ff863680132cb400e8a7b0a1e145c0048032803b000c596844d01ae00340088025064a05c4431802100fa00e459888570ffe0074001800d00220094010807d0ffe05c44318035040201da00ec11114d2007401d81390c361aca00ec003004201f43ff806100c62cb40b881cf00ee249c02c893907da090c1b0803f149e015c51d825f0faa23d4347809700da010c0d7801d07a62cca00ec01d12e625ec23e88010cba1692021ca47166500e6010807d0dd500de00181a30e3e00bc01f88c7161a2622019c857166100b6001817110c601f4598885714d22a0c02488c70a41009e0018011064a003c0688b2e8037000c1928011001e006c0688b2e801301f4004807e8037000c0068011005a020c06180bf01820094192817110c6008403e87ff1662))) (q (ReplayFast.packedGroup 3 0x2406b800702ba29545918701168e0034010819100f606cc3488054802301cc01e4007801e2cb430c87390e3e003c596886300fa2a1c018808702d21e443c9800d1362231c1f04005801e2cb40038bcd07f60054008807d10c61c7c3f789b114f6002400b8b310032000c59780d702d2141c0098005033e08f41eb4019927600c409e815f168e05141f04007802201f4431871f136229ec0078b2d000e01f401087ff06c9001e00b80071525005e00788c716590056001807d0022035c13c88630e3e1f9c3378009013a006429481c500822cc2009c00301020a2c06b8279002a078c0488397100a15ac5a9801e800b) (q (ReplayFast.packedGroup 1 0x8f400040038006002c0148b30800300140018885000100160008b3102ba001427a8007064611cc27440078006001c014800f165a035c59180110006) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900400200000808000a000000004040000088000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900400200000808000a000000004040000088000000820200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900400200000808000a000000004040000088000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 87, 91, 114, 122, 157, 159, 175, 183, 205, 218, 228, 231, 235] 0x8900400200000808000a000000004040000088000000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
