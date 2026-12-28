import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62d4598a3)) (.fork (leaf 0xe615c2a853) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422744d895) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0x1b21642b849) (leaf 0xced96242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744888d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722dc4c839)) (.fork (leaf 0xea1742a845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d2394718c5)) (.fork (leaf 0x2022043f879) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x107145) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e31c61847)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b23544c859)) (.fork (leaf 0xf61cc29833) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe616c29813) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x19e31c4784f)) (.fork (leaf 0xde19c31827) (leaf 0x12b826))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19a324628c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16224446889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c436869) (leaf 0x10960b414))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xee19c2b847)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ec3584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b63346588b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xea1cc2a835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822c457891) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e62ec59893)) (.fork (leaf 0xb615c29843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be3446784f)) (.fork (leaf 0xe61ac31843) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e895) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf21642a819) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e2444788b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c63897)) (.fork (leaf 0x1de1bc3384f) (leaf 0x106605262))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b635469853)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d236464889)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744a815) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc568a9) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xea1742c855) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021f43d86d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c66851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x79072)) (.fork (leaf 0x1c22844e821) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21742d84d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de3ac678af)) (.fork (leaf 0x16625449883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21642b855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19626c45883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x130830))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d636c6588b)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1a233c668cb)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xe616c2a853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1c61ac33863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13a26c4681d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xc21642a849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744680d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec578ab) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1aa15422815) (leaf 0x11e80c))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2022043c861) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232462889)) (.fork (leaf 0xfa1742a84d) (leaf 0x12681c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2744c895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1aa15429845) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61cc3585b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x1a22c448889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc5382f) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x13623445883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21b43582d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d636c678cb)) (.fork (leaf 0xbe16c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1722844c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2e45b837)) (.fork (leaf 0xe615c29843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1a433827) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2744a81d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19631461883)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11018f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ae1642b853) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e3346588b)) (.fork (leaf 0xc217c2d81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc56831) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1aa1642a845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233448851)) (.fork (leaf 0xf21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x640a813024043084)) (.fork (leaf 0x1c62cc51883) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10f1c5)) (.fork (leaf 0xba16c2a81d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b21642b855) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19a2744688b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc35867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde19c17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1021842e859) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62744d81b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1de3ac678cb)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1762dc598a3)) (.fork (leaf 0x1a615c2a853) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd619c31843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2744d895) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b21e42c857) (leaf 0x122814))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3646b857)) (.fork (leaf 0x1de1bc35867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722d454839)) (.fork (leaf 0x1aa1742a845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043f841) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61b435863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232463889)) (.fork (leaf 0xc21742a81d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61ec39833) (leaf 0x134838))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1aa1742a853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x4e01c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x124818))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da394668ad)) (.fork (leaf 0x16228448889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c434831) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd212422809) (leaf 0xee15c1b817)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d42a835) (leaf 0x114621440))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc59837)) (.fork (leaf 0xb615c29813) (leaf 0x11a804))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1a433863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023fc778df)) (.fork (leaf 0x13a2544681d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023045e8b9)) (.fork (leaf 0x1b617c2e85b) (leaf 0x123816))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1de1bc2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2c45682d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1762cc5583b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea394628a5)) (.fork (leaf 0x14624c41803) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b633c668cb)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2644b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622bc56891) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xea1642a845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c234466851)) (.fork (leaf 0xe21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1662ac51883) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca35462845)) (.fork (leaf 0xba16c2a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x16626c49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646a899)) (.fork (leaf 0xf61dc39853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x1de2fc578a7) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45689d)) (.fork (leaf 0xf21642b855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19a2444688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15a29416825)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19a32c6288d)) (.fork (leaf 0x1be17c2781f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac668cb)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62dc59893)) (.fork (leaf 0xe615429843) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e43a859) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe619c31823) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21642a849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62bc5582b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x20220430841) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61b43582b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b234464889)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110619430))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa15429815) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x6a054)) (.fork (leaf 0x14227448821) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23bc758af)) (.fork (leaf 0x12e25449883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646b899)) (.fork (leaf 0xf61d439853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2c45782f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239454869)) (.fork (leaf 0x13623c45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1b43582d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0xbe15c2781f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da394668c5)) (leaf 0x1822c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1a61cc2b853) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1bc33863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5)) (.fork (leaf 0x1ba2744681d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c632c61883)) (.fork (leaf 0x1b617c2d853) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437851) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xb215c23817) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69853)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a2540e815)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d439855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822e45b839)) (.fork (leaf 0x1aa1d42c855) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e63ac71863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10e1d1)) (.fork (leaf 0x1d21e434867) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae324638c3)) (.fork (leaf 0xba16c2681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0xf61cc31853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023c440871)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21642b819) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d638c658ab)) (.fork (leaf 0x19a2b44688b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da3746684d)) (.fork (leaf 0x1021842e821) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc33857) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e62d459893)) (.fork (leaf 0xae15429813) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee19c2b837) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac33863) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1101f7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x10f1bd)) (.fork (leaf 0xf21642b819) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3382f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762bc558a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b839)) (.fork (leaf 0xba15422815) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ca38c628a5)) (.fork (leaf 0x2022043f861) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae31c61847)) (.fork (leaf 0xc21742a84d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xea1742a853) (leaf 0x11b806))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x10d1df)) (.fork (leaf 0xfe1ec3983b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1de37c6788f)) (.fork (leaf 0xee1bc33827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9611421803) (leaf 0x87)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b616c2984b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a224446889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c434851) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xa213c2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19226444809) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xfe17c2d857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422644a889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439835) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac578ab)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe616c2b853) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3746689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3446784f)) (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ba2844e88d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1b21e42c855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc2782f) (leaf 0x106605408))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2c45682d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xda1341680d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e334658c3)) (.fork (leaf 0xfa1742681d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1aa1742c855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d639471863)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0xe21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2102202402803004)) (.fork (leaf 0x16629451883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca33462845)) (.fork (leaf 0xc21742d81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13625c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x1de2c45782f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xb215c2a849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b42682d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe17c2781f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762744d88b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba36c668cb)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62dc598a3)) (.fork (leaf 0xb615429813) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e43b839) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe619c31843) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x10ea1b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b21842c855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44680d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x105603262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e88c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x20220438841) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xba1542681d) (leaf 0x12689c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61cc29833) (leaf 0x110619268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1aa1d42a853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x6604c)) (.fork (leaf 0x1422744c821) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1aa334648c5)) (.fork (leaf 0x1b616c2581b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0xf61d439863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2fc588af) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239464869)) (.fork (leaf 0x19623445883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235462895)) (.fork (leaf 0xfa1b43584d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39857) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ba354668c5)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2dc59837)) (.fork (leaf 0xe615c29813) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de37c678c7)) (.fork (leaf 0xd219c23827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023c460881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a631461883)) (.fork (leaf 0x1b61742d81b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021c437869) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda14426845) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe1642b817) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c69893)) (.fork (leaf 0xd618c2582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba1540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d439835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc5a839)) (.fork (leaf 0xea1642a815) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xf21a433829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235464859)) (.fork (leaf 0x1e61dc39833) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc21642b849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13a2344580d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc3584f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021842e851) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1b235c6a8d3)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762dc59893)) (.fork (leaf 0xb615429843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd619c31823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023e47b8b9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21642b819) (leaf 0x122894))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc5588b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1aa1d42a845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x2022043e841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ae35469893)) (.fork (leaf 0xf61b43584b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12222408809)) (.fork (leaf 0x1ca29451825) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232462889)) (.fork (leaf 0xc21742681d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa25449815) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc31853) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea15429845) (leaf 0xb8569236))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x5602c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b616c2981b) (leaf 0x124898))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da3946686d)) (.fork (leaf 0x1a228448889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646b859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda17426845) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x11e23445883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43584d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d633c658c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1d42a835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1a616c2b853) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1bc34867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61742d84b) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x108a0f) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2b44682d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18624c41803) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61ac3184b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d633c668cb)) (.fork (leaf 0x10815d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2644b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215422815) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e234466851)) (.fork (leaf 0x1d21c434867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2402803004003004)) (.fork (leaf 0x1c62ac51883) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfa1742d855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d45689d)) (.fork (leaf 0xb215c2a819) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15a2744688b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b45582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021842f821) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1be36c678cb)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62ec598a3)) (.fork (leaf 0xe615429813) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e434839) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be344678c7)) (.fork (leaf 0x1c61cc33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1422744a88d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1b21642a849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10f18d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xde19c2782f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba13425845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b635469893)) (.fork (leaf 0x1d61bc35863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d234464889)) (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1642a845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12c828))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x73066)) (.fork (leaf 0x1822844e821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21742d855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13625449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2c45788f) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3b4758cb)) (.fork (leaf 0x15626c45883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac2682d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf616c1d81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d636c658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc33857) (leaf 0x13683c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xe616c29843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xde19c31847) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224446889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c437831) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xde19c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xea1541a815)) (.fork (leaf 0x1622a453889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c668cb)) (.fork (leaf 0xc217c2781f) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622bc54831) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc54839)) (.fork (leaf 0x1aa1642a815) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x2022043f87d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1101d1)) (.fork (leaf 0x1d21a433849) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1aa2644a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21842c857) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2744888d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021842c851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cf2220c80d1016086a21fc77f151110ee11b82ca88731dd4546443392be086a218cb29105e2fa4413442f964e1e6c5ee879888532bcc57c8b3c884f259440686f10d7510862958ba10a5910764ac8a1b13d9105e4b1821a880f2a7c3ba8ab111ae2a121fbc3d9173e0f521fac80916610fce18482d487e32c9c435877f164e1a1454f879a87df0dd41b7821487330dfc1cc43ed849620043a0873a87d3061c29243bf966220041ddcae7159d0eae170822905a10ea610e82d4874f0b545c882ce874b11dc239823887472b4c59843a1964a025c1708108873f17e42e6439d942e287459e439b883e108410a439986f208521cbcb290bf202a413a4395827204ec11c43939726204a1c8c5cd071f106c20c8214870f2ca413f8b7b04f50e06205840704290dae59284cb011a041204dcb250996026c0824369881e103410a42f792820bda1b3c4e909ea0d964a089e886c70f7c1f2823886c33f447f042dd85ba38a21afc2dd1c4d0d7616e8e2486b70b74711435985ba3882128c2511a750d1e1288d38868b094469b434184a234d219fc2511a6509a61348d2c867309a4695433584d234a2197c2691a4d0cb61348d2484d709ac687432b84d63432194c26b1a150c9e1358d08864b09ac6834323801633fa190c2af195d0c7e1578cac863b0abc655431b855e32a218cc1d319190a5614a8c7c862f0a5463d429b853631ba159c29b18d909be62f82b304de314218ac2b318990c4e4f28bf713d10c2e057830189da04aa17ec95905ef286c4f142ef882a0852176c58105cb0d541e842dd9c3a000470f42a7825600ac0984293947228ec10d428f875e00dc1db4273964e1e845e2879e84db3214643809c84d7340c1258d0484d3348469181898eb62ca40c48b2e84cf34445ba8d12835f34f469f81af0eee2c9a128cd2f04a234c20eaccf119de33245b88cca8017002c66f8cec80170b740ea82af196209dc65182a719260a54641826b04d209b4139828f04ce002c7ef8fdd1825002e0058c2084cf099c617428f851e30e2139c273188d09b61368c5684d309a4633426b852631d20eac2af04ee074c14a829b198a331c6598cb5195e327c6508c95191e31f463782e504de09ac6278c51189630fc0ea8c3c85cb317c08f8c5885bb0abc13b81d319b633746648ccb05b633046578ca1191a32145ae8c8685b7332c6648cb316d632d2159c2b31876091461e42b384d630fa157cca5049a329a13bc1d3054e32420e9c2af056609dc137826b18c2318c62d8c4f18a2312c61f81d318790ace14d8c70855f0a5463f42a7854e0a6c1498c72854f0a54640429b98d2000c635429598ee092463c429384d209dc632426984da09a462a426d84e609b46224273851e09cc61b428f851e0a4c7ee8fdb18210a4e0058c1e851f099c616427784d209bc629426984da09a4621426d84e609b461a427384e609dc7ed8fd9181d09de0058c1c84e7099c615426f84d209ac620426984da09a4619426d84da09bc7ec8fd7181909be0058c1a84db099c614426b84d230c4135826d1faa3f4c604426d8016305a135c267184909a6134826b1fae3f54605426b80163062134cc2704cf2c84611400b963a3052004c0091786002a132c0091782002a12bc009177e002a12ac009177a002a129c009176a002a003c0091732002a002c005169a001a128c0051696001a126c0051692001a001c005168e001a000c001168a000a125c0011686000a124c0011682000a122c001167e000a121cb23163e2ce211ccb21163a2cda10dcb1f16462cd210acb1d16422cca102c00b163600220ffcb0f001507ee583800a83f32c1400541f59572002a0f9ca25001507c6465800683df227400141ed9136000a0eec6b50005075e338800283ab19a400141d38cce000a0e6c0070cc600120cec0070cbe00120cdc0030cb200020ccc0030cae00020cbc0030caa00020cac0030ca600020c9c0030ca200020c8c0030c9e00020c7c0090c8e002a0c6c0090c8a002a0c5c0090c86002a0c0c0090c82002a0bdc0090c7e002a0b5c635001105a6308800882cf183c00441658b4200220b1c4f9001105861b5800482bf0da4002415d86ce00120adc365000905661b1800482ab0d84002415386be00120a7c35d000905361ac8004826f0cb400041238656000208dc32700010406192800081ff0c8c00040fd8642000207cc31d001103d618d800881e70c6400440f1862a0022072c19d000903760cd800481a3066400240c5832e0012061c195000903060c98004817f064400240bd831e001205dc18d000902e60c58004816f05ac00040b582ce0002059c163000102660b08000810705740004081818a001203fc0c3000901f6060800480f702fc0024079817a001203ac0bb000901ce05c800480e302dc002406f816a0012036c0b3000901ae041800080d301fc000406780fa0002032c0790001018e03a800480a701cc002404980e2001201bc06f000900ce0368004806301ac002402f80d20012016c067000900ae03280048053018c002402780620002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1aea354c24901160212353cb2f0bee1902352c5911511168e59387d50b451a8e12480c9015202122d3cb2715321d443d0459f8492167a2abc28502ea155c2a9452f965e2acc1aa852e8967092c25944278492109a299c2e107510fae5988ae3146a2b3a12ac57d04aa14cc1f585a68bab11a45d0846a8b83037c12480ab0806089c2e041e588da2d8c23341e3964e078c5b981e48ba32cc42ea8bb10ba1175e59885d717221742254c4a90265031e12680c68d43175459845cd8b9a2cc2292c525165d1a7e4168b288d3b20a4594469b90562ca234cc007112d18ce3d18b268a03000444f426584ca18ca084c10916490cc6000833082db092c0b6425384a6140234bc249010904360868b24820b04145924107820e2c92085c10b16491a4e122803486db00141b645278a4e2cba348c52f165d14b62968b2e8a5714ac59741e983d22c9a347c1e3164d01de001807683bf077c593468d83ca2c9a0f3c1e7164d1a2e125873a84f309e4594427b84f62ca213ec27d16511a263cf8b268d071e6459346818f422c9a33ec79b164d19d61328b108ce72b4c598400980122c62338cacd166119be56a8b308cdb2b44598463d959e2cc22e7c5cf166114e612486ba8653002431e431d8a6614e459d429b86520c7467c81d519f6337c6718ccf053632cc0748cb4863b337c18e466b843a19a618282d689833b942608ee683c30784593466793f61bdc189466587060e2410a42af965e180c5978187055d198e4f18bf313d119866b887d91ae5197e1e883d50692014c11c465d95122fd454046138c26317218ec31d19cd17fe2ff8fa48cb717fc7d1426d84da32222f1c5e31931196602280630761195e59480af062209d232acf7f1f02164459746538b1a15f459d46519d260f9c74a464f9b8a20ec6e3464d9dca2694773464b9b8a20f46e344d1940213444f288e1043505561d78155076119263f382190486001411c46479c060c3c70046459ba637546e28dc71b722e546d84643904a2ca2081cb25020a2d9c081464186aa14ba31fc3b716a20eca31dc39b0bb118e654c85a08c6f0e9431ac3fd096a1152318c18511162ca2314c37109d21612289cab10a262a021cfc39f16611886592810d16a2042230dcb29015e185630182748aff162c0d285648a531dec3c0821a89030b9c166423f848208fc10a432389022cc218fc7430e8e2c9c178803b03c10c663c7879104350b6e2948b2e855f163c2bf4277848a19ca135c78b0f0a086a0bbc1770ea22c9a134c94f1296086a133c12f16c604d2128ca971466164a0e9c47508e22cea077c9e717fa278a005c2670c2a094413482951a3e09ac18f83190016074c13b82af19fe340416d8323196a32cc6788cef190a321c077870116490c8e6468ca1064632cc677811119290c8e6578c9d195a330c66b8cdf19d10c6618c8cbd06460754669431f8646075418f8cd719d6002c6804615835e3522133cd5d1ab618546a582671a99185614a8d1b06720d1c195c1af1a8d0a561958615063a33ac14a831f19b1185667e831d19be339a18ec29519aa334c16d829b84de32e214ac26f063232fa137c31d0c2a186c14a829b0c2609ba30dc26d191518562f18c9a8c2731640308c5a8c23383c0038e108c1f39340028e4e8c1b396c4798e5c8c173c5c2788f148c0f181c7ba8aa91eed181e5938f750aee3dda2ffcfa10ace3e7a2facfc104ca3f0a190cfc900123f2a18fc31919860c842f18277193d0c6618f85f504da0c622fac5e3193917b67208b2f06ae38fa13ac27516510a966e282a51b8d17ae5988441082e2b322f1cc950162325a2e9ccef19e21cb439582428b83023c04245b587fe0cdc22a45ad96622b4c56a8963088116965988ae30ff22b4a2d1c67f0f4516865448bf91505167e4aa86c30d7514de7ac85371eb5167652e8bef14bd166e594827d04ea029c11c8291051a2cea2cccb290c0613e42cbcb2909ee1656053823889f32ca40bf84f888232cc45668bff15a50bbe20882ee84ff09fc594459395062f8c54545898ba62cc22c2c363047201541fb414f88c6053c234457f86aa14922bccb27035a15bc0f14571945e28c410d456d8f3a2c9a2b5c4ed0ad3016c1e8456795ca178c5984221843e088410a455b90de0bd4593455796be09822a9c28502ea098a2a7c3950472010c0874547846606fc3178305059514c62f2828904bd146e0c282748a2f0884042451391ce23b410d451181a6035c10a44ff87ae2d5c1ed44fd800a05a40b3836c89f70d8c1d844f9850a09f227bc27504f602f427ac287047113ce435886f164a132c277c0970209138e1b183d889bb28cc54044d984ba2d6413044d78a5e2de429444438bf6110a26ac72f0e622cf220bc965082d13464b188db13c9133e378896513c913167d386051f5113064d889ab048512fe6bb8d8c896f37141458dc689671d0c39d44af9f1209547c544799dca11e477344ab88021742254cb61025d128e75b8ecc89433c841298f22893f2ac454644859f56121224bc5030b9912565d685d4892320bc594425784ae3ed2242c2571f6512062eb8b8d0b9911fe1678b8b059511ee3bf8a8888c316041eb445f8bc2174a22cc6f713d111163e987d71679110e11185d884af3ebc12b8fb088672044407821a8863258421941fb965210c441281fb15f6) (ReplayFast.packedGroup 6 0x19846a6484f965e0d54426c5810a49109621684250209212e02880390d2521265368a6b048506ee0dc81bb1505211e1a6847303c92116678814119dd20ee25c84ac906f016c41b4839945a2b5a41bc03b0d2520d65988afd0cd920ce57e860508d920c62c18564905f0d44198482d807e1a4a050c0a1010d13162628b2e905702a404248299b8a20fc6e342b39d8a09be76c8eec83ab09bc0ea82b2904f0d84025826c904b3a7440cce731d0d205e7ac8a6d1eb500c608480310209082e6b8820b1ae5121e77284871dcd1f0e3e1856c90272cbc16d8b9f0a591fc679e8f4c8fdf36e43f6cd9b1b450b3e18482ce8fd737144208dc68fcb0d4c2924235846608d410a47e1844a089c10a47df8146031a3eecd710fbe35ca26bc4d7165d1f6e345821a89af0d4c26b47cf9dba3bc2043c0870d2d1f1e715833d1c5910ee182843a8f872a4c54e8b3c891f14a45414347891e08e2195c6bb0c16095c35f832b090a0d1a3e0caaf00111ef63b7877304351ee66d18db88f631b0429c47a385962dfc16847a1966208a43cfc5e10b9d1e763ba878d09022c9a32bc86b0f0d03665948603030e195a06ac0d501b208523b6c8630eda216a3cdc56f008e0eba3ccc5f70c0a19c23cbc8630f0f1dc442d46798cf209da147c28f07491e0e3c3878304351e560d482148f27139406784ac8eef0c0c16b476d8efa1de410d450f947a2cc42878b2e8ed728b419185f7165d1da60b9818302d91d9e3c48ab115011d965948287014e09e23b1c779096507c652f81f114b11d8645385008ebf218c3bf885a8ebb17ec30486708a131424281875b95c618f23abcb5f08a51d562f085670c7913be59282f109dd1d4e19b83308ea30d4c198474d9662178411885888e93143428582148e8f077c5be81e08407080c10382388e7f039c27284ac89af135c59746398efe18e239ecb2705e21cee0b981e08e732cc45708a2d0c791cde01e81bd0d251cd628386ca8e670e2c1c682148e6328d451b821a8e5f28d445f85008e4f23c44f1422f845e1c960b9825a8e473bc423c4721964a04345ad81068d972cbc30181850a490c5e18b8eda8d733b0476d46b79d823b5235ace991d5d1ace7378e828c2339bc744460d8c221832358cdcb1bbd1abe6e58de48d5b0cfc6da46479b3e36d2307cd9f1b750cb61968d8c835f06bc6b445ed9aa235a21acc1af1ac50cbe6a88d62862f0c5c35c8ec2862f0c5c35b8eb0862f0c5c3238e9a862f0c5c3078e84862f17b418b832f06b238ca2f6c5ed1ce10c5e32483170d6a37da324c6130d663782309c6070d623732303c33f0d5e36da19fc33f0d5a368219fc32d0c26363a196c325067e35e2192c1af065a35920d7c325035e354a01ac00f001a091402d83ef0069021612480d3011a08d404245ff8fbe084432445f5961a2c0a137c26f0d950ace1378ce30566181c67b432584de0c942fa8ce4895f12bc2ff46c7895e1b1a35dc6bb0d8d1c567ab8f668e273d547b3470d9eae3d92383cf551ec91c1679b8f468e073cdc7a247019e0a0d7237fcee31ded1bce7718ef48ddb3b8477a46eb9d6e3b3a374ceb91d9d1b9e7478ea48dcb3a4475246e39d223a9a370c3451cf50b766f582dc8dbf37b416e46dd9b86375a36acdc11bad1b4e6e18dd88da3365c6d546cf9b3236b2005c00b1b091b360058d828d97338c192426f8d9609bc65d46cb996e3342190cfb906410d1e7db832086733ee47de432b9f6e3ef214ac2951ad90c5614a8d6a80170a540058d6e85370c546aa42958d960cac1a3833905360a5468e46cb862a3562364c3151aad0c867dd832084af3eb412b45ff9f3a17fa363cf9b0bfd196e7cc865a8d7f3e5c32d44af9ee612ba35dcf71095d178e7b785e28c173db42f1435f9ed60d7a1aecf1306b90d6e788835a89433c3c250860b1e3512862508f268d733ab435bce970c8f3a04307c5ed1cd90d1671d8344868338e41a043359c6a0cd2306ce31065d17b61ac860d0c1e38bc2f68e428c1f183c728460d8c1a397a16ecdff05b90c9e6fe8326863737e418d46119bea0c5a1acc6b506b218446f986471c0918463088e128d6b3774359cdc90d6336cc357cd9d0d5b362c309cd75067f3584196c1af1a9d0c9667a82b2835f181c0d7833f065a34546798324835f06bc6a0460799c217d665b8ccc84db312c1364361989209b2190c361064217d47e3432186423f3a1b0c3610c0e17d47e2460786423f32257c4af1f0e181c7be44af895e3e422f1c5e31f0a181c7bd45e3895e3e3a1afc35f1f06181c7bc435f895e3e321aec35d0c163c7a1aec4a11e550d6e1ad860b1e390d6e2508f28868b0d141ad85ed1c950d6e3078e58868b1834733434186820d142f68e48868b183c72b43418c1a399219ac335068217b472343418c1e395219ac60d1cc50cbe19783350bda391219ac60f1ca50cbe3068e6085bb0b7419786471c190cbe3088e1a864f0d7c19386471c150c9e3088e1886370d7418d86471c110c6e3088e16862f0d6c18b86471c0d0c5e3088e14862b0c541a2829b1a320cd218ac1af1a890ace1598341065e0c9c68b42b3835e350a136c31b0bc609b418b82b3062a184a343c68700962c92284c509165d071e51b874510021a2a0e2c1c5038e034427d44f789ee2ca21c8cb310bee0e4228bc2490152145a355c2490d8e))) (q (ReplayFast.packedGroup 6 0x28f606f8696946b2b845984a338dee28ae44588090cad28a6282882e944f3c041ad43bf966228ec1df405d80ba1a4a512c21b04d61d643fa874494472cc447882930ce128863a4882e942b28b4570866e942303b410a4a0f81b6043a506cb270cee241a3a2c7450d15282e44d83b694130c141c34a078ff225a2501c62d13891b1636289b893ff13a4256436593f60d924fcc0df01c608524f9c5710b251b263648702864b0c9443784bf0416357a09ac56f1136085a098c13116ae04d2036c06d00e2097a4f8cb25012218824f5ceed13bf240477e84a080f701ec040825e80eb01d403e825e93b3008400c8b29060a13da457c8f311360eda433c807100a086a3efc021003e006427a87de828f33c40a38cee8e2b3ce479e8f530e2a1aec12b8867090a1afc457860a93af23a44e248418ae222a4280472b9d262ea474a46d99662173c5d786a08d3b2c9c0f48b5303cd05060a0872b16491a6e59486d910821a6c5ed869c93a71bc436087f7137127460d381ab0429042e0858b24939f09ac54049cd8e9e2a6452c415d82ba08e24e5c25b00f209824e3cb291b5e193c499cdb91b9d1be637c8932883b0bf45ea841c938b27b45ea89e293870a4c47785008fbf0e543ef44f5850a13d24e0c5e10bb1054e29281530a5926fe59885f9044617424dec95712b6086a4ddc8ef12ae27924dcc95b0db614e2325cdc51b8e192c4218b3c881b10344dbc33706de20ba4dac1c1001a0dfc01e89aa863b04f409f831d072919166ea86451b5e36e2165c2d316d20b2a4d9c21d0a6126c61eb8b9d07a926b60718692912b253444a49ab842a144434949a98d2a1dce3b989a58cee09da4d1c8290fd6090a29ec53d167526864a6899f93f627924cecb290c06146a4ccc0df1319264659382e70d1d085e1d98b9b0761084e10982171675263605586969317032406582149313131c59d498782aa196411c498591fe3d024c1c35503c9260659381a9129125fe19d823892cf2b844b3497d973611424bdc185102525e659785830a4925de59785830a5925d629f8b2e92e71bf437d821a92e304ac5b3812c92db05dc52b496b901225a657e8ad688cf11a45ce846692cf132c04b845092a713344f2489989e22262254c055095125461b183b2929721ac0b98b2692932c9c2b7893e9287212400182389283296c5ec8a60927f011c0f044fb86e613ea0b1c163167524f6597817902da031416d493b95c62b5a49cca350ec109e6594827d16c209e2097c055025d24de0b982f104b524d637b89339402279246dc4cb0f351d8646d8760925f278c393892e9263084c10b81d2925f23bc219492d953e2a32495c043076124a6187888b165202bc13a492795fa24a22adcb270ab6249a494cb2f11f62ca2493c173006501be097806f025524962fc86090ce5248e0238573075d1c965718567012e1c92490c3fd01b6138441d491f9ae235cc10882190471246e2768919815e118a2dac3ff066e1d5c2da491783c2030434749159402279a489c25b0186097a488c33b076d243e0c482da921704f409f8b3a82e305c40bc816c8ea70ffc1a987529213058411c4907964e1d3c54c867c90d300fc413c1ab03c11c061b4874c8cab112c5d5844c86c310041acc5e108990cae32a8f530e2a22bc195432d86c2357c592882719960d6425f885106591b26434870086bf19541af44a190d21282309c3610d9118363e3860c866b1f1c19a426d86c209b43098de486831f1c1a046e18f8e1b8218ac36106290a6e1b0829a835f09b41b081ae852b0d8414a46ad86c209b4356460786c209b4303490584da0d841ac464986c209b4324490384da0d843098dde90df0d84136832c864b0d84136832483ab0d8413681d4867f0d84136833f1b751b4600586d08d9f002c367431786c21f1c13683168d77195435d44af8caa12ba363c6550d8d178e32a85e28c171954305470590de1c12381c86f0e050d6e434835a86bb21a4783835c920321bc79948ff90de3cd247ecb250276010408648fb830a05b247cc3050a6523de1a984628067078401981e6836706cc0db821491eb2c9425e803091c30b4c5b782d491b306fc0e0821491a71e3428948cb896e374a33fca8f152a2cf22d1cb270b4619fc3ea88ca91a32c9c17381ad03c10d5e1ab8b2e8217042c5a78108919f254c4aa821a88fb11f4466c159047118ce593863311972f642b648c9807a0412241cdc50546371a23ec47d09062cea463c3e500860ed2462c6a5165d230e1bb837d04292306598880915fa19c245dc7990c0622d64048b2885673af423c82b2916705dc3a782628d9b1cc4366821a915f3d8c7a48f4c915b3d644248f5a91570c1406682d0914b09b41b083250cc212fa450c9fb0dea279244fca2d0cdd227617381ad05a919ee1d883d50cf6018413b489b87c20f8c59d4899850e0a142c2889786c60d2c1ed489593ee2792449cb25020e2d6408544ef964a011c26584ee911b3a8432848859d3a194243dc2570d7e121443348798a822cba42eca9715151b3657088a914b1002e1b086cd10f2357c439885d001521e618a800a90e7082c6a5486f9e5a143c79743619a2205dc689426d90de09b4343836090df2c9c1b0804d04d921a67858f090999219e7df832090bb0a6c14a4859819a06ac41b4855835a214e2c0856490a3) (q (ReplayFast.packedGroup 6 0x8dc200882304f611a4581816908e20e9402282a905be23fa07ec2df043a1d5416980fd164e087416f855708021864311814f08d226b453d40fd8ce203f40578305165e0d4c4fc8823133903f629c809d04b619540b980fd13f104b63b3830515622a043c6899f07522c9a016cb27008a078c016804902592cce05a827485532c9c15486190c46084c347463788c62eac23243a985be0ea21beca390b261d9c558899f0332066c469837d0c6e0c145608b27000206540cd82df043a0b540748a6f13f20bf427881730066079c0578b2f030a180c14080d109ea0e941a684648c6f0df451c85931562267c59387670332066c4698637165e0b7c11488ff0b6e170c30c85bf0c462ccc4b189c5083a13c41148b2705be2b0400085c114ee1c944d6898296672c9406684ee94ef2c9c48b8171007e08524d6cb27008a24c40f148bf964e2c9406684ee84a70acc4ef4145828a094a392c3a5108e11a405282388c6f2ca44b18a390c6a0df4558899f0b2618dc59380010fc2038c01f8ab68c6f293c4b18a39164e00040ca819913860b7c59486350b8218dc10a8725164a24744e2463781c600fc55b437d9472164c5608ab1133e2c9c3b381990336234c4b18b370c6e28e43b380e71562267c59381990336234c4b18001032a18b445f8a390ece06640cd88d3166e164c5608ab1133e2c9c19e89ad007e0df41d784b4935b039c3168b27000229da45fc9c306ae22fc59784e50bee104c2318a7701ce00fc1be89ad024e11fa31bc63705be2cac5948a4f0c692cae182897f843a238231bc963147200040ca819913860d5c45f8b2f0c6e0df4593803f135a013c16f81e3122e13941fe84b5074a2cac4c34637964e2ccc16f87e111c20c1459486350ace2b842e0821502e600cc0f389cb04c203444bf863696672ccc1ab83fd157e2ca45718634966f28e454b859286371f1c18d460d8f8e1832193c7c7064d1b7e3e386de85bb1f1c16e4b338f322f945994b3584720e9419d8452966718142fb866e846726741198b28965b159c3374b2b814a11aa591c197147625a2590cab104d62a3258fc0bb0172079a05fcb2f06aa1a9c05f8524963b010410c89908bbb08a417088fe84cb177413249cf964a010439041c78eb2071a4b4cab1139d01ae4ac896880cf019c035846280e711b40398462963717dc3028672963312d41fe84ac8eef0b7c3bb488d9d1a223258bc3fd080a0c4a1ddcb31129a0eea58acb3112b219c23a2ca310e892c4e118841b01561aa23f6cdd30c8a193c3f64b1180be099a587c56715c6096a43cc97510f208e2586c4b71b9d2c2e79c8f3c928721e44a145df8bbe0992436c85f10da2cf2584c4cd13ee1e6a583c7d30fae0e724a1c97512852c16048810e96072ca4182827b017a09d257bcb2f109a1604578c0bf0d211f7e04887de95df0c1413a484d909a2cba576c193032e1dbc3a187590fb528de51b84b293b3028c4ec4979965e061c4bc4aeb85120a0c59d4ae981721362572c0a302612b7e3c6877511fe0b7c5934add95322b4a56acb29050a05fc13c4ad38b022312568c3db16ae0f5a567c0b114112a465488aad15192b36400880304352b2e2c7805f07a127c6592813913e1225646f889487d30fa45974ac985f2150c54442f791d20bda1f4c58f07d12b0e2028670958315dc54c8b26957f02bc272846295732cc45168a54956f06ac01a47c79be20bd46f742958f8e0a5455a8d66852b0a546bf4ab59ae235cc5c38d5e95673aac75484048fb71cc43ed4aab8ace2b8422845a98ace16a43394aa9843e141c47d4aa7812e0bc412d8b8904b100a6016802903d12a86516875492a712e44a94907964e218c48343e9965e17e41f44a9d96620da43cf4a9b836220da549cb250996011c0814a87945a10cc56b4a7d8d8614e253dc23909ea025453cc07500f601b4063499f95162f84540420b9a9a17b45938d7b1afa082c6af832e84d309a44cf4a7785be1f841664a738802074c2354a71964e05d410881e694df03a420b89e28eef08743bb4a6d964e1f443a5868094d309844e580d106c5299e13b804c94cb025c12d4a6389762cea52ec2e101b60b32467c8cf1081295e1308b5f04c529564a686dc94a7371414f8dc688ab114c5af84549423179c132490191de23c422048ff859a2db416946dd95c218d2247ca99091d1b4e36e86d31b8a371c6de8db1172a36ba457c8f115052266170822905ad1d5e11b88aa8c6b2cc431e8be90cdd0a3e14787570c691c1646f88ae8e07286c44c435d86ba1c1219ac35d0e050c6e18d8334862b0c546bf47c7852a3602382c8ff0e09128647f8f42868b12847748efe86830d043e383451cf921fe1a08e788b230d0473b44a1894224021adcf0306b503ae0758a1085f3164459742f585ea2c9c17c887f164928962b88a24944300545104841833221023b5c50f0ed5259e2b38966913f227c5984837819620da4afcb2f06aa1644292479d8f121e72397c95f0e5d1da60cf87688e6f0dfc39b4a29870628a2206c50b081924e61bc85050ea514f64b189388a6f3d647ad85370a791de63fd87410ef21a2a45bc33d163e22da2f6c6130bd9292e3618a498db6109a362c7f70d8928265048b28948f200c400813391e223bc10d412d82662db40964a4395fa19b2520c5050a0e085251fc7ff0c79) (ReplayFast.packedGroup 6 0x1d643a24b61847e1732585c6db14f929be4818a6e8bc7178c43d4ab3952e235c5464aa9845a05b2537c4bf10a20c92442ce7f1cea3a1c4424a6782e6085248cc1731551182630485f90cdd241617a886b10910a7e6e2829f1b8d1e7e10a816d82e605b2349c41306450f0659884090f3d013e1b183c100e500e601c804e851f237c3c5828e878b00fc34983c507651fee34a8a668d7f1afc24246cf94de2462195c6cf09422c2c195432594de1fec192432d8ff629bc19648a594de1fec45246b595661ad2136c7fb14de09b2375cab30dd5128e55984a2835f1fec0d746ad8ff629bc35646078ff629bc30349038ff62412324c7fb14de1922437c7fb14de240a3e3c7fb14de21ba0eac7fb03a912fe53784be867f29bc3fd833e8da329bc368400b94de002c6cb8dac862f2acc53787fb0f8e0c5a12bc6cf04ad1216367848496bf2acc7594b5d94de36525adca6f1b212d665598eb496af1e2454b8a2d11ae127a027c04f0d25282e2138a0a96ab27ec37b89e496a300fc01a4b4f8dee216a43dc6cf0d8e21ea5a6c4b71b5d212659381750d3a0344130424d90f209344244b4b8ace025c32a49298c6224a252dc007167525b60bb8a5b180a25b25a4cdd11b36191a5a3c097161d2d1654c877f150524fe5608a99127e2c9a5a1c8790a4d2d06598894d0e7125e630189788d5f1abc18d4b3f95822a0a51fcb3115c628fa59ccba307592cde04181e096472a5c5168a8289d719b46038ac282bb0584072823880a701fc029815c865313ac1944b17945a2172586c0dd018a07a20b7c17902de05b245ac5f70c0622d45984aef950223a4271472b8e5639fa367cb2f1f4e18147d4464594de365436742a39b7e191214fc2a3053e08e2537cd8704563622465cb291b6236f44654a63808a0f9410b4a1f808a13ea50cc62d0cdd27be4c28f5091cb2394475821a939f01341d7479583621e524e4c55713591a1e358860c809b1a1c0268b26810b02b42018084937b0c144fc87a28af70dcc44d8b3b0af60f6a4d4c6f511d626a24d6c4f504720254131499d88d62d942364933874a100422b49198ff61984593891f028e0c92461cd9b096e368c49948bf860a039c3d1488d964a024c265810a904f0c14066889c8a03086c4de850084ff13d413f46798cf21fee65980e919691e3e6d28db916191d760578aee8e371644745471591ba238c10d4711815a118a374c7fb0ffa086a14cc3630532226a33cccdf03a9196607584e1163113161a484eb07b512c63168a5c89371e3c345445d82ee2962213c4b114c50f26593803b104d0df605880af084e2ca2147c695051d0ace592813b139d0aa63018918851f1bd433c424786aa180c48d420f88ee02942ea412d815e18da07ec31b1b9e378a016c37d16462ac42c9899f150225a43c6878b01fa04b45978b2705be2ca422089650f32033459280e9048e02c407380e314de13c431b835313f21d544b287990c6e0d4c1248b27158200b43f08173041e2b8c31e84010e9205c4392424781d2033459287b10f322c9c14780e90a7202741238a9302e61d544fc833714fa1952147c755041d04b6558899f06fa25a409686f1117d091e07484cd09360c4a0ffc5cb0b860b32096cab1133e0a3c5588a810f160df407e8b29088225a44b282490f1a267c59387670b262b0459787990eaa07fc107817502e62a5c12384f105523b442c987671562267c1be896915021e3407e8b290f1611045978479164e25943cc875503fe083c54b8e6b1bb636bc6a6829b052a36246ca8d9b1b4e36f4560824902ea05cc1238a19152a2a3c50f864b1ba6379c19385911966337c0ea820b1b22368c6dc8dcf1bc60c6c739888d0d9e1b4c16e86e11d1a1b8c5598eb50dd21bb42788f39139227ec77c8ebd0d923b2476e8ef1144e04b41ff8215007e2ada096c9fb099a337c4b287550f322c9c5608725008a00b40f180b100c614e4749809d025a117422842a986262c5c46184b50e4a011432c81e2851f2c9c277427b87fe0852123c9e313de0ff446184b513f60a3c19b8215007e20b41e48216841f2c9c16f8ac1006607840f3820f05be13c412380b10a72027412d825901a21c941ff87e1007d091e27882df0c6e0d341a9803f0fc2272c1238260841f278c4f783fd099a27ec01f820f013a096c13d844c841f0ff429c80b109ca083a13dc3370fc1091e0688238841f18dc1a982df0e4a034413087e1007d07fe4b28b2705be1e6456087b1016207fc59382df0f322b040ba824711fe2b8c31e8401140613c4016872483ff00cc0f381ff05be08a4200814f074e23fc4f1830d05fe186427885d50e4a083c0e941ff95c618f20a7c2290c5a23fa096ca011cd607fc4b28755164e0b7c6c48cb303aa082c6c88d4d1bb62b042628ab31da23da4547864b165e1e64236846301621ec429c8d9b013a1c4438d8da319e233246dc8f39064a373c4c286471bc61ac418d860d1ce6184474e8eb30566277c38a8f9304520e9c47f8913061a18644d683a481fb2ac44cf837d12d22594540878b0f1a2c9c3b3859315820c14057812d01d2033407389e306262c9427884cd13f603f4401844104560b7c2ab802d074a16d44fc899d165d03f605780e713c613c43ae8637060a2c9c56080fd0eba039c4f184f1019a2c940578305164e1ec4571863d15ae)))) (q (q (ReplayFast.packedGroup 6 0x3e4c5988f491bb60be439c8a2d15023ce40e744dd964e19447358ddb1a9a0a6c14a864516ba36a436982dd0dc239fc37388cb1bce0c9c2c88e8b1d422d643758b29043a3e4c5988f49165e1ce479c81ce884f0f7c4884271860a0b520e7cef91652180c6d88f6911e623c44778b89159a230c6f1831b104a2d7c37f8f591eb614643b2887880a319447358ddb1a9a0a6c14a864516ba19e41058b5b1b521b4c16e86e11cfe1b9c07888cb1bce0c9c2c88e8b1d422d643758b291b62013c7c98b311e922cbc2768b2705be0be45608739145a2a24545878d0f161e1459588f31e720874301835505be376c7b48ef911de04cc56682491186378c18d882516be1bfc7ac8f5b0c6e155c28a8975014e1b0c3a983630472085402883f681e3013c03240ad8fc205b2032cb31145a1b72027c4ed165e0d5459385f7039e06ac0d3838f08c6167c0568b29165e17dc2768355164e073c0d381ab071e118c2cf8065015a019c124846d0f1a08a42c6857d05be0be4138862d06e21e8c25685bd009e1dac54088f111de2894131816901e2109a138cb2f0bee13b41aa8b27039e069c0d5838f08c61e347a486791a9a163c6af832f04162d6c17c827104522b04544850f145a12aa138c271145a2a0447980ab144109c66ed8daf0bee08a47ca84ab1df22c9c17c8f69169209c426e45bd95821dac544459f87de2882138c8f31711073e0e78b2f164e2ca411485f706aa0b7c13888ff0b86246a138cb29045217dc59382df095617dc1aa85bc839f08a459785f70b1e2c942768355164e0b7c17c8271039e27ec3fb8b8d11e623c44778bbd145a2b8410c890114ea2b5c4108823103e1f143e6806114e22bbc03980a703fe16cc23280e900f6167c5124bbd965e17dc11487f7095608a42fb8355164e0b7c2de4b8d93ca03a418283a68b7b23fc2de891a8fef2c941388bbd146228b46028b8d0fed2ef65928b2f0b1a13b413889fb039e08a42fb857d06aa2c9c16f82f9177e08645de8bc1045217dc2768355164e0b7c4798b8911fe2d4c2e1882f14ee1c925e0c9a101d20e9c0ff82cd05fe11b430c81d2977f2c9459784ed04e227ec0e782290bee0d545938b8d13ca03a45a983c50e9212aa5dec2290bee0d5459382df0b7e171c28682cd00e6019c074874907de2794434802514ea05d45774b8d9f2a36bc597858f09da09c40e78ef9045217dc7a486791a9a357c197820b16b62c9c6ed8f6911e62e245a484aa96a7106c5d54b498ca239ac6a6829b052a19145ae8da90da60b743708e7f0dce36f43f68de7064e16447458ea116b21bac2fb8355164e14547ac8f390dfe2d7c412831b1bc62e3420083a508d909c60a78b26839f2c9c5608229165e17dc59284ed06aa0b7c17c8219039e143c25541cf85f22cbc2c78d5f1e922c9c16f8b2506aa13b42fb8229158208640e7857515162a2447988ef04d609c41d38b490492038c3a44b498d862d223fbc8a104d227ca361c17311f508665168a8b151223bc13586c311fe0df42e18462839f08a42fb8f95039e143c25541cf9a9a19e477c8b2716a62b042fb832f164a13b416f8f6915162a2447988ef04d61bc40e78f591eb62c344ba8401043112ae2f084aa8433083c2c241cf8ca239ac6ed8d4d05360a543228b5d0cf2082c5ad8da90da60b743708e7f0dce36bc6de87ed1bce0c9c2c88e8b1d422d643758b271e7208a459282df0dfe2d7c412831b1bc6271c5c684bf1ae235cc0e782190fee10025ddc0ed078917fe2ff8d7281d703ac166471188361c42539cb271442004401f8a7712a109c62c6857d06aa0bec1388a7294430e3c5108214976f3a745af4bb596622b9c401863c9323011c4c843cf86220c2a1dec3bd07590f1e1e383cf0c7d0fe61fc8aea97670cbc25f43c586ea0f124c4c89b13112ec627883c313d213341db42698de209a24c4c989076d23e606688f8975b131c1db436d87be0db25d5c0ab08c52dce12e8b7304bd2ea625f8da4974f2e6411c4ba5897e191a2cac3a50b292e863238686973b3a745cdcb5f1d8922164428b5e97330d241ef83d8969317ec4fc80af08320cc4091846293470a7c00289a2938f36944e3486990d22c9a4e3cdaf138e36e45a446ff9da23b2c37f47f789da1fda5cbced913d516562368469069216525cacae115ad1fde2f083a508da11a41a480b1047229f43fb89ca9727378c18d4b8f84720d8c1b64b8d803e008c529891f1b9e2e2e25f8da51b7102260448696921311b40398908809f07240ba804f07652e2602283e5076521ee0578b028dff3b7437f87230d92289c38389851ea23d84305887a87772cc456683ba970f23a40164331869e0cc2505c3711415177e039836285e70bcc2ef4b81904a2d7a1dbc3b716a60ed2324c6490c19053e16f814e8fa31604597424d9eb209347ad474b8fa21d2c3444b7f9d8e3b6423c8eec8e6f01640658736806b00f401a4b7d882612f406d84ac96f302bc4b84b7792e627925bac0cd05c219aa35ac5db0d411ace35986b496e312f41d74b6f91be2a325b6c0a304711f0e59384450f852dae09989a08ebb1d74594492d8a32186a46bc8d712592da6405868b8eb21a2a536cb270eea2a645364b67967a2c2e4438b4e900f201c5854b659116216a537cd5f14dd2d8e115880905be0b32412ce7f1cd6194441247458f0a) (q (ReplayFast.packedGroup 6 0x142c28685210a1e00fc17c8b2713f20b7c166878d1502270c3a6c90100d50f16597850d0a3a2c9c1e288370e920e3c3a643c5964e2cbc286850b13f2143c1e28b27007e2cbc3c288370e920924099826b108228844c943c5938e0f143a485c093272c944c98a0293872ca41828837072e1d2220fc41f105d233e0ca819b119d06660ca8199138509a60c88268896308a425849b58336202c57646df8022003c4da43418dbe0d0216ec2dd06811b8636f86e086730b74370425784ae0ce2375cb590dd52ade5ac8eca94eb2d647644315862a2d7214ac29516b90c9e6f4832694e735f45ad4a718c0a2cba437c0cd10dd19661b886588d87087c36144ab89562cc23a5c74b164d25e64bc8b2e89d713ac5984a55963a2c9a420c1951081220652a8b308feb0bd444040f18aea03c23a2c7f50e8900d606580349443032458949c795822b22210c421165d1e3e3c789c682bb02040ae4a1b83562eea41bc1ab106d0f160d583c4895304ec254486f85ce19a2335c2df13a219aa28bc08f0a2d022604f80888eef06843bb460d90de18324fbc17503bd275e04a80c69343222c3f9885a80e309d4038827c9043373c357478f90421e3a1fcc3f909e90c5e2e98316863716740bb825a84db09b418d466b81ce19aa458ca97116229624bfc2df12fd22fe37886f504350d0e1b1823906860f621e6ca1b13ad0f2e10e88be82570f2c1e6812a92d312fc307426f84de0d6a105c20b16b5246e592804705ce041a334c9d10cd124462de88f78df604ca412c78916c920864108dce8cb720945cd45df86aa177a257ccf1029633ba242c8df145a21721afc4af06be095c32d8339090a0c82461c4ed16a521a647888ef1449134e02384d30aea0ef2134c19704d120de0718b5090470c2416b48218c9e36c2358c6b10c190cc60d381ab0662274240fc8e90b791b3e2508f508d632e9435844bb82be08e2028ccc91a9a014425f80050d9d12067358e7f0ca21aca198c38f06610c8e2888480807f0c8c01f82f911be16f2191c789007e0c8c17c8a2d11be2172209c30507510c8e25d8b2f007e0be440f8b31164e0b7c59486030f1a2084209862d01d60c8a410cb270f1a2cc459482df13ee237c5c6481f91be16f23fbc9c7096e373a3b5c5c50b5e096a3b2c2f9145a1e2432e4751952e1c4446f86fb0dfa15c4545471193ee237c4f246ff89ca2eaa349c0bb1025191659885f70d25074e1fe81d308d903ae114850d0a1603aa25dcab9165e00fc25d82f911be21742fb8a2d045212aa25dc8df05f20cae287885c85e73bc47628a271db20d744f5832a8433379c193404f9eb221e47ad403f807e013c17c8219166223bc47884330e7108663c485bc807f2cbc2c7803e81e3185c25d82f2807f00fc17c8b2f009e1e242de84ed04320d544798b270bee06ac0d3838f0ea203c210cc3550bee142c078cb2716a6274201fc2f9165e03c402787890b7a00fc479864511de23c4433888b11d20d544798789164e17dc17c82df04322c9437b84ed0802118c03980b114fa086c3ac87c50f9a018453884e28c8b2c9c59482230d862e241aa85f705be13b4388851514e60f1401082b70b3100fe17c8b2f01e2013c3c4803f0b79147e0238b70807f148447985f7007e23a447888ef0a1e23cc3c482f91116219c322875909361f143e6817700c22c9c5c4850d0a3e17dc16f886914e20e3c2768073174d1916285850d164e04cc124821501c60f1201fcb2904461d94285850d0a3e17dc59382df09da1c4410a803f0766245c1b140f1809e0be40788b310f12137231fc3190ae22a221e3c5f7042a0e3c47b40f1965e013c17c8ac10f122a2428784dd0bee08a4255404f81e218fc1e3804e805b23a4516802c8c7f03c417c8ac10c7e08a459785f7158203c417c88e91516143c51684aa8c7f2cc451688e9151503c607886ff043a2cbc0278b2705f203c459886450f1a137437f80650b7a23cc31f8b8907be0c142cc46ff80ca2ca236ecd7b16b51916078804f00ca23e459443bd877a0eba078cb2f164e013c11480f10356069c1c7859f01162662078c04f165e086407845bd950a301454045158e921b0c2cf421984522c9c023873d04320e3c2cf808b1331086606b83c481e32cbc02780f1045217dc1aa8b2705be0be45608515019a13b416a8b130b3e05bc2de8229164e0b7c10c84aa8b7b27c41b184ab145a07fc545846311e6049c1ec4515964e013c02380d7156d073e2b8826b151103c6593850d0a1614440788ac1078a2c4c3a440f18a1e2c9c17c8a8915161e144798133049220dc3a4404f964a013c07881cf166228b45c344dd958228b454441cf85f22c9c0e7821d0c5a22fa0e7c8e913f622844f280e90de20c141d4878d0ae22a02078c04f1652073c03282f9082618b43b580f10f1a23a454041cf964a27ec02788e913ca1bc44e288a10ae225a448e884081e318b41148b2705be23fa028ccc9164a353459384bf064a1f742e9404f965e03c40278b290c060d5459380510356069c1778abe80a32ca459382df1655013e02886511cd6376c6a6829b052a19145ae867904162d6c6d486d305ba1b8473f86e701e2232c6f383270b223a2c7508b590dd62cbc0278b27039e01440788b29043a013c598867904162d6c5928b2705be13744d080e904e1073e3c68b29043a) (ReplayFast.packedGroup 6 0x6d410a45db83720c2444c45d19b9e0c9a28fc6790a3d173e75086ea8b571a1c32781ee8b3f2b0452c452383de1ab432786868a3f17b436e451593222c9a120c24101be1e8a27ec8690b7913de3f5848305690f0e1e185de89ab006c02744d3808e069c39e44b191161e242584009943a2bfc448800886430b7c3f088fe80a3337c028425784ae0c82263c8df150912c64328b4e892308fc141420d841a08e21adceed06b50a0e066828288bf10043d0445996fe0d6a221c8290ba5109643f8e8a847b08f4351441f97a612421fdc1a902d901466d78b291b36357c6a68cc90cf20cbc0288b2487f333c426a8cee878b06a448c414b8bc21004221405180a2191c0a5406f8fa201ba1e0c23f05ce0b5a1cdc0c50d190e5e07489f085e7100422f42c39772173a14cc37113fd0a2641b840d047d052e343882909060b0c6788cef0ba6052c002829e85070b9c0d08822849f0754197414f9d4229d2075c0a90d2d032e7458ea10dd61bb4179406f80de03ac17c878911be16f2037cb2700de2cbc17c80cb01d6053c258878d0cba16f42878a3111e61c54124841f13a1053e3a888df0b7a1e342ee40f18bc2025c12f40eb964e032c07580cd09dd03ae0758b270196011c17c803f01e2116425e814e81e32c9c07880cb097a03ac0238b2f00de0ef456087890d4a143c322414f877a1e2426e40f181d6032c597803f00de2c9c2be858d09a62d5447980f1106e08a45aa839707f103c659485f9053214841fd40eb81d62b8451684c681d708a406582f9165e01bc59384d30b1a15f41e280eb05ce23fc066878d0f4616f417f88f3131103ae2f486b481972cbc01f806f164e2c9407880cb05f22c9414480eb145a19743c6814e81d72c9416f822905f20a24127878d01d60f02127c22905f20a2432e850f078103c62128a2d05f213dc5978789164e13742be858d007e2c9422c8ae112d62ca42fc80f104520a0c127852104f1093e597803f164a109427b845915c228b44b582f9164e1e2426e822900de093a065c76505f20a243c480ca85131c4446f86f10dea15c442e428385120a0c505424f86e2107c59485f91436138c33580e7073618ec0548697049e282222ccae105f22d544fd86f711e223bc22c8a870866287450b8af3132a29f43c481cf0cfe218458544f7884a2b8451684c7964e0b7c11482f9165e00fc03788ff078a1e340d38a8111e61d3459489bd083220ba212cb2f00de2c9c1fc83fb8bee08a425543f98a1a2ee441b87490e010e5e07a813304962a72179ce8714ea2edc76e82f280df15440374039807208520e3c6fb12e61e0c0e3435f80aa01da198cd9b1b46183c3fb42119dbe3bc2095cf5d06bd01be037812b05f2237c3c485bc83df366c3038687169a18320b5c23d0421032e54b865d150a143c0f788e30c7e03d459489bf0bc101be095878902560b24593806f165e032c17c816a85332ca4111829904f105ae2de88f3165217e459282f1044627c456a8363076e132a065c0cb025600fc17c85bd11e223bc3a28a2512e61b12065c12b0f120cc41cb8b2f164e01bc592816b05f216f44798b290afa134c14c82230bf2032c0648279030a167a14cc299175a2baa1cbc3311652088c59782f9164e16f4479806f164a011c0b583f90c2e12f428f8923112613744e3850f072e242a1fcc06f164e0cc4597812b164a0be440f84d30afa16f447788f11652088c2fc88f305e2011c0b58ad513e20d8c1db83b3098e2b04575863f04f2092437d818517620fdc02d859e866304ac164812b05822cbc2fb806f165e04ac5938b2505e227c401f804706620d8c0ba82c710922c340f485ab0d250e5e2f485db0ba10cc617c881f0b1e222c59284d30afa2e7c2de88f111de219c47982f1008e05ac1db83b313fa2b044e381cf0a1e1b6c37d86ab06ce04341fb890b00c2176c3e2825f02ce243a037c12b059201ba14ccaeb07f60fe214bc299052e226a195c0210573028c27b421196520c441cb406f8c5a01ba07ac6ef100d01be0958667007e2cbc5938b5511e61bdc5d8806f11de23c416382b9106e1864594822901ea1452037c58f0f122d5447986f705f22c9c445880702660b7c16382b90eb21f143e6806100de0fdc1b1817504221a72161cd4d164e1a1c30687eb056b17fc6b8412b965e18b409588df05f20cac2be861902d6237c42e85bd0f162c9c16f88df0e2203a4242857104d22c9402385e10e42109448585e90bad04ae5978b91078a0ad40958b2f05862c9c41b859f0b8104ae5948b2705be18645c882f9060a0e9c3c681a70b7a04ac47888ef01ea0cc2271c1a70d850d964e883a685ef3d644a18f5a85872cbc5938b91078a0ad401f824b034e05b40b9852305860bdc0998a4b09550bde3168b2705be2284134821b13e6210449f899285872c9c277416395fa20e2098c40d06d60852095c12b01520fba07acb290afa2e7c2c682f9072e02a4161851902fe0e1c098804500fa03d41b18239171e0edc27e816285872ca412483970152073c0bf8387026215dc03e8950856b18b41e28b2f173e00fc59382c301d20bdc41b80cd164a0ad44fd89e51386092c0b681330a46292c25542b5965217e415a80e9058618b45938b2513f60d944f284f111e620dc4e1893d030a09d408f80a309c5270e06f859e878b2cbc1e28ae10b7e))) (q (ReplayFast.packedGroup 6 0x92c3778027042a180c2b3811b024613e42d4834395a22b4c29089c7153209d41d98b270146047c090804506851c5638a8aa28ceb2a544388a0515b619d25d6caad151e2a225d5c8e90ecd2e9e5978b310a1a142c4fc4b9b97361ffc5988b2f0a1a142c4fc4b9f93ce30044f247a58e9e1e925cdc927165e143428589f8972b0d8c5adc33b076d249e5ad8b308df3264477345a987be0f9453d413794e216a2013c137004e0852350c3a5089d112e46f86f881030204225403794e2249c350402980520fdc03180368a6b140c5b2431d863a14d429d890a971f15bc1b98a62971b0d545974b2391be2c8a3f2c7e5165d2e161aa852696ff1ef43454b7d86760ed2341cbdf0d052de620083a508dd1cf639e8b26905b0084011837306c60d2c2c08ad0892f17dc24b41b183620dfc4164a5d8fc2297206bc0d7007a01721ddc96312ca105c29488ae865323bc47883ba831706340c5865306512d6e5168b5a911b2c9409c888c80071304001834696cb15bc5b24b7194e22bf424a4b6586e6214a51fc6f7164a0b9c592809715251cc604b8992838f1bf437d8731038e258c51f4b5f8bee10044234b5d880218f25adcae30d3d25ae4b5845082ab15bc023815496b313b41aa8aca83e31d3c54c81f0912f225c11c449f91d2127a5a9c2e10fc20b525a8c9df08f23bb241dc3fd1075275e05389d6969b03a442b82d48d5f1abc5c188f896932cc451685a48b132bf45a442c396620b0c2c44b49928a28b45ca4b3386aa13b42374b2b8622017c100409f964a0e5404f82389063105c59846cb965e0d5436541a5834a20c2580cb290042006410e859894df19e453748a5914a0c945934ae5803e006420283a508cd2a6e4048824933f0be42c0899e939f0cf41d747c786e6273a302c9fd15c90c5618a8d71052a0a6c6a68d4b170a35ca19fcb2f0c0a2c02136c26d0f8e0cfa02ec01100b924165978b2902fe09e4072881290cb219448249778f8e25da0b1c95902c5251e3168b7c88d3256420284688d2f08c434b457f86e615fa179c2f316610e5e37b839689631fcc25844dd8ade13722e6c50d047623ea24acb31092a173234fcb310ce6300c31e423d881e08f2043c0c9010d107e594841f0d3d18ee1c48a9a81eb251c07a419992c606621a3c3471dc9082e31d820a963b02542274b13803a00643e84b0b8c06119239ec0470e79115619d847308a91ec64b287b090470e944114aff80960412551ca2d138500be1ed802f07a11b5e5168a3e8d7b1af436b42b995aa1d4459482b90c511d1e3a38b2690fb2a8c56d887c816f02dc59947cd8f9a2cc22efc5df06aa0f6a578c2f9151129be53789bc8ddf1bbc598487d90fa19d246bcab111ad00de01b81e88bc73d747c985e2890f28b44ff43479dce121c1a34aed8442097a572c2df14c629ea564c7ff15c619ca55fc11f070d2a9603d854e953b10dc0874829964a2c9c0238828950f0cdc2264a29866e28a2542c56f042d1ab63568b308aa708ac40487ff0aa62ca253eca99164e011a53cc08d1331299607486f709dd224e2c7805f11262b2a52ccb270ade1452525ca2d168909fe13f8b2894872cc4460c9590d5b1ab460388c0847b023411e4a1f8e9e2b8c52f4a1b965e1d241a583e8942b0d8c14b8a0b812a2dca501c95b079927fe2b385e10ce527f610e82df0aad270e54b8592937f1b74330820a937b357c5938d4b0cc22eca4d7caf10a49269e1238b28932b0b842f0822914c9264e11485e1122526464d389af167925ee59785f912f5110e29184430d0d2626597835515ed25f659280430276041a4bbc33f172524ee3ff893a92e72b542c2496b80620e924a8cb25099600f4081494395aa24f611c836306962b4248fc56f0032006c50f491985e2299248ac18706220a02414cb25122e0e54390410b80f220a204fc0930215021e04f8086921f2c941788041020522ae17884f50be605d426c4899867624ca449cba307a5224659885f70e92175a42ec50f133e2f8c0f0405d83660172227c97d089d20a6040897d105121066d188cb1b7e1fb2417c8df12290d96173836488d3007c00c80a5074a11a2414c08100f2113a1ffc3ff06a60792411c60308dd0bbe17782a88f1f0d54039433f8cf2184c6b386dd1b4a0cfc3c784be900f0d4c15447fd8d0a2a943d2460d8ffa14e20f0ca99150503ee6d8860c81ef03dc07d81e08daf1b5c29c47f79662105c31e4697801a0da404786968fa3247c3308b268f9b202433847a384561ffc5b946af85c2087445544bf8cf2184c6b386dd065e12fc1988d9b0c0e09b45a686ae8ed315bc42a47518032006c00e86288e2323645ba45658f2a15bc2b242ed89da0bb230acb29030e1852380c6850ad91bbe219863c8d6b0f7c35a46c589461bb214bc3df07ca0a5a101c20304010a76431874f0d010a5e14e82968d6b0d241ed45f389ea17cc11c46ad96622024521415789ea055c57546ab965e061c4bb43d580ae0f52351ca99145a2962349ca15166119ae062825885430a3444d41bd8fb208020dac1bd03690a76150829d0471199e1168768817f2cbc2fb80be8bff017c18885fe821b024408645f3812229e2194c5f30651191617a886b020918fe0c382748aff15bc2bf463b8bda198436e45db8c5603342ed461782722b922ffc4ed16f117761f289b0836b) (q (ReplayFast.packedGroup 6 0x16042428a2d0ace2b8c424863714c601b411c8aef103a009428c879e8cff1e245d5867f093d24ae3c28b6e92532c942ff832d99be2c94422832c8df32c9c33b86328dcb1be477242e992b21014123426585d218642ba82648ccf143433346e38dc61b943958e8a865f19e4197414d829a0564236487b9ace1b7241cc87b16511e1e04b825f01e22cb22dcc88b0f0d13ae53884050b7213aa40ec023003a20e2183c2fb060e2cea169c22b10120b4a3e5c4cb0f410b6e1a982da8f931f2440e87ca917b21a44f948a38266092c20682148a0322f44518500923f0d2c3f1481f9562207a2fdc0e301be2ca42fd80af030a0f1a432cdbd1ba5175e59885f70802175a421cb2f166217844218013001e186a380ca9f0e0120be25789a2889703a42258c01105d210e5978b31045217dc255850b13f11fa646f89c284d7255c135461b9662100444840b5952e02d2290ca6f17410496598823707a9047e0008b2f019a2c9406582c5057e0adc15580e301be1d245208b310a1e13c407483550fd227542028b45048e2ca410788090962148402a811f024a175409b861a8fd32cc41aa850f09e203a445d81250c6e0294290461b90920e92290cb310f12143c5d5835509e21f8c5d1836307a20be429085bd0c36275454d86350ace21923f1c3d907a60be438147c19ae235cc3f187e916791a2e528868a8f432b845a5420d88e624c4106464989b611c44ce451d880a10042754207964e081c022857886fb138435a433191e21fda136cd9b096e1922088c8f311d22d62065cb2f06fa09b4597837d0196143428589f88197000459780cd19922c941be850f05920b1415f80e91f26247c7b4878901ce2e1c33a8bad1cfe13b41aa86511126032c4218111080a20244d3426d9662143428589f882230d5427680e90cea143c5618673041e091c2b38ad916522a6c445886110ca1f041b18b3d13ea279c47983f707b6147409240cb8cf2184c14a800b1abe359c4df8da90da603a43d08479105e39ac75e8ef9165e3b445388637015e04440528b291b5e33bc66f8a9b145612c457a8afb1b7a29bc4308d4d1b362cf43f6833113ea1b8419389e90dce164420280cb108e39cc3e8826c923f2cbc1be85070a0a27e247dc92b09e923064048672911f159c04b844c90a7029c572475d89922842092c11f024a18da2fdcb290bf61d7221fca99087d1656531859488f72a6423d4843925e19c241cc3a506760db23d0c94d13f627a238bc9f513d11c0e47983730b790df61be8b2e89f317dc4e0437d80020d540668b2505920b1415f80e901ce038c06f84ed09f223c447788f30ea60854125813309161e245168965086627a445d89290c6e2d3c38b837c89f313b43c480ef13c6279c20284cd041e26dc12382151652117c22a8171145a2a6c5158239164e156c5b28b3e892f125c598448b966217dc24a445f88be2cc205aca7d158202d2000c001019a2c921cfc057040e08020a5c0c301a2079a051c96d1282298456087468003052c594800105920afc0518a2d165e0f52051c0a3165d0e1e2ab856f123e109c11c42759dca3b9c2458a5b1321028e3c4814b1652000416482bf01d209d4073839f070e03a415f82c90002052c59480e7073e0be405183d4870f0e1c4078811014604cc2c08a80870f052c594800105920afc1ea40a38f42037c071814b1652000416282bf056e203c4088133108613c4594882d06e61c0c27c838706a2028c41c821490872d1459386c313f20fbc1a884f8907305c42c247a181ce052c594800105920afc07483d512b224ba33fcac110a509d63c4814b1652000416482c5057e0adc07480e7073e20e447d818512962d3c443888f07aa1e2459489590cea180c13c82750186028c08f812106c60fdc4798373138a2a0c5d68a170f4219fa41cc0e301be08541f780010ea51e862148ad9107119ee4ec8b2889f313c459483d10e062afa20fc3511595052e33d84f9057e0b240008b7101ce2c540668b2501be038c597814b058a03a4155840d042a222c1258b71162a12c441287890cae2184438894b164e27fc554825b16ca09840c4809d175a107c4dc884302660e7420089c512b21e8233dc2bf059200045978a2d166217dc24a414b8592000433d814b11811b663bf8b4e8cf70afc1648001166217ec24a44f980020b2415f88091662178436c40b5967202d2216c381150d0e7e47483cd05fa25741cf43d5966217e424a43b3866e0eda18dc42d06350d0e772848b1dcd066e1b1858f07aa225a091c36306960f5a08dc07b012a042c06340b787be2df205acac114fa0eba013c0970bc22a1a000c343165e038c06f8a4105560adc15f8b9b165e2e9c07180df01ce25641e6844b0f121d244608b290a1e03a40008027016a186a000c0b7000224bc47888af09e2292c5408b9f15822c9c17c84cd0cf6155c381812306c5000615582b7057e2e6c5978ba701c6037c0738959079a112c0cd87890e922304594850f01d202dc408892f086604cc278800114962a0454189f9164e0be456080990aae298c08d88968687033459241238146282208dc021135902de3c48ba701c62cbc06f874911822ca45cd850f057e0adc155869f0c06159c27c85a9016e2ca4287811b02460d0a05bc9f9016e047c09083f683371e243a488c11652256428781930336) (ReplayFast.packedGroup 6 0xc9e6e883268e8337445c94315862a369a36cc3151b51002e18a800a852b0a546d346d7852a36a233cc2950015183e452860e8c8f22943234613914a36922f6c6790bd910ae33c861283ab07542f6431b88560c6a2b2cacd0e811406280821a838f071c598420d8aca2cc2075c00d01d5063651d892a83170634106417b82f6062a32ac771110e217c42d43ed8ede0fb22adc3850ab518e611487968a6b2ca40578a08856f007c15b453392b2214a28bcae1111d11ee516847a89e708ac5a640d786ea035a264c40314f1131e36b8b3081c3038428b4265899209921e7c34910390b961b882e487231b4c1c882dc865b1e2440f432583aa184a12ac4cb06761952105ca2d0c71076e5948db1096e21920e8c1d105360a5419281d105360a54005832d03b6095401281d105360a5466f81d504161ff46d486e105461fb46d28daf079e26f2196cd9b1b4e1b4c37088410cf2082a192cb291b62252c25b86e11ba636f46d4867904150a965948daf0c9e2192141c1390126043a12ac84503b6074414d82950cf2082c3fe8da90dc20a8c6d284b11996337c19241db83a20a6c14a8ddb06721ff433c820a83a30cb41b784c71a9a13cc45a836f1a96353449b8b31047e07446a681db0cf2184a0edc37311e60f0c42e82ae83a32ca46d786790c2626fc14a83c3126222ec6cd86e11b4e36f46e9802514a6120c15282830c46186417380470996265404b81db03a2043c2a7890b04aa2cba279c4f3128236a43fe86e105461fb44208da51b5e366c258892889e72ca4490837311e60c546af885d055d131e4ab8ddb067222d445d82350ffa352c1738d4d019a0f441e186790c250cb66a686790c260a540058533065a352c0d084c70a6a14cc2638d4b008e353401284f31a96299454d8b29004a1ddc2ac82ae8a6b2cc43158535165d0cb61e18da90da61b8446588410546366c6d287f31a9a218c44586d90659255e14a86790c25252e6d88b29001612dc36a4941852a19e4309493786e623cc52549219b521ff446586e08ffb002c6d486d2898f14cc33c8613052a353426385ff165236bc45d86e10fda26fc5198ccb1241131e29986790c260a542ff8b291b5e22ec37087ed0c260a544df89311b36369c6de8dd3004a2cc44988a5309060d8c26347ed9b5236f43f644c79a9a1dfc6a5804709e613bc4ca8a9902ee076c10b84c70f661ff2498c4b11996248666f8845035d14ce33c8613052a002c6a58d4d1bb60ce43698da9078606842994919872a043a299cddb0672033445d83050a651d0614987409193203c5b548b591920dd441b88b49193337c0ea48bb9b5e2ca400586d50da6193c6cd8da6916b184c14a800b001a352c1058da90da61b8415180d7137a369233fc67f164d21ee0998a8c87cf0f9c1ed46078c062cba07dc60701f521c650086f7173d145e20585168d2f004c34b45ab812e1784116893681f716ac07d446d92320bc40ba8239072a11b2430c097126d213e03b823889b3039426c448b8046122a1e7c05f079d20fe1fe84548c2f03341828616906b21d434c4805819a12a23f3c04b008e19f23cfcb61166109366b88d7316261f9c1264799850e11dc4eb47978456087441a8b288e83086c3a08b7e8bb3178431585030bb11c4631587108ea7025c489471789962a1a1f4cb2f06a20fa2354cb310bc2186a341ca170e2d19fe34186888c632c9404b84cb05c223222fdc5030c5608a427c45d5965e29044274531812e14c22b2cafd088219c22adc62f1241152e06f85168a37034434e4519947628e453f8b7687db1d641f6428b907e0a2c59444f9880213e2075c23501d513ae5938a9904e5126e73f86e70ca1122e00e834916f1077e59485f90a3507160e281de804f132c013405d8a220854332803b00b90b9627082e4890b04ec236c041021d0fce3f086a887a306841f9438382722c121a7c34f07060f421ecc01d11310f0e6af866110f50e46420821885a7280426742c5900a126a15fcb2702ea052c1304025804a2cba15bc019004229ea155c3a5163a08e2125ca6f0c8d07ee3748796829b053411c413789d618da08fc86110e22cf2012c02506de047c3a940cb802e0044598850b0721009615f82c9023e122c16482c5023e009400080cd164a032c27882bf05560adc4fc8a2d00ce0dc433a878911e603a41aa824b02e218c4594888b05a628ac4128b2710c2252c0b68189026e28b453888bb09d6190c20b80b10baa0e940198ac10a9622ba09bc6370162156c1d2846d080a27944fa8373175a07ea033c8f31582152c2c94025823e00041aa80cb09e20b1415f82ab026e0be42c78581005a28b43c489c7150211ec47788f113aa2c9c219879900ce121431e83c300c2009410a851902d90f0e1ec83c30002033459280cb09e20afc25885fa878729dc57783c30b6601b403d8464826f047c0668b2506aa032c27882c5057e0aac16480e90f1228b433f83db0aca29c42fb8603116a22ec09b85fd15922ca44ea8a2b164e2d945418ac10eba212450a456586aa032c27882c9058a047c516867f005e26bc08f800106aa14943488a2d019613c403380cd164a0b1415f82ab059203a4484840513f21b2c0418b29145612c4593869d0aca00b41ed8a690ace16cc31a46318d861b2c56e8b268a33062431887c4890b0d540338b2705f2))))) (q (q (q (ReplayFast.packedGroup 6 0x249c52381e089231bb4284448d84ae289c248440b853a16e2203c23f04ad0eae2b9868e825727bc7b0860b0de627ac3648f3d08163d3409543a79ed2182a150c2910541099e2038e7e83ef3ce43f841b78a1e07820d9c079061203340d982e1074d06ce0fb8a21036e18643118b2f0bee1d240d941f780f20c2406683aa83672cbc18480cd03660d4c26b81f704cd1226099848e86db12241b641fd8eea207a0fbc1f703fa1492244c489091a2cea001cf49165e3d847b18f591eb6205c7a685410005142636485088be3033c46145db88f212863798211066a12822dcc45f04ad160e0fd82568aff23dc4dc8132833f0754439819e892327bc24845098f9e12863838a27053a27bc12b84919ec2117e305823e868b3bb41a2440b89421c32201c4a11ea50fa64c2870c862319e436a43018cf21b4a005c00b0da50a767c986ba847f3e4c35f423b9f2a1aea104cf950d8d07ee7ca86be83e7278c0f989e4813b027429c40ad94e22d0a007c00f0159046e03680750235058e3fc8162831f1bc43d8418b8eea235a075c0df01d506060c7818a82f706040bd41df909a2cba0dcc1df165106be0d7860e81af003406b41af8bda184a0d2c701164d068e205882a8143028410a419f835e1b720b5c4a30de501e603c81a512da06e40fd81a300be2ca41888b2f033e2ca40c3816a833f286c0cf4207804622920cfcb29165e081c0c385f90b1e067c11d807083f71e245938a99053a1ecc3d68a890b7a28bc51888f111ee07ea103cb2f0e920fa410a41bd8002043a0dccb2f03720094258807912da132c48d813d027e10340d1805f0b1e011c17381a1061209941e0836b0262188c3a48183063a204c10082090be106e63f981a5164e218c3bf8a99053a1d142dc87b31221069603c896d0c5606e459787370a0615bc0d28379040d06e65978301037218ac02f8b270b061e2454c829d047e060c18481bc847f140c3c48b2715320a742068b290fe61cdc03c821506d2023411f8a3d16e202c444587a90c85099e18e826686032c9c4318b2f0a061cdc2c1818707d21dc411e81b5042a2cac2e687d90b4d081e3158490838f12d45ad41b189962cd206cc03b161901e606c8079134e2cbc39b85c11481036659280d9134e01e459785070a0a27e418483010a062cc43ff850f0dee14244b289630efa1db43db877881b3269c03c8b2f164e141c28289f900b217045204079934e06e403c81b10806081c0e380d888072dd459442078362176c4d341b183621ffc59286f701b21d3c10389a700f215fa103c77f0ebe1eb427541b180f2117a06cc079134e2c9c2bf40798582036403c89a70c56071a06cc0d9165d01e6160807901b22cba03cc2ad134e081c0d880af0c0e0b241608b2f12f21aac48a834d01ca08e403e8079096218820d8cb290362269c31581c68363269c3158b29036229c45a441b1934e2ca459782c9164e01642b782ad0b0606e420184b11051016602c81b0838f218c59887ff038e16e23bec96511ca1df2180c301110d1df637b87ff12ca258c20b876d0f7e1df44d2430181560c02201c8470806054a150c2a106c51c8e7688722937f39cc39549bd89c20dc458c47238e461cac76e47979da21bb423c472b8eee1cac3cb49a7965e04444d3895c8e5b33c43968cee936f14340b749a78f122ac42de49a385ce24fa4bac975079d119e053847708cd26863c489a0932310145ae428b9b8e0a2c6e2496d96621ffc49341a3834600d24b4c9390429080e2878a2d092901c6038820292af25a44a448b59ace22d24a5cdb112962ca2438cbb70f2d1cfe46f887082c72b8c0b14425884a255a249cee509263b9a280ce730e7d090e280824292972ea44a547ed975225a239fc76f0fd90dee1bd84b50e7d25761aa84ed11251fbe26684b913d90cae5948019065511ae17c858108d518fe59483110c7d10265948daf0ff21fba14cc409096a0a62358cb291b6212dc358400380063cf24abc14f0ca1252e6dc8949896e03f22f8c5f10bd22cea086cb25027204321acc09706b11f161d283fd08dd15a62c0856888d71e2454042a5854a366c420406180c21f12232c465175e11aa4a0c309162124de73a861092632cbc2938bb90a55100e0c1827b880609ea346c0bb01721a32335c0e50cd50b3e06682ce8eb7191c5d2814705690b563ad8b308113037c113808885a30b545c182d084ff2ca45b6827e8f1f17dc3c7492b8bda0f0c6a6412d86aa180c276812c925319841278ba492430a1c50548cb815e2cca368cd5f0da11fb60a787ed0e571cac74348c389d212a2365c3ef0e921b2a153c0af054d0c2e02d830a917713b42c244db87c2136c1ed45ed8bda1b745398ab5065d20764b480fd0e8212dc40e400393be000c77648b58dba21cc0ea437d86e20df2452c4cb1729213628283511099223e52c80c11291221e3328b588f8b017c3e2487f8bee0d5446141df8476077a42fcb310bee12aa2b4c35509da15a214ec29d164d15a633285690429216e2fc82230bb1214e1978ba48603017c180481d9b5e2e923fecb291b6212dc6dc85d083ab075436e8a73156a093a368c3251ace29cc1e18d4d049d147e5938d4b0cc2147a1c8c6d1072106be19281ae8fdb3a8c53a47979d462ada375cea30dd51dde7508ab68dc721fc371476f90fe3a322c8c5910dc5) (q (ReplayFast.packedGroup 6 0x23fc30e8297018e15ea0a2c4c302890e6e1b98b2f0b0213b41aa83fb06f62cc4597812d16521fe40518ae309da0d54592828f11d228b43a2830313221fdc58d88bf164e083c3c587fb07350fee2b5802f16622cbc0968b290ff22b8c5168b2f025a2ca4276835507462c6c1d2863715ee02ac52043458c5e2cbc49c83550b021cd432c417d9da23af47628ed908f21adc1a2817c87372c9c597858106e606b42b78a8506c61a3429380dd0735016649c85c100b2060e2838183044a0fea02cc9f900b20852309c3fd0d4114f63c08a0c85c723cc171452187f21482034c0690c6d133e76884790f9d0a3e46a8a01152e0a3c558818d099e105c29e821a8c1f28b43f445e38eb212ca268cb310bc619c21adc47906b5100e5988a2d0ce1081e513835d02fb3ce479e8403040e0a747a4817c841b2cc44ac8a2d09a20832303cafd041a11042f1cc070cd9102e509887c80070f5c10886c9144e27bc3898003081514f629e891d1389157654b8b31145a2a8c46e855c81c30c144bf80e113a1174e5988ae30d3e200438a44af96621fe457187450fed0e8e59883a3132220ca246c14f091909be768847904dd04be29b804f05fe052409743d58e920f52256c50f145a217c597441f8d722d42108c47904210f5e23c86f281f703ec35c43d188ba096a1c0c381096a12b21a8c81112c219c2171c35509da0f6a16cc2d905c50c9e1a8836f07ad00e61f780388247048c11c4201907a20d206fc0df13f2199420f41439202288a063c143018d06766cd8cdf03aa368c6d78db916523324215829510822c942e88327033a191a002cd9b19be07546d18db91992080407e8741000a0a7c257864685170b7c1e8420183aa368c6648b251b7203f43a0828b04010d9e07e865b0bb50c2e5cf836711e625ca071c0e306150c0614a83008b731e343c484128a7f2ca466f8daf03da39fc38d84430a7d15762c988e3041903ee66f80fa89a3064c0c886f509a114fe24889be8887366c0568da31b5e36e42218b2889ef28cc6d8418b944e062a07dc0fb09ed09a64a68a7f04d2228414944f78d661942221c7410886123a248ce731cfe3a1c24842e385c6226a14cc0e7053106963ba88750fa60692247cd5f091d07366af8b271a9a0cbc0e64491976e194213fcb29060a087400f80210cf62dec13f41b39b3602b46d18d5f164e353419781b281f7366c664832f174a03ec59241cd974a21440e644839b3609345d288210fd6120c17b44439b3633240568da31b5e36e46af8443164907b66cd8cc9015a368c6dc842b052a210459285d1064e0674125414780020b7c334414199be20740f68cf119de051c0a082b4891f2c9c6a5866110a5119e37b865688c328b412840ed8c5e0704076847e88bf1ae409544438366240c07e819d8e5a20ba07dc443033a03ea0e6ccc9164a07345d241119ec20442229c5d10906114a1bdc3fd0c5e0dea229c5d1064e1fac15a8ba4839b1f74323875b039a174a1f5c2df07d510c639d821487d7087418283c513f20b42181cab1145a23a4167ca99087107b60d981ed12ae21440d742af8c5a28b457e82af0f0a1e2c2188a190ce2083440688e70e5e293c4f942af945a2ac42de85a111da239c106844108621a2c34f425195321dd454442079e921c4a100c5d30c8d07b64a481b2837725641e640fb9b361a1c41780fa80bb39cc76887970e4611e42fd8ed90d92289c02e418b93de062a0d9cdaf1b722ca407e84f7103902b6215892a81472cc44b183ea80af06cc5988a2d015a0c0c02b80a3165d04d602381348147029c59886030b7214cc16a405d93de27ac0c54057815a021402b8b2f055e061c30180a303be0172051c057034202b459781870606163c1cf860306aa149c43c81b3166228b457182e7014606cc5988a2d11be270a051c0470996028c19e80b514be287c0bb8b0d0e8e08e4033820683173d8479e8f4d022102b6056801f0042181a02ec50700b905f67a682571ec6117a056c1b3166228b459487f9165e249c5718b1b1322211c30381b316622ca43fc8a2d15c62cbc58d8b4906aa163c02b804703662cc45168b2f00ae0b9c0d0801b02fa149c05680c5161a268c50f411187d2178a06bced108f2124203ccb31145a184a031c09308ee114a02bc1b316622b8c593874f0d460cf429f850f1532297c597858f0222061c02b84cb00c623cc463807903662cc40318803100204ca03cc69f05aa19cc492840508ce0d54056406381ae2cbc088853f0a1e2c9c54c80851482164a02bc8df03662cc45718b270e9e1a8c4538b2f0222061c03c83030a7e143c54c8a5f0b1e06ec0f6869f05aa19cc492840506aa119c0568057040209440c580630aba11820f6c50f0456200c1658559091d0446597811103662cc45718b270e9e1a8c29f850f165218d40f68a99059e132c19e89650c1e14a42a287c7151a1ecc34442cf91be06cc5988ae30a7e143c5948b270e9e1a8c31a81ed153201e40dd860f0ab20b84167460f9662183c309c1e10f022cc457181e10ef61fda29fc53f055e2ca229fcb270e9e06cc5988ae3153228b452f87f9165e2c6c1aa858f0d2226bc29f86068c1f200c247460b945a0782303c0cd072a25022dcc22b0ff21852246c6f3176e1b243838ec5053a0844246454180ce0eb2284c33d0e9e2b8c35144d7945a) (ReplayFast.packedGroup 6 0x2cbc5928a990eea2b4c056851f10820e446d182190dce128c06f8db11b7203f4212811117023b140c180e1024602b40038b2500b2037c597821d060a0dcc416859900aa0bb20c1cf690b2623cc0ec41118eea2cc451689590816237c0d28a91138a285c1ce842915b219ba06fc77515322cc4516895915fa18d44da84d115b22b6c406881b102a240443d89c5155a0e7458388750d321be453685a30e52090a056c77502462cc45168b2f15322b4c215819d1b360c0414a8007096e0c143288e7f1e72016407089591df23af46ed8f4913fa02b416f821d060a2c941b9882d0ade0fac1688a290896060c2118604815b3da42c9860f115e23cc4778e6b01be0ce46d881db0dce0864251871b029e07647628b8101fa36e46d180ad030e068402f839f022107662ed8f591eb60d542768b01005e21e20cec059166203844ac8ae3164a249c44f8803100204cc4cb89c4831719ec4a14183843a15bc5c789fd05be109c4d68a7b02ee07642b389cf0d45048e02c8b3101c206ec592411184fe048a06fc6071661001e6ed8ebd01c23ce45928b3100b22ca457e895909a2202c40681ed1cfe3324215819f1b360a546d78ef91e922cbc516889f12022b6456d89c509da287450b8cdf01be038402c8b3112b22c945948afd09a2240444f8a2d101620340f68e7f0856067c6cd82951e7236bc77c8ebd1bb63d240038d4d0bda0674002839109361094251811101c2016459889591652067c0038b2515fa1344405880d03da0b7c41b889f09da159c1158b2f06e620b42b781ad057e161408d8095045e09ea088cf690fd2164c5c08a451d8a3d6c2ed40df964e352c28f8a99088a1dd44cf819d000a0e442c9843909d6126c2128373155a293425183d7040e0fe43258f5b0d922e0432386871d8a1204108841f0315001e02c8b3101c22564594819f05be2c9457e84d11202271466f8a17143a376c75e8f39101620340f684ed113e2b6c56c8a2d0ca239fc664842b1b360a541158daf1df23d245978a99133e164c21c8373035a2ab447f83f9073a192c30e862501ae001c43284090722086407e86e7084a128c1eb86c9041a038477c8ebd1cfe1944664842b052a376c06b83910dce128c4328219084a0f5c364837300b23d245978b2508962e047628211144e27bc088818301bd0446125868702210836145824b0d0e22147628211144e27bc088820795322cc45168959164a1a14500820d0ec2229c1ab83e712190446240841f1e7a3d34088853706aa136a0f6c8e5083903865978b3106f628b4129821d01c22c9c54c877506e21684352875103da0164598837b145a03845938a9912b2164c57e890109a107b613f860312850386129830503da0dec07384b5165e2cc44fe83a901c2081c3c68377066e183c40f83b70ea209fc1b1425396620dec516805916522bf41038b271532164c4ac890109a1081e02c81ed06f62cbc5988afd145a039c1b884e9106e25642ae863509a2159c115880b101a081c406880b045628b428982af15bd081e3a882070c4e187c1b882df096a04cc252859302362b0454c842704720afc0ba8913034e09840478215052e0eca103c381034e2d8a0f6cb3106f628b402c8927100620041038b3100b20dec5168ae3124e1fe4594822b06e2256459786091006174c40081330b262b0453181ec840f2c9c54c81330b2507b62748b2906aa02bc41c87c4833f2cc457e87f909a103ce18280e301e5016602c8ab916522cbc096417d8dee2044464416d8eea2a640f086a505c505164aa8bb481e7139459480af060a08cc17740d7833e02b2063c3730ed101e60bf85270b3614ec183405d964e170416f843080b32cbc0968daf1652194423c8ebd1da23d24598842b164a016440480791b360a5418080c71ed228b40128bab0fd21bdc51988251cfe25747358b271a9a0bd46af80ad065e0a946d186e11b721b9c22984a30e361bb40a784cf00ba2c9c27684b507fa26f441f820f05820b1c31481750a36295a02ecef9040e094c5c084831e72035a02ccb2f025a36bc59484ed06aa11e475e8ed1166233242158b251bb6337c02c8f6900ba366c1808a2d005a183c4ae8e6b03da110c19c853f092216442678ec5094609bc376835d02fa120402889b50eea2a641288bad03c22b4c55788f312020cc435a802f15b22b6c14f8520818f01e40968b2906e6160449c888b09da0d5459285c114662364593856f106e0b7c52087e1042a1e2442a817302da18743128a5703120a5c56883dd1562018203cc12d165212c4592405d965e04b46d78cc908562ca4327831116621fe402c8f6919be376c27683550ca211e475e8ed1164a2b8c5168b490e8a00b4307833107462bec57a8e7f12ba39ac03c859308e611dc6af80ad067235345478a950fa21b5c15286e707f2086425189770a461bb42128b810902133c22c835d02f901662768b2f06aa24e42c083730b8223640638b2f12720e6c2e088d90856366c14a837b1df2376c0968daf09da194475e8f4916622c9402c8303166101665938d4d106e016416f83210bda067400287e114820854028861d0c4a0a3c1c886e302e205cc73a8e6b171e128c79c869d14ae1dbc30883a5052e03cc5db8ec500ba14dc0a2804e818f15ac26d8ad1005e15a43f08a4102e2225c1d280a5012a18dc2fe85ef05b2))) (q (ReplayFast.packedGroup 6 0x17b442082190e36173c6d18d5f065e05045c087770b8616dc2e286190c4606845928959138a28742c98a8f152a2b0416f88371ed216fc7a48b6b1d7a3b141088a270b82274410a81210d8605cc02880330902013c22f40df8cce037a0d0c2df106e10345af887f130613b4238847513a2085423b8173136e08e42c280450426019c0f5406b80b200043158a2d0c5a17142d78b25058e1bdc33a880914661e244248bad015a2564035868315b2035c004caaf001102b60ce8059000216dc2df85c3165e2d7c4c184ed015a11dc2c2419d80b200043158b250c5a06ec016419b8a0617dc20089390f3d01660008401165e016400085e104520b0a0c1c877030616f20c3c775153221dc3a289d309fa04cc0c1c9f30dea19dc3b987af0f4905f659785f909da0d54057846f16f211c423a817f05020a3407286530a4d05b62fc84ed06aa02bc41c8b7882471704354405980b2000411485e1165e18ac0918a990eea047c1ba84ad06aa047c462856a824700042f08b2f164e20dc08f4121964e0d0c249834704ea084c02283aa823f170430d411194621d6416240eb852e28540ba826080b3000459280590c5618b450183cd04d6207a073c40f0a9501660008b2f0bee100411485d9095612b402c8b2f000217dc11484ab10fe20dc3a44059964e2a643ba885d118a1684479887f06aa016206fc9f90515031e286874907de20dc2b58b2705f20942056cb2f000217dc3818401009901662b58748809b2cbc1aa84ed05f214bc01c89af1746242402a87e280732cbc4d785de806f178c10d40038a06031a000cb31145a01640738959015a18f42b384d115f22cbc0018a431652180c0768b25079a19d439f86f70d061e2406b8205151e2eb45568ad306e62a3400080030f122cc451680e7164a01644ac86f70d0619d407680ad09a22be406b8bad165e290c59486030e7e0f34594821d06e616045c7818a80032c9c4358657043a111400087c3061e2b5419589430b4e13ac026836300aa1d0c10b8327026615142a4854d049200dc01c40d78f12047c5b340ad80062cc451680e7164a01644ac83cd1022203c0998a4316521e240568b251662039c001817d1d7a01644ac83cd0ca239fc39f8e6b01be290c664842b1b360a540ed86f7125e337c51680ed0cea287440788110f1203ac1fc80d71b461ff438d814f1b6236e45948305165e001c0008133173e133418086e10dce128c278822b096e3be47a482df02223da40f08d4d1e72191c4108b811d8a176c153804e815b2c9c05681e082230dcc1c340ed96622b64579866e81d72a3c07540e79662000c07380ed164e082c02c8a2d06e204445948b2f0ea211ec17c8a4b04fe08744ac894314e20d44268880f026503b607680df00b2000c0738b3106e204445978b2909d21d4413f89fd06c608e444b8765038d044659889590d5903b600180e70f12207a073c0e716520d12075caad10f5039e00180591662256435640df80b225b400140718d82063c1c98ace800f006413f400586760db2001c059164a001c0738b31128a2cbc0dd80eb15c201945168639165218241828ad506560d8c0768b2f00b22c9400380e7166206ec06f894500ca2b8431c8b29145a18240388d5f0ca233242158d9b052a076c1808ddb04320d0424d8e7f01d6183c735871b0b9e12dc6d887391ed2337c4fd8ef90c9a3d2479c800305be2ca4182832b15321dd42c98ad311e6250c00e8a630616072c27940039a9a00145c08e730e56073434386b31d8e12840018f591eb6093440b8a6b062d03b60b68b2680e32ca4182858f00be061c145863f03420484038834b1125037e592805901ce001c5988945077e1ce434980df10062714450821b131e233a075cb2500b22cc407381bb000e2514597837304d220b455c8b29060a0874570860915aa0cac276858481cf0dc40038b3115c201644a28b2f00ca28b431c8b290c12039c2748ad5060a0cac1b180eb060a13a407383710c5e151c076838081d7044459383cb082620dc2dc81a7103e1d4415c889705f219742528499076e0ccc22480eb042904461b88a990eea168456987511279038659388770a79037e5988a2d065102b6597858106e60d5430189390b8215ac2ea81850ad1001e0ce8d9b000e12dc0918f3900b22cc407089591df23af46ed8f49164a28b40568d4d01be3da4307811111e627142c98a1d151e2a5466f81830ca2332421582950bda210410c8e7f1cd61c6c0a783910dce128c5988b2515b229141fc8f5b035e0d9a0c1c997113d044609186511d7a376c215819d1b360a540568d4d0bda210410c8e7f01c22cc406f860f1cd61c6c0a78f6907221b9c2518da3164e0b7c00389fd096e08741828f391df23d245978111199210ac6cd82950bda210410c8e7f1662183c735871b1ed219441c886e7094628b402c89591df23d245978b2515fa18d4268856715b22b6c48089210b522714276859303360fdc50e8a17151e29146af805519be1f041fc8f5b03de25dc1a38937091904466d88db901fa2e0476281d90bb624b47ac40df833a02b459382df000e27f45988a2d043a0c14091805901c225645978b2506e620b42b783eb05a20cdc2258b890c0a08e42b3863504fd02b65988a2d085606746cd8295000e12dc18281230ca239fc79c80e11df23af46ed80591e92) (q (ReplayFast.packedGroup 6 0x144988573166d047609e813f019a2cc424a85e90782194c08c811d07a5022644587f3153202243af412f965e2cc4315805b033504a6485810e80b7016c36f411f964e352c49440e786ea1b2a022c0af060a17e411b887f06aa0114276874916160f1c402897b030a039a044c6fd0df622f2037c06f1662210c5948237023e0bac044411f80de2ca45988843046e1d5c30c808881970c1411e840d06c901be0378b27165e20dc091406f81962cbc0378843030e2cc42f08631023d0226182817c80df015c6af81a11a960a6c1e181290db2032c5978f39166217dc23c84011da2210c7a48a990eea19843278ddb19be093c037821905ba05ec5c886230c3207f42648355048e260c2768daf08ee11c45c5812f01fa022475e843d0bae22442878375035d05ee5988b2f080205ea0d7cad30ad506860658b2f166207f4019409d82760682044cef90dc61b1436487070112095c0fd809d13de289c3e78501084a099c73541a5973216120d0c04307ca0d7a0cec399130d032e598862b165e08a424b80cb0836236406682e10599042e0388b9d0422042a0bec40109da0a9c0be418d95622a5c5168ae316ae0634559889d0f1608ac3fb40698a1e290458d8069099104de0528137041d063e46c82cc83030d54324417b9662178411482c282c32cbc2c0864082bb16041aa8ad082933b4423c8b96828f03344a0414587fe08520a0cb31159a1fda095cf390fe1015602a85dc80170c5400541298db2002a06bc0d70db1049e35c821106b5048637b86c112b61832071c7cf0215011618280e2806717dc1328401051200cc022411b854209f2085c6c9144e03aa07dc145166103ae4f783e900ee027420340e782ba0a02070c57d07c60f6a056c871173a038410880ac80e311e403840378ae200da070c47902d500de4338036815b1b2451380ac81bf1b3c389808904ae07ec0fb80c6815b27bc1f480ad013a160a007c017034e003a06bc6d1064a22d2063cf63074d02b67b08208813b3d841d340899ed208ea03bcf69053901c637586f280df2ea4151405995fe2c92028c3d5166100ce311806e800718ac00140098a0606da003c477030100060048b2900022cbc003840110b5001e5928059000200cc5978009165204b414c8051164e1dd451681e111e606ec11185f9000e2b5403b4051965e0024594812d000200cc111840d00a101ae51686f70cea1e243ff893b0d062eb40358af901ad0146073814700a100260048b2f000217ea004c00900b2058c02c80090ff200040198b2f164a17dc27683550c6e02c40c7806f080217dc516802d10d2164c54c8b2705120994022406f861a05ea004c059000200cc14c8b2f081a2c942f08229145a01c44ac81bb00120224516880900d601ba044cadf175a02240f089b5120223bc3a6813300d622fc56d82490db6292404e8683088a2cf4444887500a218cc2d3870f04020972044c2290bc2103459380eb106e0b7c19081a713a227e41b482410112023c34b8127022a0d8c12d81290fc607240e1834b109d01c6516822910fe00b41aa80c709f1014641b89d1064100ce592803300a22c9c43b8001033a016431585c50b6e16fc2e18b2f145a2b8c0708a990e9e02b40b1877504a2164c27588ef0f4e2b3403887da815b1dd4026825080ef13b4057848b0b0901be51689590dee19d43c48683175a035a028c05900022cbc03785c30b7e1034594854b00a101be597800100b2170c2db85c5033a1864311804502c600ca022c837081a2d7c43f898309da0d544e8821508ee11c423a89b706c608e41098055008a01dc1e981490ca500ce02c80010c5628b4597819d00662ca400385bf081a170c2a58051164e1dd40f088f30b6e17144828a99118a0d8c1aa8ad080d72b645798ad680a320dc271821480670164000862b145a18b42e285bf0b8616bc59280ad00b200043158a2d0c461864597819d081a17142db85c3164a20dc16f81a112b200cc3ba89b503c224044778133117e01ba019c059000216bc2e185c5165e103441b812101d63d2400080590b5e170c2e2862b1ed20674597840d145a18b43f482df00d6376c2db86190c46068457e80df0ca239fc2158d9b060239ac19c86e7052a35342f6884104321c6c2e78f390066162475e814f00a2357c41b8ef90b7e11e42e082150d8605cc6d781b304c22e0434d8ec505ee0ad41088a2701f604aa056cb270eea26d454c825103c223141dd8aaf11e6240447788bf015a02fc00040ad815a05043a685890d0602540858adb15b2046c12e844505ea169a0a0c19d165e0d8c1aa8ad082430b7c0448a67139503ae16f88491226023c4e8406f84921b6c10a809d02e61daa028c5c113a100ce5978001033a103479c8d4d199201642e282df00d6037c6af832f0ca239fc2158d9b060218ac516862d0fd239ac6ed83390dce0a542f6884104321c6c2e78da30b8616dc30c8623034225642d780eb106e3be47b485bf1e922c94406880b120213b42c989c515822a545478a1d02822e043bb803301d201440008b2f081a17044e8405189e60484209805109023b1c1088a2700de011402e406f8472013c19d812b0d723af40378b2f06960f4c348812702c22cca019c0010c5a3be4597819d081a3ce43288e7f199210ac6cd830100b218ac51687e91cd60ce437382951a9a) (ReplayFast.packedGroup 6 0x16c3168b3100ae253403280510f161dd4037800500ae016c3168b31145a1a4c16a8acd1152001c4cd819880a30014594861700a2015c02d862d077e01bc02382e7166212f4597862f145a0b54041860304561384597835506e2189c30f8079138e023203ccb2f01c22ca426d837d005e01e411c408d87622ca41b1817f122e0ac408d4051800a016c31680570c5e0142041c0fb0a2501be0028b270eea016c31680570c5e014202bc005097a2cbc02d862d1662189c30f862f01b60dc4274808d05ce011c5718a2d0106015c1aa87f90e8a00b41d1833101c211d42c9890b00dd0236002805b0c5a2cc43178b2701320232041c00500b618b45988a2d15c612f406d82e7008e0a0c1b880b70c4e187c317895912da249c0418a07143208ac3148b2914e205fc0d1830504f22384146829113a2226c1d94099800a016c3168b31164e1dd431784d681072cc44b68a2d124e08ac3fc880110062ca4469827080df2a7405a4007965e0d5400284e106e2016c3168b310c5e00b40708a2d15c612f402380b707fa0b9c313861f165206040428603133a074c17d800700de0be40418ac109ba2a2c3c5878511de0502041c047077a01ac28a406f965e2ca430180e10bbe00bc0bf85270b360aec586406b866e274202dc00501b626f202bcb2906aa03ca028cb31145a0ca4305404d847e04ac06340458dbe00f408c810e80673af45ce8126800b00e43c4804505ce2cbc00287ff09960134516832d15c62c6c0198045106e001401c8b2f0ffe2b8c5168b1b009a009402382e712b225b40b1806b05121034132813116520dac390866913a21734041850d0c460142019c033025a0d544c884c701462ca40f28965144a12c44578a93086e02d2028c31d1025013601c8045008e0b9c59780050ffe15bc0d680030b020dcc5168ae3098e25b458d8405009a001401c8b2f008a000c4b6830300ad01360268039008a2cbc001896d00b5013648b84ed0bbd01165978045009a2c9c01c8863000a268437e86fb0aca23bc1498771153217ec541404d800a2c9c01c804510c6268437e86fb052612ba022c00500722c9c5978b2905d20144022877109960134483806b012e012c1708102809b2ca4028804d165d0146002803916522cbc17484c6809b08f442d84190e2100e62658051165e01bc0268005007200b4019404d809a2a64593406f80de03345978051000a058c59480ca80df013454c8b26809b0144597806f009a02644748032809b01bc0288b2f06aa21fc002809911d223cc01c8b270eea2cbc2fb80cd145a09441708af10ad61d24026895f03fe02cc1c7406f813e2ca4002809911e223bc566858900dd027e5978051008a0334028809f165e032a04fcb270eea014459785f9000a026411488e911be23cc0378ae7007228b40b18af1139a0cf4463818a813300e40028a2d0b2501be5978051000a01bc04c88e9013e058c594409f80661004593850906b102660028039145a164a037c0050072014418280cd165e103411e8365164e1dd4284812d046e183c0b1860b11e6231c0b64039965e01440018b270b020dcc2818005081a28b4571830300de2ca43fc8163163610041aa84ed007101be066862b047a236421d4051800a28b40288b2f00de2204594812c80df0144597800500de00b41aa809f008e0b9c5718a2d09960234066883709da04b459487f9095e0e8c58d899103221e2c457863709fa2b0405a80ab009a0cdc21b821513a22a4c087809901ed02363078ae3145a1dd44e68a9903e207841288a1f115e0232037c09f035a011c1738b2f00a2132c066805b0506223c02b882d06e622ea02bc2e7035a223c023857909960334141856f000a2b8c5168057156201bc3fc84af0b4a2c6c4c8878b0d2a211c05487c880df132c1738047019a0a0c2b78005165201bc182818d130d02a652a8238813f00145718a2d00a22c9c3ba89cd153207c450f809f164e014402d409f83c2183c12888af065202364778aaf095e2b3445b8673117207e42fa833e80b70014181805b09da2cbc1aa877515c628b40968b290ff20fb41988b1b132201a402682ce80a300144ac84cb124e28b4571889f033e08ac400880314e22ca4099809f05ce209c2c980b506760cdc30b80cd106e01444e8808d01522c0c2a7409f800a249c4ac819f165208ac593877509ae033418282e105a102760a7810a81371c2421740898992063a037cb29060a021405782330731014611a827080130dfc265828307320234087813b04f62cd2002c4cb00de2cc40668b2f081a1e24097832d000a2ca411b8305047a185c2fc812d01122cbc0028b29025a2cc411e8305025e01bc3c4840d019a132c431874f15321f9c00486230c320b1c15680350e9208540dc897b01620c7408381211146060a004ca990e9e218c59885f9047a08dc3c4812500a221bc1018009048a1a0421f88ef0dd21eac3d3876311ee1d7a044cb2705ce011c132883710de27443a482150c4606140b781b904fa0d8c058809b0242228c2de82f912f6054c0b382390952022404e409b92fa1c8404f8113022e247a044c4df042500160378b2f025e0cb43c48b31081a033426587f309621d140448b2705ce011c1328033106e0acc48d888d05120dac04d81310e9204f44e8857f02de16f41b1809f0696047417c8623063a)))) (q (q (ReplayFast.packedGroup 6 0x25c4c980031226159c4ff85ad0cde20344058901032a10142448593164e02d44c6817500d6268a003c007000a0002003ca2d1012222c3c4805d000e025c00040078f12000c4048487000e244c3358041005a1f340008b8d165e02342c0852b0abe141402787e080bb0bd41708b4f1649013e1228417063e2da2020c0bd01720962003c00105c2001c0028730800f00040028001012e20240018487145a0004170800712261e2400187cd0082259400082e10f1204cc5b482bd02ee26d434e4041950600ee5608001149629f44fb8b26805b17242dd88128017025c48987310fc22b0c2088716800f03040394003945a2fa400080070eaa000c31e809900ba2cbc57e802d06aa29c42768637014a22042768005012e0b843e5803b0b0a0cdc020400781322cbc57e8001000e01dc0028d9b00ba3be4516802d1cfe000c7688f4917d229c42028abb12c625943c180a31abe0c540058cdf09da04b4234884701521b443928f391b5e013c14f88410f7217441a0849b010613b45978355000201a44c440839646020a054c01d00360064276858481472cbc02e802d16b102660008007019a01743188a3310b22c9a037cac1152e2a6453e806e811339ac32881d10dcd001e0168001000a366c6ed8cdf064a0a5457e8b2f00ba2d6436883911082086424d80cd09da022403b82e11df228b41aa8e7f00063b447a48be91572183c75e8e6b08f2025c09b8651099600ec38d814f1e72153c26a8006811301745978afd005a0d545f48a710b0202242768ad10ad6170409b8a41131212ec0b04089965e00b42c0805d06aa13b40174067819a022202ec373145a23cc00080670b262a6453e837506de2c9c5978afd06aa29c427686370156274402e407795fa2cbc016807714e213841fe87250ea101de5388afd165e00b41aa8077013216044c483850ad6290204cc02d165e2bf41aa8023003e006c66f8001019e13845168e7f00063b447a480991b5e3ce41fe804f06e22204307883316b23af473580051abe1b4423c84b908ea20ec32880e103a2366c06b82a50dce0a7c04b87b90d8a174438d814f099e0cd4075826f173a2064410805705c2187c31380470251026657e84e1165e0d541fe82a8810739ac328871b11023af423c814f000d01de20a86fe80db03341c1404d86ba0116367871300ee013412b403b89960cec22a87a1132100b601d8afd005900ee01d8303164d01063f0891280772cbc0008afd007629c45f4806c80770004051804101060b840018ab9012e02cc516800115fa026405188e90082020c5978a71152e170401d80a9035a258c2778935008902a60548965164102a604b88e9035a0b8405484f101760b4c59040bb91fa043408287210472254c1a68a3f0c6e045423f40b3808e132c08784cb008e00240aa8394815327143f78104814703340004041813206b40008ab102e608941708a2d127e0334474879d151900ee020803b074a0512050c005044a218204fc7e1014102662a481ad00022cbc49c80990a220c0c39e40998002132c53880830ac215442a48559008e027c04c82e10505027e00082e1012e132c24280cd000102660008b2f04720d34348815f02b60ee426540838606020a046c5450a861082041c001000a05d40d682e114e2020c52b800102ea06b41708b2f01322c7c05d85450a8607a44d7803b01190266000822702ea06b41708b2f013206b400082e10a8a150c3f2852d01b21f8204cc3c903ce29043f080dd05b502361a987e08107052c05e80e50a8a150c2964079961a07a405d852680e7034412c40458996033404b82e100e6011423f4073819a0b8449c87e1011101b61fe84b9012e18bc06d82e10b8213943c98733071a0e2c28381bf044a29740b882d70e4a0c3c242803108ce2c9a032c5ed0f7200146cd4049812204e4084403f964e0bc4023856f0e7a245c0ce81e2805326d45934003965e000c17c85810052237c58b402989da2b1459780030b0216342be82f9000201b459382f100ca0d54023803f0002132c000800500da2bf45628b2f000616045c38b27008e13b41788065157a2b1c5388029012d00fe2358a8115161e3456082290e7a245c28a836309960eb41d880ff06ea0fbc1918511071e022c30c810f1066012407c847c805308a4479858100de00fc19e8b270aee271c22e878d0d3a096c13180290b6603440a6403f807e0d82037cb2707620d8c0ba8917038a098a001c4ed14e22cbc57e8355000201b40018ac500de2cbc1aa85c708c602ac597850d07dd01be2928a2107de02cc033873c800701b45388afd158a01942768073000200141148b2705e22cbc1aa806f164e2cbc0018b8680df225c4d7806f0a1616c44e8884880e72cbc5938355005e000c5c3406f8462000404589af0b62244a036c775158a01bc000800504520194597835514e2078454c80790eea2b140378001000a08a403281e115322bc404185b100da01cc1b1408380ca02fc1b1806c80f32bc4353852700da16c41b180bd15d101ce06284d880df2cbc2fd406d91d22cbc1aa88f315a1019603282e1000101960008005165e2bf41aa8a7100da172c032406d89da01ca032c5b300f601b4276846480b717e420083a51195015e6af811e800f1b140714005800a001c02d862d166218bc46f8aa280a319445ce4007800a) (q (ReplayFast.packedGroup 6 0xfe0028b270efe04340858181146a03fa016c0e10216025c03586ef03462ca40af84f5066e2bb200fc02d003e0014593877f02162a6421f8145020a1eec259402d805a17fc000402d80d62ca200fc01f0001009e593825b020605dc025867d0d1207d4436401f803e00242c585ff00be13b41848b29069e25c41708007015606d401383890ac200943f082d6804f162c02f84ed0cbe051a00fc097099611dc085801f0bfe2ca200fc00301490016002801f004e003200fc005003e00340c280010216036402384cb01822cbc04b84cb05e2011c09683950379009e059812d165d00363c4800916522cbc01283f50006000417880470996025c0058183021e042c5a080cf0142013c5618337024a0d54350805300561f8c07b845b001a009a00fc0050f12054a002c005005a237c01f802d0262001400080930032007c2028041029a180c59740419652000c1fa81830d4100fe49a803f0c2e2c9201fc06b165100b60028021003e00641b9802d021a101400082ab0ace17942f3810b009e2ca40a687990c02054409a402d800a00040c2809506e6008400f804705e2132c46d833700d62ca401681a31242087c079402d850e02540a084350fbd001601680b3000201040348005005a000459780b311be254c4b6863b0cc613c40d183c5154e05d401f406994862ca2020c1850ade132c02384fb021603ea002c02d016600140828113024204cc2788b9f099a0fd4594822b165e00041e282f10c76155c01f8373036d00fe04b873f121e08e41a580af04f6208a016c02d0b022cba016c009005a2cbc003812d165100b60168355165d00b61b9836309fd0026474808f000204dc265810b165e0024086804116521e243b3816f093e2c9c0648a7d05e2035c5aa80ef062613c40818091011600fc1cc8795161204044034009801205bc5934009965e01a4594832d026e0f142b78001008e24e4265816f001200b4202845480d3042c001806b009e01a408c83190212042c001806900d6046400088e9165e0cb449c8b31145a032a084c0eb093e294408840c9964e0bc40b98980805b025c59382f101e605d44684009830a2c9c1788047021601ac59480d901920de42b1802d13160022064c097164e0bc402381550f360e5419b8799021e03cc0648108811f23a408b80d70659021e11880870192023c2f080bd08d9042659381a9007d036604b80d91661020e041844c80cf0b8403340d380460f62013c0d3002a0fca00bc011002e009a056c2e1030e1cc201cc0390001027617a871f021101ee04e807b015906de0c2838681ef011c07b40378a5200da073c0e7165d03ae00185ea8037006c0754099835a0262036c2e100d9031e04b80c71661050e0018142830717840c141b388c22cc2024c0491649048e03d8122835f0b8444741a38bc22a8459841a185c2283a0cfc0030b59067600084ca801700040058b3081bf011403d80de8337089c4cc4199830e26ca0c7c18713f906360c38994800b0014000408d842e02341da4187800a00020c2c005000103ee07d8b3080af015c598403b80762cc2003c0071661028e0518b308287050c5984183890e2cc2001c003166106063058b3082fb01ec421417b8c1e2cc20b7c303166105b65258b3082d301ec42f416794662cc20b1c519166105863d08b3082bf1f2c598415b80f6210a0acc2e91661054e5918b30829b14cc598414b8cea2cc20a2c3bb166105063d18b30827f1a8c598413d80f60bca09dcb47166104de5ab8b3082632254598412f8fb62cc2095ca37166104a64da8b30824f2404598412592ce2cc2090c92f1661047e0cc8b30823b1b34598411b88822cc208cc9631661045e17e8b30822b2594598411390222cc2086c94d1661042e5168b30820f2b6c5984105901e2cc207fc8f111de1bba072c4d3164d023619e859e80f7000403d80e3000205dc4ca407b899601ec0728ae1011a2c9c3518001145a22c419e80e3012e1784170899301fe23cc463893281ff1dd4305408d8002132c023808c81f7025c00380d9165103e604b85e105c2264c0668aa480f7038c00085e10802025c07c80bd08a208a41708993019a01ec2a740f98996000207bc3ef13a226aa079c98b123103ae00c801d0b0902f605e845081cb17ec59740839226020a02bcd4b03aa366c6af824f0fda2c9c41084bf00ae13dc66540e3800a0002070c4331661036617881750aa61d5455340d787fa000425c83850c5e1e4a068c1df044101ae5988a2d00d5032e1818b21164e15dc0d6873d0195033e5988a2d0f96013a065c2450b820852013c369004d031e55581590a2d02e611480b91661030605b833b07be150205cc22b043a02e426840bf8bca097c0b48450817b05641ac40bb95b22cc205cc003165102ce4ac8b3081532cc4268869f15b610a2052cb311012013c28e8aaa81472024001866c813f144413d809e81331e3440f408d80020334002822905c2178404b8731021e01d42a784851131020e228803100f6233203bc00109ca0dc44a34073965217e456a406b9662000c3e6404f809e2cc2034cb3112ca2044338404f80062302020cb311012000c4a684d0805b2c9c2b7873c805302f405c8a568017001417080971326000c516802d0456089411389ff0806002c1f7824510b200a420b402d899628b4066800505c2) (ReplayFast.packedGroup 6 0x2c593877515321d2c75e801302de05ec3288e7f1cd600540028ddb1a960a6c0c38d9b052a17b442082190e36053c000808905c2042c5448aaf1e92164c45780970cc210bc34487d30faa1ecc3d38d5f02560cbc41880170fee252c35880b90eaa134405d81071032014424089130fea01c410886b9110617d419f84c100660d7402289eb1df2036c47a8612805f0b8408581770e8620c43fb80b9027500560058b270eea004c0ce810b153200042c985a115e22cbc479818701d2276c04b82e1017200bc000800b002606745938187012e00541708ddb1a960a6c6cd82950eea042c54c85a102f619442c989e11df239fc0448e6b11de03a40eb8f4903663af408d81dd165236c40ed8133096e08643a1871b005a053c02c80650d1203f43d98819091e01c45ce868704221204513841f009900be31e875509a204ec489800302ee2ca401682b7006224f2016c70b0135005e47780ea802b042c5938a990b2603a43ba8a8910ae1bdc47b812b0e861ed43d3805d00b219fa009c229002a004c000817d0bc2025c1708401002d009e54c86fd0df627cc4778036802f061404140138016004c593886b04520054000809715321dfc17080ad031a00940bb83f1085e012c087801711e602dc1ca4017895a2a0a00ac0010995004e03b8039045210042f08001012e113c26580bd01f1002e0098229001612b43f4401382f6002a008c197032203aa005c017003e00042658047002a02dc0c28017004e042c00582f1012e004419b83af076e248c463857506c60f84017803b1652066427a83070f0e29c42cb40118002132c0238015016e004c0088185002e009c085800b05e2025c0168001002223e2016cb29000600b44308173030624fc09385928077025c00186350f0e159c040402f880a018a016c2150a220914425810f033e08e42b38074802b004c0088001002e042c17888f307de05cc49f85928027000400b810b0996011c06080010016011c265809705e2005400980f2804f089c1158017044a08741f78b290006100c00b821d1652000c1128011000208ac085800b012e10144ff87170d421f84288884a8017002c00bc1850bc2000417880970452244c2008001030a16ac00b85e105e2025c2658047017a03ca008c001030a132c00880170b5606ac4e88369010d007e53280048023009c00084cb003e00440d381ab066e09ec031402793a2000400f8011034e06ac00a809e8023000404c800b0216011c26580c1034e06ac17880970472231c19b87e10a220044087401f834e000417880970996011c08580c100160dbc0794011830a00040858047099603043c682f1012e01bc11c836315e200ac4d8400b831e002c594400d800a132c04b85e101a5002600280e3044613d417080f0800b00fc0068027000200140858185005a01540048005004e003401f8041030a00b4000837102162cbc01780b300120014000800d007e009c0208185005a011c25e837102162cbc04b80fb00a600ec4638a6307ca0cdc56085730aea007c47888ef0dde03842b38011154e05cc06a810f0056055c27383f680770004013800d007e00140208371097a06140168053021602cc07d809709ea08e40088141007602d421a87de8077041408981330b2500be2708603005e27741fe80fb0bbe16543c489c6805f2cbc30183550002011c085816d08d600bc0bf81750a4e01e406e878d00762a0a02acb270efe05b454c88af11de27743778567012e087412f85f109e900be270835506e200bc30184bd0472177c04880a7094e2c2c03f810e8023025c02384bd0eaa09645b9817300aa00440794055885a0882029c18502162d0451a822b020a044c099804f115627242238177016a04743c88a82809f061404b8019118e01bc19e844707a1010608587e8807f00240858b2f000a00fc593804108d60df2020c8f311be0f7c0e3403f82160084011801d004e0004597800500121dfc0b68a9906e223c447789dd15e21bbc2658897093a031a016c2e100010036013802d164e0032016cb29004e001403589dd02d9009e00280010ab5007e5418be3151500165978005164e007c0b38b29025a007c0a58005164e2a64085800102ce2ca410e886b0efe02cc34180ed004e0414089812102662c1c4f2871d0ad9009e5938187012e042c3bf82e10caa068c054825b0fae169a00fc01f04560414089802d0166048450e8133173e133405981f3164a001459381870efe265c0858a9901da0b3c44f8567012e0b84013402d807e2ca40968b2e803f00fc594804f168202cc0d18b25012e007c597858105c20104085869f12a2132c004801f06e6061c04b80b302c2265c02a899b04aa0cf4393811f0059013e0968b2e808302cc268403f87ea000c00f803f021a10440b1896f014500fe592809700060fd40c18007004a0b8428e896b0995007e0028b270002025c3bf810b03022a6421f819d11e223bc070801f028a12cc3a187a70d021a24012804e803f0014593801f0efe060447888ef01c219540c380010012054c3288f49165e042c21f8aaf1cfe0224735803f175a3af46cd8d4b05360a541e188410cc2357c77c806b0dde2ca46d880bb020e12dc3dc8b3d0ba21c6c0a78cdf108a04b402b86e50d0620640b58ccb173a09b41088481144e107c020404f80961912020c35d01bd))) (q (ReplayFast.packedGroup 5 0x4025809705c2040c265400792a225a2002c005005e2c9c006801e800b2cbc0048033105a00140038b290c0600e2002c001000a1bdc07484cb072a0e8201ccb2f165205fc0688ad4806f180c59740358002132c202801508a900ce00081c1006900160068004802300340084031801a06ca003c00d000d000e0068002805f00340b7402b801a057a013c00d027d00960068b0f1661008e00681288043003455c401d801a227a00dc00d106100660068118802f003408a4015801a0432009c00d0215003e51a800d965e0004170815b09960034141803d0245003600084cb015a025c0ad82e10a9e000404b84cb0bc2034a004c00d01c600041708229002a0cb40098b2f001e00241b1835515a100562f0875280270034597801507de14341168168801f0be400787890e05003e17c800d0032005c17c8013001a038c004800105e21e2444585bd11de23c4433801b04522d3c38c800f00de132a00dc02509dd0066593843f045212b200bc001012d003e3c485bd11de004c4788867165e222c00a832d001a00240058001039e2a240cb86fb129e14e4287857f0162216427683c7001e06240bc8061034900560068a210001004e009800d165e2ca4111807300b5004e3c48b29001a0004009870305f228840734013965e0cb4276801a801b0034005400980160024006c00510ae2d02004cb2f003200040068b29001200041708396801b0034593802700260004170800b002a27ec16489f0802b01dc00a84f1001a2c9c00580ef13d223bc478894f006d005600982c9001a2c9c03b800105c21004005878f13e22e7c4dd80f511e200da009c5f7045204f2006c0010025002600680088027132c023806c802323bc00881428017004c085800b164e2a642c988ef0eea22bc00a811b165208ac4798b2f02de2bc40ac8017003a008c010893c802f042c5938a990b2623cc597816f0eea2bc40c38001002e0f94479835509fd005e59482e109ea1e1c538818a802b000400982e10216002c5938a990b2623cc597877515e222bc544816f030e025c0ce802f006209cc3d3812b1062005c3fb80b90eaa1344594813b14e2005477c802b003a062a015c2e11226097c01980c300fa08e401582e4806717cc02181a0802b3af4009800b164e05bc0bd86511cfe39ac00a80051bb6352c14d81871b360a543ba8a9902162a240188001115e00bc13987b30786210410c871b029e164c3d3812b002e2ca425b8db10f7203f440c8b9d04220224038883111de04bc3ea8f49144e0d7402281490d7a22b479c807a806300040058b2700262a643ba810b115e00bc1708097033a00c402581028063) (q (ReplayFast.packedGroup 4 0x4001800511e6237c00686af000600041b18187012e132c10e82e10016004c037800f00220024027800100060d8c2658187012e087417083a504720d24262833b079e136c0b2887915d60c6c2f384568023000c000821d05c2132c0c3809700de004c005825f04c6111c0bb88c70b3a25d411c400d8002185c001400980060004265842711f5001e010800a800700040048007030e0b8404b80030172244a001c0071652000c2b3801c801300240108b288013002c1bd80010996025c066800705c22ca400180090a9e0cec015801c80130004265806d008e00f402582e1019a012409c80970012000426584770b6900263f08001164e001c1708b29000600740098a990eea004401281770cfa00b404e89e4800f005400b8019080a2ca400487bd0046006c003400980020334265809700160b8459381ad008e12140d782830361001e0008015000a002c0038187012e101412282e1019a066c265800d06e623643f0806716a602fc312861d05fe226c0ae8b2e800f000400a8097001610141228195032623ac34a800904ee03a445f819b000e1f840064007965e29040008015012e10140cd800b05c2132c01a800d13e2001c2a788d902e10036006800a80132cbc0008015012e002c2028245033600244d480c912d1003649c8b2e8013) (ReplayFast.packedGroup 3 0x30002004c0c38007050e021404b8009043a0b84005800300020014357400b833a164c5608a9901ca0fbc0374007800608740038535165d001e0008003000a1abc00340098012003447988df0002000c265800b030e025c10e82e10026003c00a80010006002c2658447118e0044023818f016e185c11c40159226096c2d48177011a011c008c2f900622c9a004c003000200141708187043a14c404b800d11e6154446f85550a860b2c2c384cb0eba0bec382889b026a0cf40048b2704be22cc2b38026801b23a40008003030e08741708097001a0a140148263018a00dc5c28b2e801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008600800000000008000400000000000001000a0a0000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008600800000000008000400000000000001000a0a0000820000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008600800000000008000400000000000001000a0a0000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 77, 79, 85, 87, 100, 158, 175, 219, 229, 230, 235, 250] 0x40008600800000000008000400000000000001000a0a0000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
