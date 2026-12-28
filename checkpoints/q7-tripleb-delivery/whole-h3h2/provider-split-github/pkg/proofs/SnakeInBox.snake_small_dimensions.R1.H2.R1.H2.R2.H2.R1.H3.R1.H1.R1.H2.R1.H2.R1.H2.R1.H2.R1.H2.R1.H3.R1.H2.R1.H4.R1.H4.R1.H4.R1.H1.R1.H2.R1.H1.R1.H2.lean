import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239464869)) (.fork (leaf 0x1a625c49883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x123816)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x106605262)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xeb5cf252)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11a804)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x11e635270)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe05b924c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bd))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x11161b434)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f899) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x12de54278)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2644b893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12589a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023fc4087f)) (.fork (leaf 0x15e2b45588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x10ce12266)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023fc7e881)) (.fork (leaf 0x1be2844f897) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12c828)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbcd722e2)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x125e44274)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1288a0)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x116e2626c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xba1540e815)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x130830)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xcbd9031e)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x134e6227c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2744c895) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x124818)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb215c2a853)) (.fork (leaf 0x1722a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x109e0c264)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xeedd63aa)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb7d68236)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x2022043f861) (leaf 0x12263d272)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2744d81b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe2dbe37a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1722dc5a8b3)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x11462126a)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844e891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfe5f525e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xc7d8830e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x13e84c)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x134838)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x4f01e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf75e725a)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc0d7a2f2)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x15226444809) (leaf 0x129e4c276)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe7dc8250)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x11a62d26e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x150870))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff3fc)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x122814)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x16224446889) (leaf 0x137e6827e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd55a3246)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xee19c2b847)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1328b4)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13a2544681d) (leaf 0x148860))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xed5d3254)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb5d64234)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x139842)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2744d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12781e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de39c578a7)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x1358ba)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844e899) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfc5f13e0)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc658523e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x12fe5827a)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762bc5588b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13b8c6)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe6dc6250)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x11862926c)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd3f8)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xcdd94242)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x14224447889) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2744a815) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xd8daa248)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22e454889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e264)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf0dda256)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb9d6c236)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x13a8c4)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d88b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe3dc037e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11562326a)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19222424809)) (.fork (leaf 0x14e29451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xff5f73ec)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xc9d8c240)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x133e6027c)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdf5b724c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc558a7) (leaf 0x2b5))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x110619430)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x6a054)) (.fork (leaf 0x14227c4e891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x13623445883) (leaf 0x12be50278)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe95cb252)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x11c63126e)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1318b2)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x140850)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13a2644a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd45a1246)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc53827) (leaf 0x152874))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x107607262)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744681d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12a8a4)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb4d62234)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11f637270)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe0dba24c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc5382f) (leaf 0x63e))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x111e1c436)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f891) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfbdf025c)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x13d8ca)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b45588b) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10d613266)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x126e46274)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe65c5250)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c678cb)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11762744c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x101dfc260)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x121892)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x13f84e)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd7da8248)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b23542c855)) (.fork (leaf 0x1722c454889) (leaf 0x154878))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12b8a6)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb8d6a236)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x2022043e879) (leaf 0x12363f272)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe35bf37c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba354668c5)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x114e2226a)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfedf63ea)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x109145) (leaf 0x120810)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x13365f27c)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 64 [62, 60, 128] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f63d479873)) (.fork (leaf 0x1422644b889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12681c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x10fe18268)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x5a034)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf85e925a)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11e80c)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x13c848)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2844e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x129822)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb0d5a2b2)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x103e003fe)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xd0d9a244)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x16228448889) (leaf 0x13866927e)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xd5da4346)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10960b264)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17a2744681d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xee5d5254)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb6d66234)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x12163b272)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe25bd24e)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1622bc568ab)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x113e2026a)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x12620c09803)) (.fork (leaf 0x1422744c821) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfcdf23e2)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc758723e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2b44682d) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10e615266)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf5de4258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbfd782ee)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x15224444809) (leaf 0x128e4a276)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe75c7250)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63cc6d8d3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe3fa)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xced96242)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x13766727e)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd9dac248)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x133836)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf1ddc256)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x20220438861) (leaf 0x125643274)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d81b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe45c1380)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de39c678c7)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13683c)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xda1341680d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e86c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xffdf83ee)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xcad8e240)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x13466127c)) (leaf 0x1ee39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1722644a889) (leaf 0x145683286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdfdb824c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x110e1a432)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x73066)) (.fork (leaf 0x1c22844f89d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12e8ac)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xc357f2fc)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x12ce52278)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xea5cd252)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1388c0)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x105e04262)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd259d338)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x139e6c280)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x123896)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x106e06262)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1422744a81d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12a824)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb4561234)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x11ee36270)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe05b9370)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da394568a5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x111e1c268)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f899) (leaf 0x14c868))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xc4d82302)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x13d84a)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdb5af24a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x10a16d) (leaf 0x10ce12422)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023fc78881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12c8a8)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x126645274)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe5dc4250)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c668cb)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11762726c)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1308b0)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x121812)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x124898)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d22a452889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x109e0c416)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12b826)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb8569236)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x122e3e272)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe35bf24e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x114621440)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x12222408809)) (.fork (leaf 0x14227448821) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfedf625e)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc8589310)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x132e5e27c)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdd5b3364)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1348b8)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x5602c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf7de825a)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc157b2f4)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x19226444809) (leaf 0x12a64d276)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe7dc838e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x103e00260)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x137e684ce)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd5da4246)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x108e0a264)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xeddd4254)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb6565234)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1398c2)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e634c59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12789e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11361f26a)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfcdf225c)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xc6d8623e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdc5b1360)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2b45582d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x10de14426)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf55e3258)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbf57723a)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x13224444809) (leaf 0x128649276)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe6dc638a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x102dfe260)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xce595242)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x16224447889) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd95ab248)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c440871)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf15db256)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xba56d236)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x124e42274)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe45c124e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x115623444)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1662ac51883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xffdf825e)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xca58d240)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x133e604be)) (leaf 0x1de39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422644a889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdf5b736c)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622bc5588f) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a268)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x72064)) (.fork (leaf 0x1822844f89d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x15623445883) (leaf 0x12c651278)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2744d88d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe9dcc252)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x138840)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x151872))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x105603262)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x1408d0)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16a2644a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd4da2246)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xbe15c27847)) (.fork (leaf 0x15229c52889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x132834)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xecdd2254)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb5563234)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11fe38270)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f63cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe0dba372)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x17e2dc578a7)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x13583a)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f891) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfbdf03de)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x11f88e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x12f65727a)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdbdb035e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10d613424)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf45e1258)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11d80a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13b846)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5388)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1025fd260)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xcd593242)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x13666527e)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xd85a9248)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x20238440861)) (.fork (leaf 0x1d22c454889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10a60d418)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf05d9256)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb956b236)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x2022043e861) (leaf 0x13a844)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d88b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe3dc024e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394668c5)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x114e22442)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xff5f725e)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x120890)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x13365f4bc)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 64 [62, 48, 128] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x144681286))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdedb624c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x110619268)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x5d03a)) (.fork (leaf 0x14227c4e899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf8dea25a)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11e88c)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13c8c8)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1298a2)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb155b2b4)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x11be3026e)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x131832)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd159b244)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1386694d0)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141852))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xd65a5348)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee5d53a8)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11b806)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x121e3c272)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe2dbe24e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2ec578ab)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x113e2043e)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12f82e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xc758730c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdcdb2362)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x10e615428)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc05792f0)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x19224444809) (leaf 0x12964b276)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe75c738c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c728e3)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1378be)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1035ff260)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x14224446889) (leaf 0x1376674cc)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16e2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12581a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10c611266)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4d897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf25dd256)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbc5712e0)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x125643484)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d81b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x128820)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c6b8c7)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1368bc)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1005f93f0)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xcb58f240)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x1346614c0)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 33 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x145683504))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdfdb836e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1622bc5582f) (leaf 0x2bb))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11161b268)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfadee25c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12d653278)) (leaf 0x1da3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xeadce252)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x11de34270)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x105e04406)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x13a66d280)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1de422d849283db07cc0f682de80f301e420d88b8848707e4121407580e601d4220c867117110fe178858909ca137221ec867109d10ee27f8558887309d413882e8886f22344308813113510d60048891103a21e444f443390ba21c420044198ba20ff2206c6bb12ba1afa200c85512da21421ffc7b30f6a0b9a1fec6cb0d8a0baa1fcc8b702da061212fc72d04bd0fde11c871504bf1cbc175424383ea0b7a03ac0750b3d08ee122824305bd08e645c871104be1c52112c23b04720b7a111c223044a0ba21facd351a890e261c48b9487e70e245c943f187122e421f7c389171d0fb61c48b8c86130c2455643eb86122aaa1f4c30915510f9e1848aa687930c24552432386462a7a1dec32315390eee1918a9a87730c8c54c43b786462a5a199c33315010ed61998a7e87670ccc53e43b1866629ea1d7c33314f10eb60058a7087570d4c50d43a986a628621d3c353142d0e961a98a1487470cac4fc433d867a27a21d0c33d13cd0d061a089da86f30d044ec432193960de419089bc873f0de44dc439d8ec625943b3439b857a03621ccc563125a15821cbc24105bd0e5626284c711910e4e45d86450fe61f221c8c6450fe619ea1c7c2ef081e1bc420140dd81ba22c21c6cba70cca2ea21c4cb8900022e2a1c1c5c70b92172c2e682eb0dba1b8446440219162036401080de86d301cc037434593e227cc19dc41911690cce53a82f114ed0c8e549850515290c4e54188f915090c2655082f7154502ce22e80b3116d0c0e5308a5f11ea28d2064ca490186292a005c00b14b62924525830100160d1c1a98a5b0192282c50d8a2d00160d4c1958a5b019229745208a43146a28a450c838314110c0650f88f3144103265258a491402239c501400b871203241a98a1d068e283c1a289ff067a27bc184830306260c8c19983010016350c6a0897e8017002c4c643018602266a199c33313490c8e19189b286270c4c4e143038606274a184c33b13c103261a9834706560cf41a08a311466287c5108a1b141628345008a0313f627a44ed80c906420c244dd89bd136e26ac08c89a88193272c4e289c701920da21c4c353068e0cac5228a47146a0dfc5168a1b141a0e0e4fc89f111c627ca1bfca35143e23bc510437986f2269c17689a886f30c244d54369894622c21a9ca1105ea284a1a3c32b068a27f2195c34706a60cac1908309139a273c4e389bb137a26dc4d5811713510d4e1a089dc868f0cf44f54345868a0d0419d89de868b0cf44f6434193aa000c4eb433d93c60bbc4f2433b86060cac4e8430386260c0c4e0431386460c4c4d8432386660c8c4d1433386660cec6a08d3f12f90cee005898a86670c044cc432b86060c844df430386260c0c4d7431386460c4c4d0432386460cac69f8d3d12f50cae005898886470c044cb432186060c244d6430386260c0c4cf431386260c8469e8d3b12f10c86005898686270c044ca43098606267418483131a7234dc4ba43138016260a184c30113210c0e18183091a7634e44bb430980162612181c993060322b44c7400b91522602004c0091242002a17fc009123e002a17ec009123a002a17dc0091236002a17cc009122e002a003c009120a002a002c00511b2001a17bc00511ae001a17ac00511aa001a001c00511a6001a000c00111a2000a178c001119e000a177c001119a000a176c0011196000a175c8af11562312174c8ad1152230a173c8ab115e230216fc8a9115a22fa16ec00b114e002216dc00b114a002216cc00b11460022167c00b11420022162c89d00150b0e44c800a857320bc00542a7905a002a144c79f00150a0e3ce800a850319e4003427f8cee001a13dc675000d09b6339800684bf19c4003424d8cde001a124c66d000d091e3358006845319a400342218cce001a10cc6330015084e28c80068423145c00341eb8a2a001a0f4c513000d079e288800683cb143c00341e38a1a001a0f0c50b000d077e284800683ab141c00341d389b6000a0e5c4d9000507262228006838f110c00341c58882001a0e1c43f000d06fe21e8006837b10ec00341bb8872001a0dbc437000d063621a800682f710cc00341738802000a0b0c3f9000d051e1fb800682870fd4003413d87e6001a097c3f1000d04b61f78006824b0fb4003412387d6001a090c3e9000d047e1f38006823b0ef4001411b8776000a08cc3b90005045e1db8002822b001c1da80048227001c1d98004821f001c1d88004821b001c1d78004820f001c1d680048203001c1d5800481ff000c1d4800081fb000c1d3800081f7000c1d2800081e3000c1d1800081d3000c1d0800081cb000c1cf8000818f00241ce800a818b00241cd800a817f00241cc800a817b00241cb800a812700241ca800a812300241c9800a811f0e24004408d87060022041c345001101f6162800880db0784002406b83960002034c1c90001019e0e2800080cb06fc0044063837a002202fc1bb0011017608f800480b7047400240598232001202bc1170009015607e8000809702440024049811a001201bc06b000100a60338000804f0194000402580c60002011c05b0009008602b8004803f00a4000401d804a000200dc02300010066002801f000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x13ec2e485bc81c71bc437682e681bb22c406e88e501c50326139826f118d002e189872506120c8c19e8a9106660ea41d1800b06560d1c1a98a7114be29cc50f837f01922884530847313e503264fc8a0d0192288450f8a6114be280450180c1093e22c2064ca1b141228645178a410192295a1d1c3a314520eb41818a3c87530eb418183a9148229640058a728e4b2abc55c4313959a2b2c3928abb06262af2392c33d151a0ef41f583b5955e2ada19ec3b50e4a0e9c52c833d0752290a392ca6f074e294c5248a4b14da298447b8a5e874f0cf451f8a3d06fe0d061908a24867b0c841d18a2a86430e9c3928731067a0d0439183208e630d144fb47258d7e281a391c9c507ca271a38ccb7b000e2df2387cbb5000a2eda383cbc30d162f12374c6e9116231fc1608c7c8dd331f43cd8c7e8dcb22ec66f880f19b91b8645d8d070cd2341236dcd2505fe349a1d5cd2d001234ba1d4c3a3145e0eac35f834714150e8e1d486db068a0e8a36dc6bf14111b4e28186190b811afe500808b14051ace52f8a6109a6133417544438a06186422146b18d0a1de41e286a68d3b1de41e786830d4d1a6e432857f10a91a460ec81fb03991a3e32186ae8d1b172c2e483fc8cf71b5446446758d6e1b041ec860905d61b4446446098d9e19d22d2c8b509e222d443286090b4916a620885a88cf3169445a467789e2169233ac6d305d51126224844b05cd19ce20982ef0dee10742a24671916a219c2d041d5916a07840ea85a08cdf15740ef866d82c20baa335c8bb0f9225643e545d38baa174c26245d98e1e22e22cec59d1169077e2ac81df0ab917562ea85d907f90e5e31384fd0ab108f611e839680db0984036826683cb07540f2855a8cd321bc45a4667916212b40c6865f89720baa328c09f01460b7a315c2d705aa0b7a2c9c3190636231a2a1c6db0dca0baa276c8b90c921dcc377886309a1135e45c871512b21c5a0c6c8b1095a063425444d18e2222e2267c7c51175132e26784d1119113263fa87f10fde1fcc17584c909962322253ccc30fee331223ec769127e1daa20dc315121a0c3a0dcc8b7035a06220bdc7890f222322069c4d509ae2322019c705083500c634182e6805f1c0c3418762805b1154382876280471e542a1401d95ce2bf200dc02d0066007400d802301a605ec07080310ef200bc45984a708fa122c0dc84ed117514ce21185be81c30384458449185920cbc186445d8e3222e21ccc663104211fa0dcc67f089e1aa424a84b707f905ee069802f116600c4011803300360074176817b037211f422e847d0c4e1e6c2f182b30a8e1de4214852b05ce18fc45d41b989ee22cc2b288b10372038c15982c10c561de433f83990a3a11f4295849105ce18fc45d44df8c4e10a42c9851289231154382876888bb22cc2b2851d09be14ca0bdc02f116611f4017802d006600c445987790cfe1aa41fe845d031a05ec2488605116911761768033006200bc4598779001a18c422e860511691176459848b08ba22ea318c405088d14fe3bc853e8baf061c45b41b9916218c407181b9116e17fc2c785d68c671f944ae87e88c6322c40d680e28c27139c26e45438c62150a2feccf105f633ca2f1c7790bc5136e4808186890b06ec242448f8cfe1da2218cc4904ee312a0f9c2eb0c861c62069c0d3005e00cc459803100060bb423e88b309b622d43bc8411091d034e01788b308fa00b4019802f11661de4218802f1166034c30288b481a7007400d802d0066008c01788b301a607cc06885fc886322c426086051169022e04584311161183e60e8c308c03322417c8c8a8bfb00cc018802f116622c4176808b0ef20034245844708ba22ea2e8cd110ba1179632488ba8bc7113c33f87690a0f25b428345d7916e116c44b85ee8a7f116c44b867f0ec9034e29f879b01a50bf617e8d1a8ba30bf468c45b18fe21fbc46440d3805e22cc069880d117510fe28e84ff087d165e3fc88c88a87224444f448190f221c446440d38a8614fc01780310066000c17688b30b2e10c406984808b2f129c45a84eb091515c62b884ae8aa309b413f86a4891f102c2474481890222cc29584a7116a122c205841109ca0bac31c82e6890311e424085510ae324a4258417182e222d42b1c5c90b85157e44988790c4a227a2abc64d1175154e3f189730fcd154623c8481095d151e3cd83e30955151622484028a8714fc017802d006622cc3bc84c10c0a22d229fc8e5116114d62c184dc8a63209c186452d8d8224b435f452b8d4e258435242fd9a2a0bf468b45198a061f8228bc6270a2512ae25588b08a2322c41f185108a2b165c2ca82e68a2721fc28185b88a131c0428444ab895224e425545119162187c22684a88a1f164c2c882e68a1b1154249450b8cfe1112261c8b702ce06120f9c779098617fc0f945098dfe0b9a283c44f0f261d9226dc605116913660e281e705d5131e2ac894d0ab5131636386c91191130e45b818901ba183c260c49312721242253c6051169128e0e382ea891f22cc24584e509d60b9c17586830c721a9a245c8b30a622534297448585020baa23fc6b912c21ada23ec80d117511d60c488b687ef0fdc45c445d89ce0b9c33e84538c7e1a9a0c2c185116d111e382859308aa100a222c6fb0f1a1daa221c58f10fe16e220dc70305cd0e1617e838483e7)) (q (ReplayFast.packedGroup 6 0x1afc1d0880316c91afe35f8801169d1afe35f87ff16711afe35f87ab16451afe35f879b161d1afe1e4872315fd0f261d786e515d10ebe1d783c915a90da61778011044a0da21d7c3b7075e2b0a015c00f001a0bb402781ed005517ae2b681570e6514d645b85290c3e11942f544ff8a4e1ea417884ff09d214d22a2c70108160bbc2c5842b0a8918c6177841f0c610c86190879c86f30c8452783790db6299a1dbc321076e1afc52845fd8bfa1b82374c6e90dc1217e65f8cd090b733046674857997e333a425cc9f195d20fe64f8cac907b31b41f94839988e316a418cc4518b520be60e8c32905b2fd4605482b97ee302a414cbf71819209e1f48be087132d641c4482596b60e2240dcb2f1685204e5968b4290232cbc5a2480b960a2c62005c00b15e9201e0058af28f3b293c1db43218f3a0c84513479d944628ea1d5cd1f07550fae68e83aa877b347c69143b59a3a348a04ec09d15b90e7e04e8ada801702740058ade867b0e7c562409d8f3a0ed41f583bd013a0cf4547479d873e2b22398c39f158d0eae69083aa85fb344c17e46e19a061b82387ccff0f3917f666d85fc8dd333642fe469199ae1a4233dccd50cf50fce63d83f287e331e41f8460198ee18043748c828c03180464743e9974a0fa21f3cba307cd0eee5d083ba8e0f2e741dc438d87da1c1c3878b9b071a2eaa387c70f17711c1e3838bc687132dac1c443b196d20ec21d2cb6707491c665b183a087db200c1f6871916c21cc45b847198e322dfa401cb4b10032cd43ffcb1f0f572c2c3cdcafb0e472b94372cad107930ebc55f43b794ca0de21d7c6db0dca0f241db8a8714c60eba372caaf15611b6e52686bf944628da1a2c9b706890fd64da834487570fd41d586db1a550eae1d58d3287eb0fd435f86db1a511afe1d58d308bfb17f467786e519c917f62fe8cf88d231a4467686e519c51a462fe8cf68cf719ec67586e519c119ee2fe8cf487e70fcc3748c8687e7180464943f187e21ba464243f18c0232421f7c3ef0dd232021f7c60119190fa61f483ef071a2eca1f7c70f17810fa63838bce87cf0f9c1f4838d17610fa63878bbe87cf1c1c5e643bb87760f9c1c68bae87cf1c3c5de43bb8e0e2f2a1dcc3b907760e345d643bb8e1e2eea1dcc70717910e261c483b90e622de21dcc719170d0ec61f983b10e622dda1d8c71917090e961f883a50e622dd21d2c71917050e861f783a10e622dca1d0c71917010e7e1cf83e9013a2a2c1dd439f955e2ad21bcc37907ce0ee41d88a8886f32abc5594345874a1afc1a283a106f20e7c39144f389e622d233ac7ab117518de673882319d1185e3d784e90b121372160c79b058222c2256c5c70b9617342e486750cae0bac1ec86bb0c1219ea10cc8b10c2e12b410c855a88130004343865d0c6d100e17784090805184e0008690899702c40b181a9031d1326178861280df0bbc043806e84671fbc3f884cb0991040e1778073046601ba011c2f10222040a004c0090045157e17785448a8f151c458444785de111a1c8c0090abd05c60b38170868300141c8426d84da09fc1a085508ffb099c48482688f6b11bc2c2838e8ed709ac47282648c6b1d8c49e876a887f1ed421f45a38b4622d22d0c5a11169169e2d388b4800f001c31a425584aa22e23fdc0010c6d1fe617d88308f8f1f1c45d438785fe0e1a2f7c5ef116d1c5e38b88b88e271c4c45c44358f2210d20e6c00103991c5638a88b887f7000c1fd47a385f21e8a3eec2f10205095e12b88b884b3096445c425d84ba22e2163c2f9058d096e12d88b88a370bdc28d47cd85de01ba3e5c2ed005504ee09d88b2826b04d445940618006018209bc137116504e609c88b289bb0bc426e41c1800e07023e4c7c911751f163e588ba8a5f14bc45947c38f9a22ea3dfc2ff11351ee6004889e8f07167c45a45f18f8622ea06dc0db1161036606c88b08317062c45b4189831222da257c4af116112ce1778402896312cc45844a9895222c21e9c4b111610ece2f888b6874f12b4458438b80120e2a1a0c9630d55010602083d3116502761d9809d14d20c0c52f8a6114d612fc4588a4b149e28e41a08a1f01662882180ca1f08da288204ec783074e292c5248301074e29243c1809d068228ec51183a50d7e0d141d083790e460e7c4da88db136d0c0651a8a3906020d0204eca1f013a28823dbc1a9031d17b645b85ed129e17ba099c13311651ec63ba845b073902be0fd81ff05bd02ae05780ab05bd1d9e2fc8417092d1d863b089630ecd1e8645881b5009a03622b4cae10ad22b8a3cfc0090715037e06f88b0877f0bb434083e1077d1c8e39189c8874f0e9c52946e18dc2342a3cec6e11a111e0e1d38a54868b0d144fa46bf8d7e2812388c8b90c921e0c3884785916a10543bfc8b50b96168a3a7cb310b9e2cca3a0c8b51192127c2e685a28e731de401787630d0a0b9a39ac3d10d591cce2b9815f05d60014174473196de06cc5b64725967e2cc44818b328d9b2fe43668bfa8d1f022c04385b88c5f0cc4239462387fa1a3c175449f90c221744644473862a242c18643ad86720c5a0d9c623116e06cc31788b0875322dc0ca85d6830f22dc0ca8187074705bc0b682de86ff10bc25443538a0615621a3c12d028e1a92199c2ed077d0cae45a85a7128a168a191c8b510ca0c4e274859e8613) (q (ReplayFast.packedGroup 6 0x326a514ca0319391bde45c82e70dee18f42684a27916204341eb8666944b22d42bc8a238b960caa50ec2eb1142195c3f34a1b90460c324cfc65d133d1bde37a86f705cd286643f89c390c6270a50bc339061927863ba89e0942b0f8c41086b6942721fc28185c0897f298425f8a5e936322e461084311361284645087a50c65283e45b81a7834e062a506c34507ea0ebc2b4801c94170c74504c30f12320c42503c689140b1e343b645bb8b7625442dc4a018cfa1a0417345818b0222d2403c5cb084616f2005c3f5100e281c5678a051402002a503c39f001528160a98aba9407325433a8c9687eb2a0c45d84f315090d161a283d107e91e1e639878718e1280619e809c93ff118c21484b2932f22dc04c81ad132d27f6197831688cf119c1ee83c68e7715a455e40459172105439d85d88037011400d87ca853f0a7c15288c693f70aa4147497b916e02644bd49f9811610bc13249f785821e3c135465388ce0f7419941d783ae09c43b546398c72194c3fd49cb93961fa24fac297051d27ce231846705cd27c602789ef806a1f2a08cc119022e12a24f6c4af024212a24f5c8bb05d6230c322827f0d5d27a619d841704b524fe25c83cb127e279e497849492c7108c4b149e5897612f446449e3916212dc21184b08c9722e432589e1882e13424efc9d5125e22ba4eec8b105d60f6433349db916212dc21184ae8087006c02187ca93b30cc418b49d78d5a1abc1e8880f0265157e214855e915f22d42e488ae93ab22d42e484ef0cf1203e40788ba891722cc40684f10915274e301860b09892746354824d0d4d273e1e887ca939b183423a41e78f06079c2d141e180721f2a03dc1e10ab501c603d8070939709243f049c9916e065423a49c7835a22c24c9c3fd132527161fe82eb0c8a1aba4e1c7a510a1270643f88fa924f249c35749bf90461aea40ac6cb10290dce1b9835c937b22dc0d381849377219c2d149b98aca0baa4dbc2f105cd26d665b8cc6936722d42e584150a6526c66148941987a314a299c8b50b4225042d1437987fa1a34299432187fa1b02181c32106060de24d7c07710f5054e570815315c526b66528cb6935722c404480d893530ed41f5456186a6140c2b049a795c215cc57149a596122c424d1c66504d5268622e81c309a1267e31e87fa933b058c0b282de9337069423a499991761924407813c92b71aec4ad86bc902b0f3440a8954932f22dc0ca8474931722d42e4898a932b2b842b68ae283332e5c2ab8b98832706640c988c68ac3048c2b049878b8e261a4c9c2eb0c46190c493c9270d5926461f188b0931f13bc3fa85f091f7172447d419b832a22cc0cd86771169263620782e6931722d40cd81950cf213ac459498989ba0b9a0f4c1e90cf1261e2e688c8930b310462b407180e21f324c1c1fd1259260645b81ad030925fe0d484c28cab0ff417586550d8125f627482e692f722dc0ca81b882e3059c4a6893702e125e62e582ea92ef06bc46349758a3a1484173496b96222c924aac6a912aa1aaa4b3c331061925961f1839892c7172c2df4961882a1c6a4aec5cb084e16fa4acc3cb0d5224840a3892f0931254e20584b2929f0f04199494d89ee17242e041e38426078c2e043f78c9204f6353813d0d5d07ce45c83f704be10540f9493f879612e424c493d916212dc21284ae927722e4324886d09a124e61938316926b12e426c492d86720c320b8c4f702e123d6281842f110a16e22ffc5ff11e924a645880b1124706a406c44379172105421b469f8d2e1a7c3e14921828e04f424a41bf8f0606fc33c491f896e104424b491d917622844614711917221b438848d58142029416f45f78bee23542f9491b90460c4248bc7710efa16c2485c82306721ada484c2e711b60cca482c16b02d22002480c5c10b7e13dc21183fc91f713ec2e048f98116021425448f78bee23d628f85f291e7208c18848ef90460cbc35b48e7884612dc25a48e590420d4a471c3c50665236e294852705cd23660458089095118ee31d864f0ff5235e159809b051d19be35b86bb045219ba46ac5250a460b9a1e3c3c70665234e08887dc91a30bdc21c48cf9172103c4368436919b11a42fc84b708221de424b48cb917621b432487c68993148c26444379172192421b4413882612dc24b456389f6158a462c2eb07fa195c36048c391761f0c3e28645118313bc17548bf8ede1ddc2d848bd8d1a0ff4457c4ef0b4122b63d387a905cd22ae31f87fa915322e420a85a303921c52453c4230b9622962e1894b0b7d228e31e840891331e9c44c438186ea0e0442648a18fe61fd4175489f883a100a44ec675059222ec432884e913718fc20448998c821022445c035014a1f2a444c16b02d20b7a0a7c14f02a210e2168c2d305a20b7a43dc14f02a20ba243ac0b105660a3a439c1a7032a063a437c669117521a63d288ba9007118425948018402080c16f47ff8f5a1ebc17346078f5a196c3fd443791721dcc26842ff8eee0bfc30384368f57328c65c479d994632d21f7cc9918ea0fba3cdcc4f18c11cce6128c3e8e47309461c471997fe30521c6c38d17d11c1e5ea8be88e032f545f746e58e321c1a370cb3716991b6e59b8b528d7f2c3459043ed961a2c9a1e4c3c915f90ee65608ad887432b04569438d871a0e841dc83ed173d0e361c68bd68743) (ReplayFast.packedGroup 6 0x17e42f94725967e1c943a789a481bb22c402980dc948311d426d8a40941f219445a49bd87ba2b324b7c31d061d23b645b8a0f11da26f2384c70912de2bca56fc3e30c3e077a385c51f15be0c3a384c70b0e1217c257ac68907c21ada579c70b0e12133a578c7e112de1f8a23ec7730cfe11f2577c9f305ce1a143b44ae99162183440d4ae78ee62b62572c09911612b2e30681b30315147618e841a89cf03a407d851d09ce13f45654adf863a22ca56ec08b0b792b6e44b8a5895b31e3424745658b12162c173454397f2150c5fd44eb89d617242b2851a95ab140426e484d91e22132569c0890566098247fc8770b9a16f2425cb5f0c1a2d7204ec84b013a1bcc56b409d813a2bba379cae115c623fc56742359822303c11a86f311712b4645a88650f052b3622b88e295971ffc4c44ac988aa0e3a563c8bb09e219242f8896f099d2ae630c8627157222da562c82306192b0e411832f0fd12b0621789ec929f1a144a747c791761f1c4ab87c4957f022c3328727057a0982232c46108ca0b9a55cc0b11161008645882b30041054e55e83b911662bac5768153159e0e8255bc8b7014e065426dc8b709b611d2537c231151a29bc45c47b991061ee24bfc97f116d2ad63c28ab383ce0baa558c231019209a2514c87f0afe23ec4bc85c092070f8c16648f1846a1bbc45c42cd8c4e0d4a165c2cb059a2a3a40dc8b70bae23c40c54811903620445988b331652240c58e48d19176219426748bd8ee61bbc3b646e3916a21940df41bd892a06f42494669912e175a326c8b114920c0418143f397f21b8c5fd4393923a22ec4508669128a21b43e483930c9a0bac468825c87d322f445a43bb87e60fa21d2c3a507750e361c68aee9097027457843e99452212a1f3ca29195506661f3819907d22f8a54fc3e717bd2a461f38bdc87e331ac1f84a8f816a2a42228c0b308a222c2236c0b308da22c2306c60d116911ae059846b11612a160838a8e8f0f03f43c341718b0205c2454c8a91169296e3778a5a944f1e0454f44e189c222d2290c23f15090ece45b861f0765119e290846693e3041c5134097812e27c24cfc67d133d277e4ef88b4939b17e44e646ff8bf2183423a46078dfe181a401c585081e200a451c6ed1145226e3d3889a86d300341b449b9809a26e2526c703149929f653e88b691a70b34469441f8afa101c20f84b28483059405a824100dd2266376889887730fd41dc4aaf8366186c0c44aad8b6208cc3018496955706cc0d485ba9553219c4294aa785960b3416f4aa58b0e213a551c8db0be52a860c8859294b7225c52d4a9f882e2a6a54ec3cb0d59073631581cc95371924436871a8bff18642c785fe953321f4200445f8ed211f422f8474952f31a41f84a9587c61562547ca8f1175014602887ca952718643374a91816e0b7a547c8a109de1f1a2d3c1b30309138627085c90b4d28ae2bf89a292a322d44a8878291bf0adc147483f815202b416f40e19162037c46f80e08e631cc441f49b9812e27ba1e4c3af079200740a98ace921f314c300ca2b18ca18022b3c567137103be5308a5f01de12fc45844b58cbe12d23cdcbf9121e2fea1f7c79b07dd2a363798231117100c6342803095171e4c544c3e30d75251e458879309512376459813b11ba04e22dfc5bf128e16f2543c8b10352037a216c455081615f4216495192a21672542c23111721bcc3d84a83963a1d3c5928b3a950302d44004a7f8f2622c2522c45f1489278643389e08dfb278445c442d8dfa10b4259472596821c9458e8b2494fb062c476818494f71e9453cc8a10fd115c62b888b094ef02b43e5420b839e082a53ac2df0ca21f2a539c3e10a420f0e1e1833294e31bbc537c7750ec529b60548a6a82bb22cc0ca813482b305640ae88c694d702143e64095812a025c16f4a69945232a2533c1dd0ed51efe04488e08bf717ec40487be91d711c423782e681b7036447580da9347220442c49078cca1daa470c267120e099212bc8b904ba238412b46618cc2268a4a1c9431175252633281dd0fcb1fac4a487e494cb02241334a638bf2105c2494a5791660c7452b4a5d8582098252dc58710ce21624a1c7c712861f0a52cc58f10fe216252bc03f0265295604580890885294e15e8a3104c2022c2214a518cc21fea527c86510b129363d68a42948f116c522c7790ec5290e34188aa8ef705640ae80c884ab1dec3b98254948306cc2e04a3f8f4a21f442c4a3b8f4a28ea51ec13709e713cc45d40e781ce008403682e8947721f4284885894731b346014a378d5e04f413d82ea81cf22c4073807f01bd28ce45b80a71391057e11680a7056227d20abcae115c6055c0af82e894630af404482608cbf12dc32f4a2f8266016c09a4a2d91620e9c49983d2940719fc3bc876491ef0f8c1d3483d8c3e23da413c08702051e1e3ff88aa8dd322dc22d88970bd90ece22683b28c6f18dc37447318f0e20f21f7ca030f0e0fba33dc6370cf518063c3860087eb0fd439846e583321b921ddc19907750f9e0cc83e6873f0664413438d87ea0e7a19ec3f5067902761fa809c868b0d141fa819907190f261fa834507910ebe1fa8345075d0ede1fa8345076d0c0e1fa83450605202e005880a8bfb18dc2fe46918c6e1a42425ca03109520fe501883e87e31e1c1f843f38f0e31bc1f94a2b9406)))) (q (q (ReplayFast.packedGroup 6 0x39c33282f707fa1af2401c1ad031d03de214880281eb297c07a80f69267229c47d82ea861324cc1844143948218342d14121828604842ad4bbd93ca126a5bec8b316fa04ec43688ba827704ec27984ce977722dc53e818901460e8a5dcc8b70372206c0b6883e81b7036c458424d8cae24ac13d824d0e352ede30685d6897f28d455e88b31162292425f80b291831fcc32b87ea8cd723043354a1d822a04340898a1c85330f9c65d41ef856207bc14c4bb58322063a5d9c60d12a12ec61ec8a2c975f22d42be845515662e1e5c38492975b1994488464d8c9a0c044bd8a34975722dc32883a8947328e45b34ba9916e029c1d44ba797da2e7228dc2b30a3509f613c827d118d2e9611680c904d52e8e3268301012e28d25d0c2f705d1151e045854696ab2d541d845ef8af217e42f74b2d815a22c2575caeb160108f611e8b2c973f10e41354b278bd62b8a122c245164d27fe20789fe973b300c5b34b9b807e05725ccc77311d60e721cac39511412e5e1d0801c96fb010401f86a693ff15f44ff48c98afa0e3a28dc08504c107ae3c081ea838313ec3fa84ef0b92146a055c0ab14d5030606081c08e1f007435f46df8566240c45843f397f22fec1f986df1191174638785d096a3218c5be42f5890221620abcae115c6055c17a8b78874b2d441d24b9583b2098207bc0f7118d1e8604487a083d70ff40f54b6d87961aa252ec64910c62682199c3df066517562d185a10c1a2db220cc5d50831253e3328a5c8c27184c16f4299847e0a64053828e81b7022406d43d587aa253a215c42b100508d63838234972718f4528498d8af615f417346398c72263411c405f830a017c2eb48a991520baa5c4c23f0532235a084c109171113f627e84dc972309342ec4b8f916e02c44c04b8d8c921762537c23f14dd2e062788950909722ec43686471702212a5bfc45b089e25fc458494b92962dfa55ac8b5082e126c249812d15692e2e3c9876897132dfc4ee4b87825a125a5c2c417062721b41894b838eea124a5b0c41716c12e0614087c2935317f438789a8927b24f41754b7f821a044c5bb49dd93b62772084c107021e2dda082c10902092df632484d096f718340c546e59176191c3724b798ada15cc1754b7791421fac319865709f60baa2aec121028615724aac4fb0c6507ae4aa83cb0c4507960f2859d00f707ac03d4b758c16180c46441d58a02075422482e70cbe2dce1ef8a2c96bf2d7c17546f78b12162c37b4b1b963622da5b8c8b7032206840c54b6f939e124a1a2c34504692db6279813896d711641e2849295e70ff4579492b8d7a24ac3604b69910621dc4e94b4587960baa58dc1910346062a2afc57d0abd2c162b6813495ef15cc09a46fd8c821bf2373c6e70f1a1da24cdc8b70322266a368c5cb0b92261c36882ea93530bf42e889a8941b047c097855a8c2708ec30947f98eea1b9c227878f0ed10f262ba87f881672bdc05983c88e332bdc0598a0c846b08d438c482f846a20ba307c2350c1d0d160598af706890ebe05983ae860702cc181401d95ee0072405caf71015002e57b800b160a2c6a17ecb4505f917465a285d096cf08d460c4b0395ee2c0a580caf716012d9611a8c1a96c71e041e8849296c31e0449d4b5f8cae231449586bc96bb0f7c35b45d3865622ea20cc5d30832131224ec44d0cbe12725adc23909b12d6627c87f512bd25e62e48978805700e40154b5388a202c42f74b4f8fee13cc3e34b4d8d3622d2552c4e911a11b6e35f86db074925c64328aa491ef21bc32487c2909b214c4b8884c871722c43c988f685770aec1c54aff831a2bfa5a5c6490eb5042e0858105820a1f72554c6ef15511e6e3cd8be4968b34344438d0e9687136424d4af991b6187c2f9449b892e249424d41e9842607a226cc78309b2168a57bcaf70b022be25a0c31d061d2cf633a841a961b331c61e8cb718a62c32539ca6919751a1e343868905cd1b9645d87f30f851b8637086e48e4711643448a7287df1c8c1f74b399042195c34483e10d79250e45d87f312852cde32b86bc91d309a4474826a966b08a413f87e4966722dc0d480b1030928860d481950132063a50fc24705021f921dbc80f06210c061db80b3943e288418080b311612cc63c986c2965f2a445f84b2d85be2c9e0438260964b160c2c282e692d319441d44713917217644b48712876f0edc18184bf14951d6e45c877308b9119e34284668e9b1d343ad84a896470c7418842d18c1a177440d402385a2008a4afc7e712be1fa247ac62711e92c86459803502652c7e045844691c70f8422c88e286fb07741be8a308bdb22dc2fc85ec9633199435e4b13916e161c2f64b0f874a2cec5a84b0984622c22069c0d3092d2c363008ca4922309844888262961726c43004b098872075c133807f05d1212e3ba884a93c3278445c4ab38efe2aca4dfc3e5009e1af2425c4170e350e9642583a48dcb212c37243b190960ec2412c84b10490e264258388868b212c1a249af889e1de43b6425d865e26fa02cc26704ca0b0433286c080af016402b813883a3097412c81d1135d2bfe3c9866e870f0d841c34afd8c4e140c21185ba934722c40448a868c2f13f430b40378df6268a014c029006e098257dc293045a0a3a579c40d07b623124b6c96d0ed1178e3c985e2887b1bbc21e49a5889a) (ReplayFast.packedGroup 6 0xb5416b8a851796189c12688b7151e24fc20b82b1051e09445db88e909b6090410d860d16dd09363c983e3049a199a144c8b1089e105c436896f061e203c35886af131e28dc14481c70376247c2b8860b0f2a2ab42f887c30b32227c45642838ee6208c1a3868b116a289c5c588b1050624343b9868b116a1cdc2c688b710460b143b9868b116a105c39b858d10da22dc0fc81f50746206c3068b6b17ea2b643b1849307961a8c1188371120e1e1c2b2884310962d0a162c2c5116a1cdc20b8a270b1a100c3fc823106e2241c3c342c595b208c41b8876b05c90a0e44d87fb0ec61da416282830a0615f4301860b0b621e9441d87e8868f1dcc1a388b3116e1dcc411896f141619d416a82d70cfe228c5fe88b510da163439b841715ee2b641ce8769058a0b043c9823111622f545e4858107460d3c01c87cb120e099c281894b137e022c47f89d315690d1e45a838f0cfe2fec2c688230cea0b5448c82d7068e08c439b841297f722c422787930ed12dbe5b782de976f21fc5fd4bb3916e0bb45b583a3176d2c7e3ea8a4095932bdc2014a7f91622a2c1f181e507f9174e58f82e68af722d420b886d0ff2097c21682e70af622ba2bec8b5082e1dcc5b5849309360f2c0e388b510da140c4a884ef09d20bac1738657119215f457885af0ba529961ba8a648ff722d420b886d0d16116422a88ad080607d457b47f9916a21b4397878d0cb61b041fe83e909de0b444a8472b88da29fa201c41710da1dcc324845908aa0b9c274857b0626168423d868d0d590d1e20b8a27116e1dcc324872b068e29445e587f9100a20241e588b10d5a20fc0a38bc90932116420144138a060d4443f890715e1100e4428503085a2bc4173871d0b7a16ec3148986871f105c513886d0ee61924187880f0d62263c33f86a7027a1abc51b828904f6071c0dd8403082e21b445b86e70ec61da424b82c505a2182c1c78aad0ff5100e458844f0c6a104c3b482c50c162ab43e185f1115a166420147fb915a1f0a373c8b708da115423d88ad099e2acc28187c30ff616043ea8bb2868f1924436898f0d62105c3b9872f146e097c34183cb068e133c22a8498899f0b9c45684e9099d19c6187880f144e1dcc324867f0bca04f4338841710da1b9c12f847b09de2542338cbff06e2163411886490ee619fc35884170e6e289c43689070f0e15945e08a37039206ec3388ac912f92ffe4588b8b889e2e2a5fec46d107e29fe53f876897f72bf450f82ea977f1e4c20648eb8cc61e3427f88ea87db0fb45df464191b619041734bf989f22bc2475caf505cd19061f0861906a5138e238846f11d622b43208a5089bb138c26e4bf790c62b6a1e4c57915662544195894b147a1b444c387bb07912f5645b883f103626040c2860d0366252c2498951175e13a4173811b17a92bde45988b7063a11b4227845908aa22c4173894b09d215ec28089510b4218344bc85d708ea06e41ed83a30366156c01c8af697eb105c236845908aa175c306857f06460b9c44c44a389de128a5f7c50313950fae0fb80b5016e18ac4b743b5876a0faa50ec503164d252e4a58a1c97d7277c4ee4be98af615f43434be785ce18342bd83128dd322dc2c385f90dd12f8e41f87b6900720fc401442f91621e3c217441989de106433c455d8aba0baa49bc5c3126e25325f0c3c505cd2f7e3c083c514c52e1645a85830bf22e121d9c5f907652f760ca880297a70c0c1d04b7f97e21e766038aec834f069c45b43ab8af2269217ecca7196e333434885fd05fa0eac2e8867b199232843ce4b65846203241334b0189fe2c025b0c7a515b52d5e3c6847c964f22143318af09607099c13488870cca2bc2580c89911d524c66218c56904b23ac5e9415b95c2056c571475b88de2f4a38bc7730eb624c438b4591964e2b820e8cae116f22b8a011c8b905460742008c16d0022008a273c0ff0b22139a0ccc82503310e261c48198873f20941cf43bd87120e7a17ec2fd07790ed617e83b4905f2d944174aed96ca30b21c6c38d1605027604e8b0287632d5c1d849bb95da2c020eac1d5116101e645a87cd020601e44dd88b893db02644f645d58a66175202cc8e100b117be2f788b68c87190c45c4b5196a222e252eca5d117128862368b7e91c7059c51046858d0a238a47bc80f11ed1c2638488ba937b14a44de45e5863a203c2f2852a950b043c542478781e21e1a4ffc6f113fd157e205855e8b1b2d8445c42d18b020b42264c58d0f5214042644711852e1c425ebc18d07f92f561f0835297a71dcc50249ed832a1eda189c3131169276e5a383a49283221430c894092bf18643f5c5790be516f6280857b0b7910be458842f110a276c25789ed1142257c3f584fb0cb2197a5e7c45508b20b9a5e6c4270e512f2e5ac825f144d2f2645b81a902ce06125e2cbc5116d2f1e6298a970c0229a46528cbb196e332c66389a98d2219ec4d44bc582ce2cca5e1c885085e189c4a0c5030b750106020813287e325041f8415382a62c025b3cc0516cd2f0645a84ef0be2084c2d0413790f604da5dfc74f167522a60dd871a8def22d411c86f703ce22a22a3c73704d6151c1324a5f87fa2a2a48ac3d709611cde5b08915144d03ce53080f314bd190e32187370eb52ece555818481cf04d451e8bb2805702b401540db9162022406d83e504c2)) (q (ReplayFast.packedGroup 6 0x27bc31c82e708260f943308347033a09f203dc67f1602026c03d889b10da1dcc32488eb0f1a103c3da83990e360f6c126407b89ea22c430f8a8b0f260f8c365818d118a1db42b584ef00f6177c2f386788137226c33f84ff119e10dc46d82e711d60f541f083e906ea08fc56f81df116206cc04d82b301b513d611b829711ae0c2c1ba8237052e0acc46b8a65120a13d22b5c8b10c3e1e4c57f44f584960d7226ec7b50825121604d88de883322d400d82410ee622cc33f889b01aa13fc44b8b9887d30ff459c82ea86e7025c1b9816b0c550dce16b82d5012e02540e9424585ae19d41ba862b0476021c12288e10cca190c521841305d6236c1ea4347826604d42798b79119608763eb855a843721b43b98649043608742748030843b106c4078708833f2a7c5f840cf803609043b9882311662464197867f116a21b406780d5033e161c2c6821d052e08fc15988d714ca24141258372843b22c4234861f15160f8c3c9876d0d8a1b2c0c6866f112a223c17585df0831067e45987730482006c33f80d5019e22d423e82c10f2622c40cf823114ca09dc513419f8b1a22d206ac8b7032a238c26d8ab70e55033e19788b30482006c06a88230f1a19fc3248773116a21b42a380cf0a5903de20b85f903cd035645b819509b62adc2368ae6819f19fc32488970c0e1d6c46d88250b2a1ebc27a84dc8037208c45a801b019e03dc45a80cf0af21864436877310460cbc33f819f1046192445a886d019e18642bc832f01aa0dc400d823f0cfe0874513870d04ee22bc4838347116a15e443685f90f090d1e1f486bd07b60d1c175421d8b1a22d20cfc8b108d20f8c3c98a8b031a2a4c3b683fd0bbe275207bc4ff01ee208c0cf823f0c921dcc436850309fe0acc44d8641043a233a07bc8b101ee11ec44c82e6833f140c44289410e4e2bc20b8c19f070d035633f87730f1a15ec27b85c9126d033e00d88b510da09043b98649104622cc45b8a33032a06cc5d485810a0603542428503116e2ea40b7816d100228cc0d9886d0ee619242cc81710cfe08fc0674485916212140b7816d1002057c2c644858cfe0f8c3c98a8b0ab62854579894d0ada15ac43b88830fb22df440484c480370a2400d421d881e1ed438d808b04ee2c0a10dc41b101e0c744c78a3683a70b5c315823b14d5006e2428503116a09043b98649104622cc45b8195043a19fc50e889b0462006c4118a1d046222cc45b81950a0621b43248099103627242c081b303a624342d741d381aa086a00dc8b10c4e240c1f1879313fe2bbc0e9855b0ed2117c3d488a708da252c1d48b7916fa203c00d821a843b163445a421b83661604281887f0a2627041aa8af10116253c57940d5882a172c10d40cf836605bc2c0809910da192410e834f0c5600d43e580d5019e1cdc133421d861e25bc407898f027a1abc311868d082a086e45485c2803708c448688b3116e065420d82d505ae19445d58187069e00d43e5801b145e087410d8b9e8b5f22dc0ca80970132206c0c3816f02da0b543094599916e065404b80991036061c0b7816d05aa184a246c08b1221121624288970f611216197867f116a09043b988231166121418385990b5e22cc45b81950cfe22d443687730c92206c04c816f02da272412181b302e208c424645af9162189c31a8a8b0f261a343b4846d0752160441d89008b33163445a448d86e216044598195116a21b43248737082e1dac0ed83a3164213cc2d089510d1a123435641718cfe1dcc3c681710af714b42a3c72f12c114b61fe865507b6256a242c48512320c3a242c8b3116a0c7448c867088f7186429483dd06a50a0e46d8988850322543ca87b884831dcc120845b116a298c1e58a2717be17e420b886d0506208c2bc8ab30b46091c14083470a061f9c3f188ad0b5e1ed2209c8ad14860b9a1a3ca270e5a09ec123858d046e17e439b845b10460cbc1b8867f0a5a01643a8808b12be1ed43c388da858b228445687e88513218c5b04283848219fc44b8a4684a3203c18e86b0849f1e9c5c9424d84be1c7438f8bf88483208c45988b7050619fc45a8a27048222d420b8a2710da22dc3b98823065e09341008203050e0a341d18bf50bae061430681b316d6124c24d83cb038e29fc45a858d046e105c39b8a2710da22dc2bd89510ffa13a41b889070f0e174a126c32f123222d42c68237082e289c3b986491046282c187880f0bca1ac409e86af04f6093445a841710da11ec2bf8ab2849b093445a858d046e105c39b8a2710da22dc346857b06e221d4159890704ce093c045835d119216043c3897d0b410936458879307c623bc332824d116a21b412f865b0aca2f02126c3710c4e151a120c2410402080c14683a311362fd42eb860d0af9090645a858d046e105c39b8a2710da19fc45987730c92208c12088b50b1a08dc20b8737144e21b433f88b3116e1dcc32488230162140c12688b3116a105c513886d0cfe1dcc324882308b21154456825105aa226c564425188b2115445688b5082e21b44b7830f101e2a14353813d10961f0c24286e6849b093433a82d505ae226c50e894b17aa16041a783a310ea0acc55a890704ce1bfc1498af1019e2da439a8a76849b22dc4b7830f101e1ac44c78a37038e072420f8497115a133c30682d10f862c7c45542419162113c49f82890cea) (q (ReplayFast.packedGroup 6 0x184e2c38a4e8c0713c4468405780ae10e2204c3ff05ce00cc20445f18dde1ec2011c14f0045179e45c86ef13c117864028809130d04e627984f10271177e43285d48507161c17387ff09d20a0a2eac6fb147d146e30e84348707146c36b8382892718340ca8492809722dc32885d48093012c024826683db0b7c0f680508bb72c4459587248bab22dc0ca81888033006400b807f0872099a2e9c8211439171645a8605170108be20b8775092d076e11781db0ed516be4588627089e16661f189468a6f0f3c40685368b0b1614259457d86320c422bdc6cb1539127608683cb093915ce3cb84250e5108d65e8823488431084259456d91721bc4467456b8cba22aa2b0c26705821ada2a3c87f0846171229ac96d140514ae18e89fc895f12bc45d451b930e1b641c14515806226ba1b7c3ff15a90ad615a836f0f3d13ee30d87ea89eb1454427410391f2040a144c6ef051103e607c82c689c721ec0a644dd834625da257c86d095d064e0c9818e887b161c44b843c895f22ec4068ac6892b0dec15d4485806228da23eccd30d21117e1b688c6872b1fbc3f8839488bb21b426743ad863a0eb222bc2b1051d0fb65838b1107da22d221bc7b3133d10ae4298973109d107e59d83b08833172c2d4440f91b60352201ca9116fd0fa61e584b909290f2622b8bde871f279425743738f5214043f442d18f020b420f3c67f0af2079a1a3c8971551055610181548667301c41743218cca1ada183cb9b1165078e2dc81e30b810c1604c89c883731bbc0dc42e9916e05bc054818485a32dac071423597ca1b3411a429b8c56106a13ec3a902da05bc120425190fe140c2898a130ac2078e0db81e2849f1b3c368424d83ee2e22125c781078a14aa122c1b315720612120c24312dd086e5888a8283e7195c3f641e38fd2272c0f182ea837306e445d88b50afe28620f5c991128d077e04c872a8393108c2e1401b803622ea0aac20102a906ee100828d0746063a0dcc01b117503de07b88b4836b15cc2ad419d9162187c33f88b108d21e4c54583e317ad02ae11f80aa82ab22dc1d18ba882970b9c2748678828b10a425440f581ea298208cc79712c9036e2fc832a81ab0f8456640cf8cca198c56940ab85662992050c15505d102564d08a3708b901ee10080ab1001006e324882311661dcc00d83390cfe226c03d81450cea0c2c05080d5012a22d44368a85019e208c19c830b012a19244368675150a036c11f83750ee613d404482b303be190c13340cf916211a43c9819d0eda10540dc8a9b164a179c2f081bb0231028618582d705aa19d419c867f06621dcc3248823116602844a580cf11aa22d44368a85039215e40ef81e71161033e14480ce828b01ec33f8773116622d4436814501aa1e9456d4145916a01ec00d8145067222cc411864910da0a240a5411982320cca06dc67f0ee61e343318547064102563b9867f01aa0b5c16a864916ae11f4160879306ea22c445a81b513720254436862b047605ac53280db104e01120f3c7930c36229c0ce41df847e0b5416b88d50cfe0acc4dc88d7171227d43158711086e021419d82eb07fa1f34356834f023e2c6428d41c99466061c0a489ee837321b433f87730c9210dc20a854709ea2a6c45881c7037607242348793095e168c2ed876c833b0ff446283d90819052e33f88b71466265c5d4816d02de06cc45885811002229c3c9830f15e6203c4c74145803601ec14480cf8cfe1dcc45988b7132e065445887930296117a050c67f0f1a198c4428b270d8213ec36583fd04be2f3204dc09917b901ee45a8a2710da01ec00d83310ee61924411809b0cea0b5416b8a851296028422d876714c6071c5a240a19296105c436889b0ee622dc54780a1082e21b433f8ac88143077c2c08ab50c1a27340dc81b311621e4c4ee409b916a105c436807b00360cc444d867f0ee6208c459809b080602842fc857914c628940f3895107960bac0ce81ea8143226c33f809b080621b432488b7028a05b40b78801061e033c20f80a083bf2e3c2eb88b10c1a197c24d419d8f76252a0a2c41710da1dcc3248b8f116227fc0678201051a2ecc5f385d6819f0c3c4078251099d029640287ef0f85026e0fb8b4080f7006c33f833111661dcc3248823116a21b420b8a2700f6116c23e87b10bf21d9c5318b630f121e4444781c704660f2c05083c880f7006c19888b5082e21b43b9867f171622c444d8823116e01ec33a82d505ae252c5dc883f0c1a2ecc5d7809a80f722cc00d87730cfe22d45138b8b1162226c0528145116e105c436867f06621dcc3248823060e1fec2be860d05a22ee409a85d503ea01ea052cb41071d0286436880f063a263c0f5409b92fa254203dc68d0e69006e3b988231166090400d80cf116a21b420c8ab700f622d445982410036106455b84ff121a026c14b8237090a22c405088b108d213fc3b9878f085600c444b876c81430dd4158815f13ea0294050862b0c26161c0b4841b06ba1e9444b8a5b049623dc29a88e10faa022c26e409b921a0cd419388b5019e22cc120801b08322adc27f886d0ee619244118717119e24ec21b80310676026c3b98ab709fe233c018886d1046093c27188db05ce0f540f987a516b1026e1ba823f0562086c33a82d505ae0c1454288d5051e0a6c1b988b108d2187c12282ed006a) (ReplayFast.packedGroup 6 0x51c1754023804604d227ec97509f907860fc81e0836f17040db85b88423084435285510cd91b0e3d28970891722cc1e7848a878f039401883c6856b06ac19a82b48d5f02bc4964699914e23ec1bc8b5e83cf079c30d88fa8d1f02bc186468582ce086e45a8b07043519c63c9867f135d11d60d9861908e9189640788230629188644385030b75165e407841a88f3165c4ab87bb08f21e0a273c4e705cd180e58e874f0db5075e1b8823103ad166e118884e8b3315ac4e24597916a117c31f864505ce0bac27483cb0e262542238c80d08e11656002887a857f0afc3cf457392ae1ab22b8c329066e231a23cc47708f21ab22b5c8b5082228922a9c8ad1175147e365840c837706b411882b3037627d2280c8f1045a286445c44d583fa1242238c60311750efe0d981ad11c9047637d811d0ef2116456c42198c0210c462941c38f4a22ea08ec68510421e343448663023a1b0c35b86cb03fa070c26a810f0622203c39688b48387208408e86fb0f1a1a241df877908e22244446875f116e086415980b10cc61adc0fe86c30d8a1b2c08d887d05d6070c213872889ab198c43e88ef09f22bc445d41c3838e1cbc0e188b909320f4e11689f48433198c35b81fd0d861b1436586c90d8e21f445883d3021e0864188880f0e5a22d21e9c2eb0ae610940e383d284331adc19c88ef09f208642cb855288e31bec3c687790d1211643b643bf88e213541df88970df611c450386890cc61e3434c811710421b0a26ac0f101ca236a1e3c525078d133e5c280e28997221c1b88af0896707fc50b449f86620b2418a449d9172116c3ba85f9082e1cdc3b3443b87c6208421d4391903a1e641c8449788160b9a22fc7110d5d10761b2845e880f101c20e84b281671c6405988b288df22c4227878f0ae1103e23782d706b20b5424b86ef0cea267c20786ef1176225c5cc84ff1169125e4b488b688df22cc25788b4881f1bbc20744378f9a140430d868e881f0b5c16a88d511760d6433a840f11660ea444b886314b1103e25788b4876718342fc85d6875b0acc57d438d871a2b8404e833d157a2aec47e8ae28757133c45d41bb840606ea1ccc92713ad0dbe074836e8703041c24e436b8dde2fda17dc7a70ad50bde3d3867081ab14a406a42a5876622da145c1f1075905c615281708503189414040a5814a22ea143c98f1175077e05381de850b186c1d54177969622e2069c6f5086d02ee0ff80968023003c008407d916e059c5b8407b8e0a254a03cc7a1116101d651e87c680431a2c0bb889700421e4c30f80650b2a149c4d288b480cb225c4de875a804305dc44b820304021e144ce81fd050e0a2c146868b116202240d48929150e00841f28065104201f423f86650cba02ec458820304021e144ce80750c1a132c5f1407585160a1c0fe88b110421e14044892907ca01f423f865d00ca1b2c0bb82030402267414688b50b0e034c238846f0e8e1d6417382f1100201ec4138079067601d42cd86f681a705dc45a87851162225c1018201133a27b4459851f12bd02ee3bc845b0eda22f437d8705117223a4207843900660bdc17883fd00f6133419d88b50bf2126a03ec0650f0a0a1c4588089051a06a40108a8702ee225c142828b0f1a1e443a587530176132c306807d032a22cc45a851f12bd01f6265860d112e01f205dc7530e7e1e4403286cb0d921b143638785051a0a1c4588089150e05dc1018201133a0a2c03d833b0f6e183405d849709aa22d42c3849f168501f636586c90d8a1b1c04488b50b0e01f419d8411082e0ff445c82f70872099c5328259110e21bc429407d916a126c5a184d5093d01961cc828d11621e141018201133a1edc3068287011224a41f28a8702ee07f4145868b032a065c45a85870ef201f40ca845b0ef222d40cb860d112e0bc4069852900661db43c6879100ca199435e882081a7116c44b895e80fb200403d82ef06762dac03e8323117501f622d860d0b0e225c03e85f30c421de401982e70eda1e340328665149a22ea03ec45b0ef2225c29388db00661db43c6879100ca199452688ba80cb116c2c380650c1a225c2cc88e9110e0dd41bd836b070201f442988c707fe217443082fb0816034a1ccc1771166225c22d85fe847b1ffc0f487c682ef1e140fe820304020a1c145828d0d160e6438483e30f262854332865d0f0e06cc11e81770f0d08f611e826105e227cc46c4709851a080c10087850e1222c23c3c99d03090e663c68119073222c41f2808912451e1637488b485eb127c17a477f82f61032250c4a109351d6e01989ae8b330984569808b1162187c2cc4021916202240104421846615c2202c40508411cde5c38b5a8e5b22ec3d2886512391cae45a84f10aca181456847258d161b9a38fc8b10cbe0bac21283d28e37161c43288548e2f22d443289de8e1b1c3445a471388f21aa2388c9250d551c36208877e8e1306a44ce8184860f22cc18e83068be322dc1d1883f130107360e682de84f7225c2f84247848e09ec35c46ff8d162e2a378c9870af22292373c80f061d1b6616082b30ec91b5e45b844d0bd91b4633f8a5e8d9f0b5416b835917551a8e05784908ce318fc528466188ce196e21f82e68c871de449f42658cca198c13240ed8afe21fc20040df916203b415780de8c73208457846238aae1c4a30ec2fb0191))))) (q (q (q (ReplayFast.packedGroup 6 0x72a095caa5117504a6331882115e900763d28612802b065c18f8386802720a4415879b17e1003e1b88b08801b22d40068a490606054c1f688b1074a187c25f800f06b22af44598013159e0e8400e8ae115c62654226857502b607440b580150a4e14f429c81290a4e14a4458861f025617a40b781670a4e14a4458861f0b0202bc3738779117617042a987a70852157c0a282810b8620dc3c585fb130d04ae11083fd028a19f45444129874a2654458861f15c611340ad8201033a22ec20d880f0b0217b40b585f9111e22543bc81290e9a10a4018412995c20744094812b13a219141cc84890ef500560b583a51162113430f82cd074a160445882a502de1134571816b0c3e056c007842903d61e4c1d3848707021a2c00a85990e510e0630f85310cde0e5c50042cd844212a20cec19d074908863c988b083d71a3c41182cc82d70f8c458415b916216042e589e3084614ec2a082a502ce170a009c00d14920c0c0a9835900260034524830302a60fb425f835911620e94234861f03d6108c3c983e3071619fc2fc8483137a056c411890b0da219742708144801b22d4459800d14960c0c0a98359040205ac45d421b8ef2116c44b802f005a2a8a100c0150c0505ae1ac800d14960c0c0a983a50cfe140c06a821b0dce08040b5421b8ef20e942fc85810ad6117c365416b8ef2116c44b802f005a0a0a0b4cb070bb5056e1d288bb08e619fc2fc85810ad6117c37b4013801e12cc3d08013043500361ac858102b60d642c0800d00260bbc0b7816b043622d445b82a502a61b5c110879308fd056e0ad816902da003c45a88b7054a054c36b84530836203c45d86c70ef2223c44a88b50bf2088422f855f08161d541c04453916a1e4c23f444784622a342c642218602149c45a85f908361b1c44a888f101e22ec22f87790062114c1c0415b916a16043cc862706b22af419e88b3114e08840ad844d0bf2225c27d4221874a054c3268acf15ae2bac0e884470d0a0904110423b85be08ec5ca44479042240a0adc5810f3212d445983590a521e64347841b121a0cd43d082bd064e203c18d8acf02b62e8c16f800111b610a42058446896b1e4c23fc3e3089a189c23f865d0cae236c21485630969056e45d85810c4e229c47a8abd1166054c1d083ed003a2b84571815b03a217ac2e0807f115a15b4214862116c91e8619c868e88ff0f8c410847e8f33059c37488b48f230c041d044e18b021382394c3e30c4e239c3374453946a102c244845311b50e062b5830314960e04195872905d51dee1c1832a88bf21944ea42218cfe0f8c08a86c50da22cc420d8221101e117a301c31d061d00560fa81f90435003e00780150435080e2e4868d0c0508061008203043517be22d85ee8def0ff43bc8315101e1aa445d83cb1389153622d85ec8a7b153429e8acf15c62e5a2ccc8b50bf226544d386250b3222ea365c3fd0c072db44e245c1917619143f986028af715ec36583cb0b811a162a6853d159e2b8c23243a5916e2d2434283a484370e8c10d89da81e703cc5d086b28437222410d44138cca104a232cad715d505164588465028a0b9a1d8cb5507621a145a346038dee22ea1f6c8b5160e0fb41d2860302ce2d1a12bc8b90192095a3a9c02111ad1c9643287a50ea5069e0b381a6870b231c1c287f6834306840d588c68e17178c525464f8b02163c0c5455d90462c8a29fcb29167d13ae27b84ea8a232f943668ba686ff22c4313837e89f3225c538443b815a02a455342cb937a00ca124c0e5116a17e4592840b09de1e0a0e5c53f0c9e13e416585110ef6208c27c853f0c9e0b2c38585110ef60cc446d80b108d622c430f83e3031a0e9c21d87910aba19bc11082490e4a072c45d87af0cd9072e3e481cb0cd91dee3bd830c8f23236c05888b10596187c54a89670ef72a04178866c8a2314fc0588511085222c227cc53f016210ec45d846b10fe195c3d288b10c3e27c43bd84b70cbe228427c86328ef722c430f83e3074d193e29f80b1116211ac21d877b1176187c1f1864f0e2e199a3bdc58711690286138877b01411e1e156826f11d11e16051809f0e8e18ac42a476d91e208c44264747941e22ea267c68b03e2285221dc4cf08d622ec3a3843a81b722d42c380da8e8f19d441085030e8d1d8632f86f48d3721fc34d475b867207c4591473783e22c8a267c0b10a7d10ee30c87370cfe1de445d8a4d112e11ac3b2876d01621c1445888db0876019224ec8b9116a133c24e47378e6e11ac44b867f0ef21d9239bc9830e6d1d4e443837510a91d1e458887f0c36147c3f6413389e604ca39bc53f016222c439b89670d16285239bc46b117602c4458861b0a3e1e9443f87e48a3f1fcc28f46598e5a12dc37a451f8fea27721ecc3d90a3d054644b88bb0f4a21f437d8613116904d632c8a1f166a0d0201ec03d02a204d237ac5f90de909fe13f845e8e5f1de456c47298706191422f4719824a1b02389cbe109311c463d288c08e170cbc385410d8226043448e880f08351c2e0fe830c8e1317e42b54679916a161c33c46f78f8625143e44069901e247200fc069003e0b7a2c2c8b511721bbc433849c894317e444b87050816161425087608deb104424d46db90460c52364c82306191b1e0f8870a8abb2b7c2ae466d85ce280406a45c192ae1aa22a8c18d074e) (ReplayFast.packedGroup 6 0x1740bc410b85a6042a2f6c3fd166e0baa1a2cbe50d9a0d122b0cbe5033e17b2040c08104ea2382132c2650ac117ee20686bd05822eb2269c4d30599166e478859a8bdf2f6c5f68a38804722e4459803f0045041e08081070a8517b6366879c88571bbc21545eb90fe149a2eec30d076e19d42e045b993fe226417344c98992150224cc3db13890fbe45c8c2108620fba1d8c777093105a61f68169076116b6118843911c107262e581c88b57155c12b45a9803e21ca2ccc1cb10e50d9e1b3835c84db0bac13688c2800f17d430885c7000d127e407849e8b2318ac400888a8b0722ec3d482ca8afb19143e7454b8b0e15542fc845b112e152c2f9457592961704407891a8ad722ec175886515090e9e1d38c28822b041c08a45698b822d0c208891c8ac7044c3b045538c4a195225ac97909691506019886516c114fe2c388970bbd12d62d482ea8967116c44b848e88bb22ec324845c82472f64259411f8246047c29744b3896612d229ec62511890a4e0fb829310e914ee164862e899b133437a453789e214da29cc675168114ce27787c68a5b090c5a045278f4a1c6a291c5d119a619ea28cc5ab0a31015e01480568a3316b44bc865715e1141e083810f022b045421d4133916a21b4195853302661682270c67d09c1123e37d848e8a031bbc42c40d994aa036227ec33906190fd65ec83f489831c2445a426384c6244c13440dd916206b406e40278676009c1d984c0891f1de424744fb97b61c0227ac8b50e1a18342fc8bb8881306dc50840ff8e1a2dda07ecb7b0e1903c6078863f117503c607880fd01fe1022272c87f0a310dee43f83e881df02cc38780ef0b210afe1bd82be89c7168c3c189350935138631f860689b71e045a841538602054c55e44b58f3a12d43cd8bec847f0dd411f826689a3149c30b430186022bac4dd86f30f2104ce3068132897f22ec322894280b70c1c02d8a56891703943438b5c89031814245440785821e34007439b80a60e6a127c24f12f10b863c6840685bb18642dc42db8dce0b841db42d98662138a167c89305b60b6416782dd09020072181c30315d626ec3798bd282a3202c0a8438987720fb4408836f0711080e2e58202896b30245764013953e004a259ca9f17e51286548801287eb2a445f9438d871a2c52005c38d0015027604e8b1487db027458b43b9813a002a059c0b30d7d0c0618083b887330c041fa430386060ee2012c025073105ae474816a8743160c1d040a1931a0fb2048c0910141118623084a089632a3c5fe44698c5611a221ec43d1171056e227815a82bf07f40af424981fa0922231c5ef116d01062318040834f069c45b445f845a117a15fc1b1057d126643585fa88e308fc28043c788e222ea182c0e9078d0a8618288b681a306cc04580d109610056150801481ab1a0406a42f78d061be417b448f8cfe2812243c7a501d90eb60fb83ac82a320440a84483832a136a1c4cb55071105460a8838888ff0c0c1fa446b859227621b7cb1d0e9e14fa07dc57901f6148c272836e88d319d434d88ba88cf0ff42b986ca84ab1aac354855704a91196410864088bf0a5c3a94105820a10e222bc4c502f61b02229c0bb047510f64368b8c86d719d41b5443b917621943d2872d05d6255c54244298e321ada203c67f0a590bee2bc861b114d01fe33f870305f50126458807f009203821fdc46d08b606121f6c2e709ca13f21f4c5030c710f56164835c874f2e745b3879b0e0d08ee15e823a874b059c37488b48743149c4d241ed85be00e40f643998676009c19183b311690e5e34581fd07030ff4206882107b623121a3c793091d0c9e00f8456863f116c53142ef887a25cc1a3421d8fa60872166c9e709310b2e45d84e911950ade15b80b1046e0a3a152c1f714150a1645a86050ced08860f8849084230c9c2be419d9172067400d42018ca207ae16f80af006a01420dec3d707f506762ab84d082b7189c0ad41818a0e2e2a0b5c2690ed6022c44385b882b70f8c3c988e682a72b3c2b4846482a3176c5aa4145834a2ed2092c325065a231a05ac1f70dfd00b63bc802c80831c14203401f90fe05f40c0864f11761e9400f81cb0c3222d444b85f90c261d2410d403d82020f2c10886a5024a156a00fc8b5003e106c40780b11162029c2358779127e1962014c03d1165007e0e5802910fe22ec00f88230a061ad4578401f803e02d423580a911620bbc44b8779005e236c14288b4803f225c0a286650cea00a445d8151101e0c44345801f05e2015416b804110ca22d20a8c151112e19d445d80ad0c5621fc38d88b482a322c40ad8151028a028c3158747112e11ac33288bb149a054c2c388b482b7056c2fc88b482b71de423583e90cb222d2020c8bb149a05f4235815b0a520f540208779078a21fc42a87e50bba06f44504041813222c423380410ca5056e01984f482a710ac3828af882a3225c33a85dd10fe1e120a2c145110e19d41a888bb112e1c6c45a4145917605440e5814505820a2445c8a55122105160e58793116100a644b814511761e940a881dd02a6056c0fe8a4511e206740a2815302b600a4178816a8053051445d815103960b043d281dd02b602bc014888706e21c6c45a419d9162294c4438371169905ae0fe82cb1489056e197830c82a70cbc0a2868b0619051621d88b10f26)) (q (ReplayFast.packedGroup 6 0x22e2038c0e9091501be30f83a080db02fc04840418b160102034c9b31325014e5e8843c80931de4365402789d21682012c775063d001e1e584d2800b17e422d8007000a161c45d8897113a1c1438188db01aa0a0c2a785f280471ae41238b90800b001445c8587000e0bbc2078587000a22e445d88670dde116c2fc85e7082e1dd41178647170e135c0e382eb09de167a002c8bb000a001c33a8865112e03ec1e18a58800b001444b85eb1175001600388bb06ae0d2c45986e9000a06541b58025063a008a012c5870dd2001c16a82d70ca20d64439809b1162186c4e088bb10ca2d8438282fb10fe06540c7854b06ae0d2c22d8675076200940f5807106d201cc21b810301be022c068854100621e543c583c10de2051c4028254804b1e4c33f840d0d8a0ff42a888e305f50016012800511762194012845b01d6161c30d89c105f6001c45d88650cea037432187790e5a22841db87c70d1613a42a083c508cd009600388bb10ca2d8438285f9112e1ba42a5835905aa0b5c1ab83511166116c2c38675116206b441f880309ea277c013831d03da013416f81d30a36021419d802501b62b4434384f300921dc43be873d130e01b436a840c804f037402940058dd2116c2fc837502ce001c45d854b05ae19d43bc84470c862334432810f114201a43e384ef05d6001407088b30dd20ce400f8081062221ec0578a3d00de0f4401340e18f2619fc070840c81d7001c33a854b1166116c45d88cd0c86228448e875b0d3e1a545df40e19176228429983fc81bf22ec450891d0f8e01a44ab81390b2a15aa036c32b0b9a171c559824f089a252a024c8b11166124c36c83d1009201b409b40dd8ef222ec33a830b0aea19fc2bd82ea80a71de445d80530cfe15ec41085ec80a71de416a82d7116220fc0d6867501ba0e6c029808508d202bc4e783b709a609b2003c8bb0a96001c264845b060902362bb877e80f3203c18a40758b0e17e410d406791721bbc2c6402990fe1a64312872c800f1ba4459845b0cfe00a403a828b0f26001c03386e902ca058c12040678b3201e2003c029116601d433f889705161e4c374845b117621942c381cb0f4a0a2445c85eb0a96103430d89c1063a1b6c35b86570aa20eb43b2887f1266051c0b08007009a1b5417d86090eda0e442fc877d122e1d0429d8b41095a18cc19d81f50cf214141d184f314da019a03ac8970b0e00a4459845b1176023436187050e0601d421985f515f101e61ec80570cb2045429e407580ea1ba403c816502c61e82046c0750cfe1ba42a5816700f21e4c20683d90b321b1402b843a80f301d4374845b0b52165c321865880eb161c33f82fb10fe079c18a80750b0e21fc0f386e91176116c18a8319061a19fc03c854b10fe0b6445d88970bd61ba40b7816d0f4101e644b828911721db42f5854b05f604544328b610c361e9400f8597021a1cb43218195013605c40af818f035e068c06480790e7a12a45168551011604b447086ab069216aa03cc8b9035e068c0648765027a0b042ab825706920d7c4fb8b6503260a7c10680f901a101d640785630e59019e3ee852c805322cc37488b100ea019c014809910e605940b1852c805322ec44b85eb0dd222cc03a806705160c7436d88b1011222ec2c388970e4a19fc22d854b02ce29bc132835d011a01e404481ad016205f427c8029117101e63db81450b0a065c137857108e5019e45d8587112e1c94458867f0dd2116c0a788e30d860bbc47888b908be019c1608a0280cf22c40d680890132037c43982bf01c201e4133826101d62674139859300ce0c3a0a7c8b1011222ec2c388970e4a1e9443285f90ef21b642bd810f0b36099c13b8341087610445a14075912e161c45888b311761ba42f5828910fe22e43b68169063a05e40b485f911660a2c28d831d112e22ec2c38289117221fc3b6854b0f4a219433f845b07621de45a08209040a081c0f083cb170e0b344f48233029e01d20bcc19501360d34011416991760a2445c843110ca2d84381870518421ba444b85eb0a962af419e8a4b06060fb41b787a50b0e0ee440888b1116619fc253845b194230d45e8839f02f202640ca809b037605b40b7800d02d2317c3d080130ac22f643078c410a22334c4188c5713621cc454b860114d2329442d8cbd19961a442fe83b50ba219ec6638cb71962127c2e086191426140c27f890905060f044bc41799176152c33f845b0ef205e42bd81e18bf21e94432858709821c5c262856882f322ec3d288650dd2007c2cb80dd021a25640bc410f9172043c117404d809a078216cc5790f26186c1ec89330d8a103215fc337057d011e02382d887871c1444b868707850dde1bb879e8787116c2c387050e0600cc2fb85550a4a0f0a0f6c8b1073602140f6421b8c32086a262c6250bd9064e26e81928683195c362834088af25e42a344338cfe1e4c1c883b10f4a219444b85870d86149c21984c5081a0f7c01984e90f8e1fbc3e887d508ad100e5e88be50d9a100a2b1c79307b1079e411833903cd1136206881702f510f65ec85108763223c1d84171863605c2169c50314210b4645d886d0dca2284335410f9172105c3bc88bb021e10f40e388a082f3133421d410f917622e42c684170b060b4202ec78b0ede1d9202bc44d021e158a014c8b3029e00a402b88dd0872) (q (ReplayFast.packedGroup 6 0x72450840b7916a01bc05b8503117208c404388b7034e21942bf832f05920dc40ee8079062a1c5c18d8319018a114422783fb00be22c40d880c914cd03162bf87790eca1d8c4ac82c1108221244f589110b962b7205bc8650df610b451580e50ffd02ae2bf8779089e190c31a88410e5a17044998acb123d021e0378779116a17e422d8579005e257c10d88db0816066c3188b870d261cb2037c1a300de22c459988bb1172116c45a85f900de22c40d181fd034e2c4c15a801f056e051414a853f04220324055406f9176068c45a88b900de22dc15a81fd046e069c5b8821103861de45108643010e151406285de810f0ac41ba8093017a0a443c38b6513f619940ec8087016e2934547862b05e206d42088041096e1c4a049c375056222dc5b88865056a072c0f0834b05ae0b540498273151e2e945b284c30cca022c0438175149a18ac1c282ed0f8e1594274807b05cd03162c4814680df07f411b85f908b6015c30f806f0b0e2c4c4d2883d056a007c29488b30ef2084449f872d117606d4404880510ca0d4451d82b1064e00cc1488295003a0b3c0d08871018a2ef45d2840b08250786463859303c106860d08bb5118d079e2b283230891072e15a81fd046e072c2c98939118e078614a8197070d077e49f893c83970d7c1b341a3834622c428188b503fa15fc37480b10ef213541d988bb10ca1e9443f88590eb21d5c0dd81c703930f2c4ac89210ae5071e45d872d14f6208c1db41bb8b9606dc3698244834722d43138503089e190c2bf81c903fa06d445d867510fe22840d141b583fa1b9c39641af916e186423141a7890222ca0d1c933158617720cdc40b0a19064e3998218831f207c1404165894e32c45398ccb1072243c39880eb02c905f63fa895480e722e4377807281d3236c07441798cfe119a0b4c67f051a1b9c02441659352329465884a71369058e28785090809011e45b883f12fd005e00b804682a72e1c12f414f89722ec20a4c7050ce105061558140828f1e3c37d851481d3163c30c825081bf027406f40e581d2039422c873882830a4414740ef959e28d44598abd0f221c3c39d80ee827f06c404d413d8bde30a209dc8b105d61c7c21284510b4e12aa09cc781079615ec2f2868b141104de1f083be825b32943d584a7198d03be51a80ef0e1d01963c9867f00c9047e116829281df265405980ef02261aca087c593024a0c52081c7a5104222c4313887f021103ee39184e6817f19741ff80b990421392050c3db036902361cc815280ff1c8c05040778f4a00d2028c70b17a5010e45c807704ea096a01ac8670afe21fc280402987b6036a008c67f005219d400880fb116e053c459808d021e0b5416b804311761944176803500a221b403f87930b720f6445082ca80ff22dc09c8581075101c602e898680870b5416b8070805319fc07d814f008622cc45b8195034e0044046857f0ee600a408f841b14fa22ec40781b307ee229c3964029802203ec0a788b30dde22dc0ca81a70afe1dcc046879303be0f645578028808722dc02188b280e3058c45b404b8f26113c5f540118cfe0042021c04b060e29f40a084728023004433a88b9046203ec45b814f11660654046810f05920b5416b8cb1117632845dd865117562abc25381870b0205bc08f88a70f2601fc1ec8c5f052e055405f804302920edc1c94011917208c407d88b7029e22cc0ca897b011a069c0088071013e11b443f857f038602e409b88bb10ca04343d0811f083605c40818b1b06ba0c640d9835f09ba24cc156813d16ca022c28b40b9829e22cc07d88b70022070c038809f117208c40ca836d06ca0d541a48a7d163622ec43287a1083605c42cb831904ae032414f855704b2234405c84f3027604fc3ee407181f622dc008814f1166065408f85d6802303ec0a788b3116e06540d380111962023403880a718be1e4c1ec857f11763284253807f14fa06cc014c8a7005101fe6698c2101f62d24096814f157a22cc4bd8a4906060fb445b8195034e0dbc5aa838901f2183c45c8431011a0034025856100a620e461481470e6224c442b8bc680e303ec0a788b3116e06540d3808d0bae2abc3c98581114e0f64014401181f622dc1b88071067e077403f88bb10ca004404f86a2802322ec3d2811100222d3c1794147987a2f0c61a407f81f622dc0a788b300e2065408f85d680e3023407d88b70f260f640a788b3032a069c45d87a510ca127c48e887f0afe01fc40381470fbe1f6c03841638ca2061a0b0c793089e27720a7c0fb011a043c07884df0cc1051e43f84230082172c2de82e680a3028c0ff8050827b1e3c5604137868604da09cc5cb114e066c5574137835e0aea096c33d08fe2aec4bd8a48823f05b40b786af05aa080208ac9870b7d012e45b816f02da14b41218b23007e0b5453a81490095043e45b816711d9040e45b816d14f9023607d88b1116e06b404c83f9130205bc1ac86af116222ec07d88b7013226040d68581031218344bd88b309e2169437185c70b9a1e9443288b309e20bfc406867f0d1a040c1e6811f011a14ba081c8a10afa25e207dc4b3000903e65f286cd105903ae1f3885a81c30f9c65e400b8016204a06fc3b9102103764ea870d08f1036e4ad85fa817f0b5c2c8409b865a0dda048c33509290206302853680f7115403d407389b6) (ReplayFast.packedGroup 6 0x17c33a87af0f5a1ffc5e780310179041e61a8431130903fe07f88ba820706cc0d280c902d503fe45a809a816f22d405b403789e218144ba81bf006d03f61bd86b50205039661a83ee81bb21942fc87810dd6105c54d80f702a5001e00388b481a3203431f869c819f058c17340c78a06041c1f9861514510316377886703862142010c50310fe2fbc0108a78817b0f142bf859712b2274438b82ea800f001c45d809a816f22ec04d40a5889e271c1fd409b90ca121a049c14f1161021e08980218afe021a003c021112e001a044c75d0ea20e02010c007116a00844218847106a22ec27787c7042607a449785a0804322d401081a7117500860528007108a00840498021014a2ccc45880890231024e3bc8a2115b102260528007166622c401088b5117620ec42184d5026a197c3bc878f0ebe190c23781df094a04ea010c8b5117601740528007116e2dc441d8375046200843bc8a210bc619fc29a88b105822f240d482e91036022453280ad032e244413782730c561994049809b021d024e2818638804322d445d80a5000e2ccc0498021017a114433f88b1000e20ec42188bb1042230432f88b5108e20d405b841109c618340c581b3071502f60528007166622c445a80931176008441d88431042230432f80f10766031420886d0804302940038b3311620f8c45a805d108e20d4164802108a205a4118837507aa0d8405582c9166622c445b8b710202044c20884b7168618340c581b3035603440c6810f058209bc11f402184620dd41ea836101560b2459988b107c622dc5b881850356008408780c7055219fc5d287930641024e59988b1117601741188375116e2dc441d8843056a07f41588211111a22442278751012602f43c38b651292022c21040a5916a01cc33f80e51176033c0038847106a206c306870d01fe001c41a80cf108e22dc40d860d0e1a039445a88bb1076210c3bc842d111a224406e8185036602941e581c908b203f44ab86ad0706284a052c8bb014a0bac2cb82c9026903fe2e980490592189417040fd8d521a9c1c1863f0295037645d8451015a02a406e40e58cfe001c06788b511761de44218847106a15ec07288b30c0a0f1c27886450969039645b8779108e20d440d860d032e0644386805d046220ec423857b0d960b0c40282d3059202ac03c832d064a049406482f9055e1ff4448808b022903760e4862b0b2e0292067c8b5000e2114458855f1076210c4238835019e037445d8779089e00c449f84e90f8e22ec45040dd8ef20372037cca50f5604b403740dd916a22c406e844f127d037645a8007106a211c41d88b1019e210c42288bb01ba0f1423340dd85d6157c45d863b05ce13a43e387f2819f258c0d980fc814b22ec46182eb0c8a09fa040c8b10f1e113c216808106fe0f74456408191621e3c22787790c4e0dfc442842f026a15240e081de806700cc45b40378ace0202003c8b5000e19fc01b85f90b0e086a01bc8bb006e208445a80070bc622c440d860d0cfe1de42bd806480f7212407283fe80cb1e94432857f10fe03fa02bc67f0ef215ec0be870d16ee18940244037916a015c003867f0ef211141b888b70bc622c445a881b0c1a065c0c8803704620f5445d80730cfe21bc11882c906e215fc386804900f20c9419680c90ed60b9202bc1a7117500de02e88ba800f001c01b88b308b617fa01bc8b5000e00dc45d80d50b0e17e443284ef00ad00de01b84b3000d015e124823c806f22d40038037117622d400383710a4201742c3861909820f541b085f900ae0acc5a9845b1626051409f807a80af134403288b0806f03c445d852110ca13fc3d2866d006e17e422d840b09361e9443288210b0e015c32f8391097212ec25e86450e221cb4052884110120bd201bc8b1006e0dd4067837a806f110c0b98a58800f22d4283867f116a001c01b8bc5116222ec07880b7082212dc062860d0766062c22881b3071502de45883e3016d031624d844b03cd02de41083810bda1cfc2bd4021804214c201bc8b50afe00dc4e081b31572061201bc03710fe140c41088b50afe22ec3d281bb14f20f2c3bc817880bf109c2e585be806f22d42bf88bb0e2e22d445d88b7034e21942bf8037116a22ec02e82450afe001c1f183711042144c43f808b06f219fc06d4037916202c440d81850766017c0cb81b10e1a0ff403d867f10ca15fc2478037085a116406e407b8cfe02c402e823705920dc415983d506be043c063826f02822d944838779149a022c042846700f620041e289b681570d7c1b183d4812315fc43f8309138101ce2bf8717117501be66689a880bb22e420b8072806720fc0d68184805f30d421883f0800f22d400388bb00ed001e45d806f117200cc45a86e9034e001c510802f00ba178c45840878a06189c22b405d86ea08c40d487bf1792206c05680a9012209bc1398aa1053500be3bc802f10ca1bec07285650ba9001e3748a210ef2161c00f8725000e1de437d839c800f08c402e88b106fa0af40d48a31134626ac281887f099a001c10a81c680bb161c2fc8779005e118457c4033917619fc45a88650afe1de43d2887f0a0e216402e845108b20ecc019870d064611dc233405d816e1e9445a806f010e15fc3bc8765018a22c431380ab00ba1e542f08a12818b21fc28188b510ca15fc40d860d0e1a)))) (q (q (ReplayFast.packedGroup 6 0x1dd44368023009502de0a28b648167105c003847310ce0672058c8b5082e17e43ba845b170e1d9c433858701ee168c26c81c5016222c443384170eea001c37782390dd2047c13d40b190421b42041cc350862020a043c78d0251020e3668056804f105c44c886d0b722634013408189f60e9a03fcbe50279008e32b802280f712e448a407983260a64036805d076a148c6638ca1135901ce6638522802f1bbc00b406f8202021a036cccb08f90176669863680af0ccc418404b809622c2017c1611161006e01788b4802f094c00d400f9036075c0d683310066042c4698111024e053400b83e5001d014e4c6805e801f0dc4203800f08720af448386b6805b0b24016404d917221b437686fc80931dd445a841712a208bc5c384a2807b0ba41204037960e28d458e874f068900b60f8852a803302b40264007800e12cc00c4007800e00dc1d288b5003200dc003802d1176160430c894d1066277a016c8b5003217e40038581009200b401b83a5000d00b600c845b000e22d4002882101aa17e42c086190a0621fc01e88b5005a1ba201ec03d0816126c09084091175012633f821a805b00dc003816d02de19fc400802c806f22d401b86e8807b20841ff80bf01d100de45a80190bf2001c2c0803d116a0064002800702fe060c01b85e90bd622ea01ec67f043500de281861910422a5436f855911620f9406c402d916a00642fc80070b02282440788bb005e1de43654019800e160400c87171175006645d802d0032001c02e8359116e22d40b38581007a19fc01b403d90ca138444088b70822172c017895d0b4218340d984e903121144067803d01621bec397403d91621e5c25b8b72806f1de43c680490af6154a017c411144500b6017805d01e222cc0168843116a0f3c3028779033601fa017c8bb000e22d445b805d005a03c4422883510760d641ad835502da05bc2c0858d005e19245138277006e16345138277082e1e0445b803d0bc6200405b403d916201b40ed867f00f212c42818203028500de01b85e30abe2004373824b08b900de458890707d100be61a80190d9a2f945a48bd1146a0e6445b800700ba2c1c06f83bd105a22d40b3809d06de2d545978333005a21142c684310b02334c41a884310760d646108403020e00dc01e80570c0a24bc0068053185230f4017806f106a20ec040406f98be32840b2403d806e22d402e802d108a001c45b81670b021c5c0788835108620ec1ac816d02de22c42f1855f10021b9c2e0875100ae013c49780c0806f01740168843007a00dc037403d916e001c02e858102ce1c5c45a8019005a20ec1ac816d02de22c42f1880114362bf4368402d916a00b403b88ba805b03c445a802d11660f3c3028779033601fc39183fe805b22dc45c8019169222d4003805d02ce28d41cc8b07013a0dbc5aa8c210806041c61a86cd17ca2f4406f83bd105a2cbc1998431106221fc1ac835b06aa1d3c58e816d02de16043bc867f018a20842818cd3007a001c45a805d117222dc062867f01e20d641ad816d02de020c016807b00fe01bc45d403d996200f455e800d00a630a401783bb016619fc3bc88b7100202c437388bb00e6080c02488650822050a059cc5f0bc600b45858a4b00f60a642728bef10be0bf448380e504e209d411a86e101e602ca037c8b7000e01740b7816d06b60d6445c808318be178c5258cd30b021c5c45c8019169222d400388b700ba059c51a8399160e02741b78b551842100c0838a97186a00340298b0b0d9a2f945e880df077a20b45978333086220c41dd84a701d62af43a78b1d19423294070806f01ca08d437080ef0166127c2e086b2810722dc40080b110ea2824186899b052a020c068c06d065a0322062c0190cfe1de402e80f1000e22dc0b3887f06b205b40b788b50b0222c42f180910ce2113c3c98149100220dc49f8a1b118a044c20880c183aa201a05ec7790a1502de3d2864901a604e416d824b08ba19cc16840818a0622dc05881430b92172c044406d85ca0b8c3b5405d9176026c45a40378ef222d40038581079e18140cd8036809f19fc024403790ca20341e787790cfe03444e88036807b22d421f8605079e066c39180bf05cd006645a8019034e22ea00cc03d003222d402780070b0222ec22d80dc8033006437488b4803322d401e804f000e0f242c088bb10da017400c849c80bb225c215404f800e22dc0278167016d013e01e804f116a001c216805d117621b432482f700da0d642cb406d8d620eaa02ec04f017a22ea027c8b51176017445b8019007a22d4003858110fe031201ec03d0dd222d201ec03d1176069c45a403d800e03fc1ac80ff000e059c0b6816f015e01b445d88b5085a1de445c85810b2e124427e868f061e208c17b88850a062bc402f8665007a22d444288bb0a062bc417b8081085a0bb40278a77015a0b9c09884ff03121c9c555403d844a07342ab86b107560b9c162886b06e60f2c01e86a50c52185436e85b0810322d4248808080db22d445d81a701fe22e400cc8bb0462001c0b6816f015e059c45a858106aa0d6428181c3158a21fc108830d09220c3c19a87e10636199400c88b5089e190c010401991620af4483801902062afc529826104de09cc06485bf13362a8403685cf018104563d28a98817b001c2c088b510ca1de421688810802) (q (ReplayFast.packedGroup 6 0x30427985050fb9008e00388b3002e2d0200fc003001e0dc445980070eb622c445c8775000e007c34581f70301007e458844f116a22ec4368007063a14e448d801e802f0b5c16a88b7000e00642f8400f800e22cc001875b116a000c0028007116e22ec01181f903ea0e8c432800f05ae00cc4108024801f22ec45a8003000a22dc00b8231000e008c0fc81f5074621944598b1b0d16005418e86db0f4a0094007831506520cdc064890709c9009645d87a5000622d400288b7000e07e40fa83a3014a22c43c980930a76009c01280648047008c1ac802a804722cc003831d116a000c00288b708d6246c45d8539014a219401182d505ae00cc45887930126009c01280648057001c5a088b2804f22c431688830211009645887931176252c45a860d0c16062c0d9851f005e012c08484ef038216cc43b87c505720e3a00fc8bb129622d44588793012625e420b801e80472d040034017917622d40018005116e001c45c801703f207d41d180a50dde008a00bc8b5117622e44368417000e22cc18e8003000a22dc23585391236252c00b858102de00943158019007222c40258133089e1e4c0498518804b001c5a088b2802f22dc00388b3063a246c45d853908d6252c45a88b910da105c3ba80a5002e0b5416b803311621e4c0498979003d008e45a88b910da105c3ba800704721c5405a8ae90091007e013868907be28b435d84bd096e197c1688b7709de0a9c441887716ea167200bc8b901520c5a001c8bb116a000c278860510ca2544205872301e2196a001c8b5000e22cc18e8503000607c400b888706ea0dc4015845b0c3215e436981b70b8e00b4281801706ea221c45a802b0af20b74045837106da001c00181f11166007c2ae851d006e084445d8675099600943f48bef0cca005401182bd028a2ac2016c1af111e22544798b3d11761fa453c8233122e2834166402b802e0dc41b68375110e001c00181f10a0622d445988b70aba14745918037042222ec33a82d505ae132c3f48bef0cca008c15e802b103620fc3158191032e074c042841d15620cec1318279117221b431181b880471fd4458844f0c4e2bf432f82eb13e20f5c3ca821d025e15bc48b82cc802f22ec45a86e91166001c00181f1002e0094110801f0aba2c8c28e801504220cd433a82d500460af4015862b0746021405b4023916a116c0114025916a15e430c8007117221b4012849d022e14a42ae8352802f001c00181f111660c7445b8017002a106c591821105aa0b5c19a802d057a00ac41f862b133602145b2402d802e22d4003800311660c7420d867503e200b42ae88b1089e008e458862709ca008433289f100f60b04246401791721dd445a886d082e001c00181f111662c8c377819c800722ec00188b509fe21943d2807c8007008c51a8399160e027404685db01be22d43a78003163a25ac20f819901f22f945678abd0f2222cc45b8b49161e067c0418017006e006c45d4037800e0d3c0b7816d048625ba00dc5031042132c32b88b71692006c1b8881b0c1a001c08f8c5f08622c7445a8c3510ca00dc41088b50eea105c05683fb170e019201bcc210ac2041c6508a97094e32c441088b50e9e2c1c398885714e6019403689a700ba1c3c1da86e10a4601fc586401b8a0622c4227862702b61e4c4f888bb06e2221c5084017800e22cc45b801702de05b41ac8240802f22d401188b7116632840038a3507322c1c04e808d0bb6037c3a78003163a25ac20f819901f22d245878be5033e020c11888bb009a047c62f8731094e00544108acf157a1e4440d88650c1a064400b867505aa0b5c164883f1962252c0c28857036602b46108561020e2a5c2bf87170172019428986b30cca269c045870f04c21b8406b807f149600dc03c4017894e10c41188821116a1d3c00388b3063a2c1c61a831506ba15fc3d28717018a005c00d85431962252c610879d10ae0744083870f00e502b645a8775082e22645d7895109d22f3c17380b1170501ce54b86e114e601fc0368c3d00ba243c1da89ad00e50136458844f0c4e1e4c4f885af1042140c45a8865009a19d41648109129616cc025404d800e25bc5148657099d008e45a80230af21612011c8b7016622cc45b8023117622cc45b88b51036183445c84170eea2084003831d009a21b44a884e9179e124c5c380ad0cea0b5416b82c9107e252c0c28ab301622632011c8bb11620f8c3c98627089e22d445c84170eea2084003886d017e008c5f4866703ca0ecc1f586ef0ed103061b88887116a22e420b8775009a21b426589510cae13a45e780490bb21ef43e08632816722cc45a88b9082e1dd44108503000e0c742c0816f02da090c1208a0b164622ec33a862b129606e443682ed0072192c07380e3062613a430685a112f202843138b2d08e902c608d8136815b22e418a80a98dde0672001c8b30152000c45a88bb09fe21943d2807c815322e405888b90eea22d445b80c1179202a4056862b0dde02ca060c821116216bc31383e30b6a02fc45d407d81e22b6c01ec70508c9000e1188375104222d4003831d116e059c00a807d144222ec43287a50182206c5e481a90c1a02a4056862b007a0c5406280b900ca241c0018104818b0c9406840c19042140c45885af0c4e1e4c2db85b50096147c0f940bf91621e4c45a88b9082e) (ReplayFast.packedGroup 6 0x4053819508ea15fc43f88650f4a0dec2388665000e0acc0b5800b0cfe001445c84af0c9201dc3a2804514f20ff405089990e6a0572003c01b1161001600880010afe19fc3d288210012117c04d800709fe0012005c001049a002a009c8bb002a004c00082b310fe15fc00487a50a06029c0ca847508be0f4c04d81b7072e0554044874b0c25005600d88b08027000400482a51172192433f84ed0ee610541fe84890d59002e434811f088203b2004c1a71175001643f8897003a03c401e4001800219fc03a40018002069c45d4001802e001418e80151176002c20d87370026001404c87a5104622c40048195000201540148a56800302644588005063a07c43d2803f032a0a8c3288001039e01ac1058227004e016c02182228017001418e803f032a004400c8099013e11b405188b107c61e4c005867f154e11cc411825d11de08a400f400b80320264458846d1176001404d800b0d9e25ba014c3c70c7e1a5c013c86509e200bc25f83c705fe1f1c21d85670d420e540de401f9162189c2a884f7098e2c142ad40199176004a00bc01711761bbc009846d0ee60d1a005c8210f4a189c43f817d0015004e00280130135005e00288b10132004c45d809a802b019c45d40138d9e09f2005c8b107c61e4c34584cf1516195c2a84005800a019c45d4005801602f445d809b000a069c47185e31161001e0ca887f0132140c0c483a908ea2904555835503c61a3400f4005800a026c45d400590fe004400b800b000a001c07888bb0f4a184c268803c800f15fc0ca809908ea144c045850310fe06dc50989c102e208c440d816d02de0d5445d88650f4a2164229867f1042005434683810026036c39e88090931001643f857f001622c400c84df038622ec43288590e06001c22d818f000a13441d88819006201c2003c011116221fc00b80070386002c2bf88bb10ca216403780910c4e140c3678597123a0f5c33f882106f204842ad838b025e1d0c3544017834e22ea005c0171166002c44b84830132178c4584021850e165c33a8a84801722ec0058066801b22e43b98a5d0c9221b401687af0255002e00588bb0135002e45d889710ca15fc41d800b004200ac00b88b302e2225c44688911176219441d800b04620654421800d06e2004a010c4f7129a009c3138ae4802719fc2bf8195000e140c41088b10132266c1508475004e29040d88aab036e17341c1808b0702016430e8012801b19fc2bf817d0036140c458863301321fbc3f88475002606dc1c0400b802e22cc44b883b108622ec448888d032a002c006849103fe07ec1d1881b11622f0a006c57f0022017c3678597032a140c5e1872d1162026440d80bb054211d4520818702da05bc55585c7070607ec34786c91586139409088bf0b621c8438e87a28017005c45988970d9e20ec0b881950462140c005849103ba0dc40ff81fb07462eec5d5881b015606cc08588b10b76022c4fc89110b5a09bc0478217041e00ec0ac806100c6043a005c0171166225c36788bb002e22cc44b81950066005c4598843117621940868597094e32c40088503046210c461a8ca117a22b3c3a78b1d0016225c5a483bd107622444468abd18be05b4006867f02de0d54057868f160e1b24561838d09ca1fc41b78665018e2d5425083f500ae1cc442b80370ee60fdc168802115ca00a201bcc210246041c54b8a7300da01741da8523198e26b44878c3d01021b84028821f0e1e09ac1388156806719a440d846d01f900ae3c6867f05ee021c44280530701005e01588bb0b92005a017c0410cc100ae01588bb09e221942bf8605083100b645c856d02ee1dcc3248484805722ec406804e8047219c011802b101e106a015c7730d0618f404a40298b96140c0ca83a908ea16040b7816d0b8606dc45380af0116221c45880970475009e2e4898b1481009633f88150ee601a2011c9ff0cc1007e0458028803701bc41086d08033189c50940118022026c45d400790fe20840488afd0da1000e00388bb116a2194001811d022a13842b24007800e000c16485d31175005e45a88650afe0a12007c7f509d5001e45a8007001e22ec28e81a6801f005c00788ba802f000c45d80170592174a00bc8b3000e0c7436d8003116a005c21688850f1a198c45d80870a0622b433f87ed085222842bf805e802f22ec00b82c90ba6000a00bc0171176003e078800e802f22cc0018007002e07d43c68663117622d426780871162000c29f80f1008e0bc421682e6802f25bc00340058a06001423d8282800722d4001809b11750056314843480271e242bf817b130e1854509400990f20022007c8b5087e1c8c24b872a800722d445d88650006171420580f101f5000e45a8003000a2d2451a8399160e027455e830102a2176c5aa800f06ea1d3c58e896b161e004c489836d06ca22cc003831d116e22ec00f80150046006400b867f05162f9436d819f0106009c0fa83a3062a0ca401280f514960ebc00d4027800e22cc00188b5000a008c00b8b40804b0ca40038b1b130215c406480cb019a030c14e8269058e1994115892a8047001c45a800f117622cc18e802306a2219436d80248047003c00388b3063a0d44187401f9176003c00388b3063a000c45a8005116e22e420b886d003e06b400c801705d21b6c01181f504860e8c40d860d12a2))) (q (ReplayFast.packedGroup 2 0x22ea003c00711660014000815f117215fc4338009049a103c012841a80130014000815f10fe15fc45c88670dde21a442840079166002445980071161002600788ba800f0014000815f11721bbc00381ef081e008a003c0050002057c45c86ef10fe15fc4e188ba800b141c00888bb0026174c41085030012) (q (ReplayFast.packedGroup 1 0x4002815f1172001c45d886d0c920082003c007000a00040af88b90afe21fc0e186ef10ce00d442881ef112e22ec00686cf0b2d001e4598007001e) (ReplayFast.packedGroup 0 0x45a8003000222dc2c38001116e225c2a688b68003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804800800a000008080002000000004000810008000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804800800a000008080002000000004000810008000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804800800a000008080002000000004000810008000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 87, 100, 107, 122, 157, 175, 183, 205, 207, 219, 231, 234, 243] 0x804800800a000008080002000000004000810008000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
