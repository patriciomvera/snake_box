import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15e6b5294)) (leaf 0x1622bc4782f)) (.fork (leaf 0x1b21e42c857) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b634c6589b)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a631461883)) (.fork (leaf 0xe21a432829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x17def42a6)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a22c448889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1696cb594)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xc217c2b81f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1a433827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b22644b889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5d03a)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c8e8)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1b616c2581b) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043c861) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17e2844f89b) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x188f0a2ac)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432825) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x16e2644b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1736df2a0)) (leaf 0x1722dc4b837)) (.fork (leaf 0x1021842f851) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da39452865)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e891) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11d88a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1762744d81b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43a839) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1322240c809)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 55 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x160eba572)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b61742d81b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021f43a83d) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca35462845)) (.fork (leaf 0x104169) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1558fa)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x101163) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x16eed629e)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xbe15c2781f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15a2744888d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d236464889)) (.fork (leaf 0x1da1b42682d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 50 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 54 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x165ec4586)) (leaf 0x1622bc48831)) (.fork (leaf 0xc21742a84d) (leaf 0xda19426845))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2b7)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x10413f) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x16e27c4b817) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x5)) (.fork (leaf 0x1d22e454889) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x152874)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619c32863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14224447889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x10d1bf)) (.fork (leaf 0xe21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b627c4d81b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2b44682d) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14b866)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b617c2e85b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b632c4d85b)) (.fork (leaf 0x104a07) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x109147) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x180efa2a8)) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619c31823) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234467851)) (.fork (leaf 0x1e61d439863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x16bed029c)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13a2444688b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b43282d) (leaf 0x124818))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce19c31827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x73066)) (.fork (leaf 0x1d62b45588b) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 59 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 53 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x164ec2582)) (leaf 0x1822c4578a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x122814))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2844f88f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x18c7112ae)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4b893) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1722a452889) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x176ee62a2)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842c851) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3446788f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219c32849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1151d9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2c45682d) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 56 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x161ebc576)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1b617c2d81b) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3783f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x10e1c5)) (.fork (leaf 0x1d61b43584b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3d479873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x185703604)) (leaf 0x1f22e45a839)) (.fork (leaf 0xea1a432845) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x150870)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x10915f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d239452865)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844f891) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62744d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23646b899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12c828))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x12620c09803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 50 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1686c9590)) (leaf 0x1622b448831)) (.fork (leaf 0xfa1742a81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1101c7)) (.fork (leaf 0xfa1b435865) (leaf 0x123816))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2bf)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11a804))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63b47586b)) (.fork (leaf 0x117197) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1aa3144a855)) (.fork (leaf 0x105175) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17aeee2a4)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd619431843) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3a473867)) (.fork (leaf 0x16224446889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10a16f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a29451825) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d21e434867) (leaf 0xc4581300))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ba2744d895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 52 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 57 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15eeb6294)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xc21642a849) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a432849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x101147) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x154878)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c31823) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x12e25449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c64851)) (.fork (leaf 0xf61d439853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ca2b452825) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14e8ec)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfe17c2d857) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023846e8d1)) (.fork (leaf 0x19623445883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d232463889)) (.fork (leaf 0xe21b42682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xce18c23827) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722644a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39857) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6a054)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1646c1580)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc21742d84d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x20220438841) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xced96242))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4b81f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f4768bd)) (.fork (leaf 0x1d22a453889) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x151872)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1021842e859) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227448821) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21a433865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17627c4d893) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b23544c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x19222424809)) (.fork (leaf 0x1da2c45688d) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1616bb574)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1b617c2d84b) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x107131) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021fc3d85f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xda1ac3182b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x184f02602)) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1a432845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1151d1)) (.fork (leaf 0x1e61dc39863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x108139) (leaf 0x1d2394628a5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f899) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce19c23827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b627c4e89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c6a899)) (.fork (leaf 0xee19c2b837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 60 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x167ec829a)) (leaf 0x1822c456891)) (.fork (leaf 0xba1542681d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15224444809) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xe21b435865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2bb)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xde1a433847) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1161e9)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x179eec2a4)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431823) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224447889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10616f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1161f7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x118a2f)) (.fork (leaf 0xf21a433849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 52 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 57 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1606b9296)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b61742d84b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x10a17b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x181efc2a8)) (leaf 0x1822e45a899)) (.fork (leaf 0xe61ac31823) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234467851)) (.fork (leaf 0x1e61d439853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e2bc548a7) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x16ced229c)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfe17c2d81f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15a2744688b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b234464889)) (.fork (leaf 0x1da1b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844f89d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1cc2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 53 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1656c3584)) (leaf 0x1622bc54831)) (.fork (leaf 0xba16c2681d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14624c41803) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19e31c61847)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2b3)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc32855) (leaf 0x129822))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023f460881)) (.fork (leaf 0x1722c454889) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1776e72a2)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be33c6388f)) (.fork (leaf 0xde19c2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433865) (leaf 0x11e80c))) (.fork (.fork (leaf 0x109145) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xda1341680d)) (.fork (leaf 0x15a2944682d) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 56 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1626bd578)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1b616c2981b) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d89d)) (.fork (leaf 0x2022043f879) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1151c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x121892))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1568fc)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd219422825) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a815) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1726dd2a0)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1021842f85d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da394628a5)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1ac3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844e899) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e43a869) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 50 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 55 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x168eca592)) (leaf 0x10e1b1)) (.fork (leaf 0xc217c2d857) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1181c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c23827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1422644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39857) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x5a034)) (.fork (leaf 0x15e2b45582b) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1538f6)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619431843) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16228448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c437851) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x18e31461883)) (.fork (leaf 0x1d21a433829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2744d81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6985b)) (.fork (leaf 0x1f61ec3983b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee15c1b817)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 52 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5568)) (leaf 0x17e2bc5582f)) (.fork (leaf 0x1b21642b819) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b634c6585b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21c434865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e6f52a6)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619c31843) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12789e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2b452825) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14e86c)) (leaf 0x1722d452895)) (.fork (leaf 0xbe16c2b84f) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x116a2b)) (.fork (leaf 0x15623445883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b232463889)) (.fork (leaf 0xe21b43282d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1dc33863) (leaf 0xb6565234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422644a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x6604c)) (.fork (leaf 0x1762b45588b) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 49 6 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1646c1298)) (leaf 0x1622bc56891)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x20220438861) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61bc3582b) (leaf 0xce595242))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4b88f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15787e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b635469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x173ee02a0)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1021842f821) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844e891) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e42c839) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x15222414809)) (.fork (leaf 0x1da2f4588ad) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1616bb296)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xf617c2d84b) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x104131) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1d61bc3686b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x184f022aa)) (leaf 0x1722d454839)) (.fork (leaf 0x1ca19431825) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x10e1d1)) (.fork (leaf 0xee1cc31833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x16f6d729e)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xfe17c2b81f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x102139) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15a2744680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc35867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f899) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xba56d236))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc5582b) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 54 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14d86a)) (leaf 0x1622b454831)) (.fork (leaf 0xfa1742a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13224444809) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce33c63847)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2b9)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1101e9)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d432855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x85)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1528f4)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xce19431843) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16224447889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1101bf)) (.fork (leaf 0x1d21c434867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b8e6)) (leaf 0x15e29c4782f)) (.fork (leaf 0xba16c2981b) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x10617b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1816fb2a8)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc29833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x16c6d129c)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xbe16c2781f) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15a2444688b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d232462889)) (.fork (leaf 0xda1942682d) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xee1bc33827) (leaf 0xb8569236))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0x12b826))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc558a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 53 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1656c3298)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x122894))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x18ff1862e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a452889) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x176ee65ca)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1021842c821) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14e29451883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219c32829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1161ed)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2b45288d) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 56 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1626bd296)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1b616c2984b) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10f1c5)) (.fork (leaf 0x1d61b43582b) (leaf 0x121812))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d479873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x15687c)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xea1a432825) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16e2bc53827) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1508f0)) (leaf 0x1722dc53897)) (.fork (leaf 0x10aa13) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15e2444788b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc35867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844e899) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1762744d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23646b899)) (.fork (leaf 0x106a0b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 50 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x168eca29a)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xfa1742681d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19226444809) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1151c7)) (.fork (leaf 0xda1ac3284d) (leaf 0x123896))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x63e)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13225c4a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc39867) (leaf 0x12a824))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x5602c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x153876)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619431823) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21a433849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 52 6 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(finish h)⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb656a)) (leaf 0x17e2bc5388f)) (.fork (leaf 0xf21642a849) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x102a03) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1548f8)) (leaf 0x1722dc54839)) (.fork (leaf 0xe619c31843) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234467891)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ca2d452825) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x16b6cf29c)) (leaf 0x1ea2d452895)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023846c8a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43284d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce19c31847) (leaf 0x11b806))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722844c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc39837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x72064)) (.fork (leaf 0x1762b45582b) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 49 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 53 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x164ec2298)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1c23746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd618c2582b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2844f88f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18bf102ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a452889) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1766e55c8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1021842e851) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be344678c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1822844e821) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf21a433865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b44682d) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 56 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x161ebc296)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021fc3b83f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1d61b435863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1857032aa)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ca1b434865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x128820))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1706d929e)) (leaf 0x17e2e45b897)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239462865)) (.fork (leaf 0x11518d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x12581a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11620c05803)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1686c929a)) (leaf 0x1e22c456891)) (.fork (leaf 0x1ba1742a84d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x10d1c7)) (.fork (leaf 0xe21b43584d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2bd)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3b47586b)) (.fork (leaf 0x110197) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e636c69893)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb215422815) (leaf 0x87)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a6ed2a4)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe61ac32863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x108a0f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a433829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63746d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15ceb2294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 57 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x160eba296)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021f43d875) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354648c5)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x120890))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2744681d) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x15587a)) (leaf 0x1822e45a839)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61d439833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14f8ee)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3a472865)) (.fork (leaf 0x13a2344580d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b42682d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde19c23827) (leaf 0xb956b236))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc33857) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc5588b) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 50 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x165ec4298)) (leaf 0x1822c457891)) (.fork (leaf 0xfa1742d81d) (leaf 0xba15426845))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1c237c6789f)) (.fork (leaf 0x18624c41803) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e27c4d81f) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2b5)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ea1d439865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023e470881)) (.fork (leaf 0x1d22c454889) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1776e75cc)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619c32863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (leaf 0xe21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc758af)) (.fork (leaf 0x17627c4d81b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2f45688d) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 56 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c868)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043e879) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4d897) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1887092ac)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1a432845) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e2644b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x110a1f)) (.fork (leaf 0x15229c52889) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x172ede2a0)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1021842f859) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d633c6584b)) (.fork (leaf 0xde1ac3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744c821) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11d80a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43a859) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12222408809)) (.fork (leaf 0x15a2ac4682d) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 55 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1696cb29a)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xc217c2b84f) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43584d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1a433847) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1722644b889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea15422815) (leaf 0x5b036)) (.fork (leaf 0x1762b4558a3) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17d6f32a6)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619431823) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a228448889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19631461883)) (.fork (leaf 0xe21a432849) (leaf 0x11f88e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ba2844e895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2c4578ab) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 58 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x464186456b8b9a026c119456987420e7c1764561847a305c11c454587220e34176452b86d60dc41864519862601e403e830d00b601940894517a15642ea201c4031dad14462018ed48a1f100c76944f988063b42279c4031d9d0d0e1a18de489a30d0c6f144cd86863782265c3431bbd12961a18ddc86eb0dd46eb44a386ea375224fc3751ba512761ba8dd0892f0dd46e743a3874636e2249c3a31b6d11f61d18db488d70e8c6d94469874636c2233c00b1b5111961ec8d5288c70f646a8446187b2353a22fc3d91a99117610a8d30877b0ef46904459877a347a1dfc3bf1a250f6e1df8d10873b340c1ed839d19e9115e1ed8cf0889f2ecc489444d97661952181cbb5060505c65da817082a72ec40a940859762021202acbb500a911265078c9d142510fe5e48b6112622a1221dc09d083b11440844419935a28c450644138dda2e4c455439b87360bb2205ceeb12663bb2201cecb00023b32200cdbb0f0636f2025c1090096043a1ffcbbb0ff6194c1a443fd971a2b2a030cbc3069601841a943f997761fe462f87f687a72bdc54743b99a5234ac1dbc69d17790e8e6d683151b5d0dd66e58dcd02df1e740b78bc886c336ec6088dbc86b7379c6f481a5834a1ef45dd43439bb20c646ed40d98dc203645e041019b32365c6058d6c81fb03f46c1400b8016364c6c1822500160e941ec8d930202350c6a98d6500160f6410a8d93020236546bc8d7b1ada35846a883f91a8108966ab8c071ab104066c18d3917f634ea005c3fd02020f646aa83a51a8e0f4c69b83bd1a4e08941ad836106ea0e8c1a1800b217242dc65b400b801633121a1c34319a50e8e1db8cdc86eb0e8c675436186ea33ea1adc35b1a1508961dc8d1882030f641d28215077a0efc6b48d6b1aae35646a98d431a8a34e46998d211a2604041ce836119e633d46778ce3044a3382080cd0319fa04021fec3d9074a08546be8d7f1ada0fdc6b28d531a8a0fe66988d2917ea34aa1fbcd6d1aae300c6ac43db87b6337c1888ce087b70d8467143d99a920c5c6a543a5842a0f4c69a421587b20f6c1d2839d06c234146838cff19e633d46778ce3042a33821edc3bf1a290f661de8d2287a70f4c1df83b91a2d0f4e1de8d24877f34340018d0e877b346c1898d1c87730d6c1d28d0886b70dd41ad8cf886eb0e8c1ba8ce887470edc1d18cda876f0edc1dc90b7216a32d21dcc00b19850ede1a18cd0874b0d6c1ce8cf686b70dd41ad8ce686eb0e8c1ba8cd887470e8c1d290b5216632ca1d2c00b19810e8e1a18cce873b0d6c1b08ce486b70dd41ad8cd686eb0dd41ce90b3216232c21cec00b197d0dd61a18ccc86c30d6c66a836106ea42bc8568cac86eb002c65d4361868633221adc35b06c242c48578cae86c3002c65e435b99960d0e5da8cc680172ec465c40098012317400543418012316c005431f80123164005431d8012315c005431b801231340054007801230b40054005800a2f940034319800a2f8c0034317800a2f840034003800a2f7c003400180022f74001431580022f6c001431380022f64001431180022f5c001430f976e2ecc5e8430d976a2ec45e742ef97662edc5e642ed97622ed45e542eb80162eb400442e99752002a16bcba100150b4e5bc800a85a32ddc00542cf962e002a166cb1100150b2e587800a85932c3400542c79616002a162ca4500150b0e4a580068583251c00342bf9282001a15ec90100050aee47f8002857323f400142b791f2002a15ac8f700150ac63d78006855f1ea4003429f8f42001a14ec76b00050a5e362800685171af4003425b8d02001a12bc67b000d095633c8006848319d4003422f8c8a000a112c6410005085631f80028427001c31e80048423001c31d8004841f001c31c8004841b001c31b800483cb001c31a800483c7001c319800483c3000c318800083bb000c317800083b7000c316800083b3000c315800083af000c3148000838f000c3138000838b0024312800a8323185c004418f8c2200220c6c5e30011062e2f080088313177c00441878bba00220c2c57d0011060e2bd8008830311ac004417f88ce00220bec461001105de18e800482eb0c6c0024173863200120acc3150009055e1898004829b0c440024143861e00120a0c30d000904fe1698000827b0b44000413b859e000209cc2cd000104de165800082630b240004125858e000208ac2c50001041e15f8008820b0af400441038576002207fc2b7001103de0c7800481d3063400240e583160012071c189000903460c380048193061400240c58306001205ac181000902ce0bf8004816305f400240af82860002056c13f000102ae09d8000815304e400040a7826e0002052c0b50009028e0598004814302c40024089815e0012040c0ad000901de055800480eb02a40024073814e0012038c0a5000901b6051800480d701cc000406980e20002033c06d00090196035800480c701a4002406180ce001202fc06500090176031800480b70184002405980be0012025c05d0009010e02d8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x188483c47f58c4241da3f3c4611b190ee61dc8d2c8e8b1d1469e47e5978600e4033834c86670cbc1998aff15951f8e04e82a904651f865de8881109d1f7e5768ad3059625e230ccad715b618623eecf3d06e63cfa3e4ce71110a39ca3e3c04b061905665e1834b02b20d323e0c83104160c3c3dec00506191ec675882a71d5d1ebe73f8e811ce239cc7328c291cb90d3e1a78bc28f5b236c44f47ab85fe13823d4cbc306a62fa41a747a785ca0f0a3d2cadd0e511e8e2cb879e8f4328b4506479f8706109c1e5479d81ae17ec13f479b96722cd45ea478f978e2d0c17284a88efb2bfc3648aca8ef32f1c17285ad09511dd604e85d504651bde2b381990a651bbe3e087c905dd0a9e46f8bc1054d191e5e082850cfd136e111822105d9119e3cc881088c71f643ed82ee88bb2f1c23b853b09510fde26d8bc887b315b437743a58622191a1d1c7d50f9a0bba1bacbbd10a632044274361977a2cf43bb884a868704345fc8112842b0fbc1f58bd281fb28446518a0c80170d843ba834306ea0ef46e483a308c611740058215074a0f646d48d971b56355c1fb80fd1ab2366437b8d2a81fb34c46a280fd1aae365c69c80fa81fb354c6a08d511ace35e407e8d8e88bb11746b08467020235d2231c4670202118c6bc8d91001636aa3bac35b1be50d867038e050eea37d41b08df68eeb0ef46e284a309a2124e1ad8df0877b124c3ba84611b220ef42318d7a8eeb369c2308d8b1b0636946cc8c0d1b2d11861de8d771aea0fdc1dfc39d1ab90ef61ce845d1ac50e7623087750ef20ef41df876b07391de61dc8d2e8eeb1d1469f476b99fa19b467f47699d7a001c75f47679df2001477d47599e0e259478447579f9611547e4475597861d5c3aa8bc720862b9c82247579776410c2a890448eab410c2a690448c43188483986e320e118863108bc68ea7426c1a0909c88cb428c00490a488c711746b384650e8a0e946a1445d88c61d4c1dc845c8ea71d146a0435b9bce0d6c5e087dd1bd1102e776840b17920c04775474f8bc60bbc4aa8a0c8e9b2f1c23785da8e972ef459e878110951d1e2f18b228e8b34e404f8d3a8e87365c6cc87650ebe0c3a3a0c38505b20f2a39fc30f0e7b0c5c186473b967a2caa39cc2f706760b5239bc6510ff51cd63c788168e67262c5ea472d92e625f4330872b061e260c5ea472b93021c7a394cad1193e2b32393c85117791c963c088508e472aa45474721a03e140c810471f930e0c3a38dc6d10c9a191a1bfc37f178516e657f85b90e3624ac389471b8d9225ca389c5b905dd0a7e40a829f04b60c3a387c84917790a7e408829f10291c161c0837706191c0e04a830c8e0339c4739889917791bfe11c8233016a05c21cdc39707351bee5668c9115a51be65b08b228de30f740a683e28ddf0bfc26b46e99776068c2a081cc8dcb1fd45dd41a5834a1f1c5e046e3969a2ef2370c74b061d1b5e5e1835300c22f1c25884a902ee038c18646cf82860c32366c5370a7e2f4a365c16b04651b264ab895d05dd1b1e5e3853d08f212a2362c4e909d60c32361c0c3018e0bb2360c48d09160bb235fc52b069909d613a827f185622aa35ec5ad08ee168a35dca65178d1ae63b0876317a91ade54c8a9515262a5c187875b0eba2f5235ad01f15364082359ca1518f6285a2a6c54d17851ac60a786088d5f2f1c275814f095912be5e384eb029e12ba356cbc1054206542d246ab97920bd427486a789c2305426d46a582ca092411a46a3945a28dc5ea46a1972626dc3798a0c8d3b39c41278e728d2f1d9c3b48bd48bc726dc2f14693a0f6176483e46918db226dc507468d91722282342cbc9124a18ac54e8aa317a918ce51d86328d07388471b46819472286230ccb550c3119fe13a8bc08a1314245e9467d95123264546467b8f7e1dd43b6463391d618ca33cd059063a416a33bcc2504e919d614d81128ce72f0414c86168ce33e3c1f98f908cdf407c8108aa915560c3a016c02d1785197e3dd8ace8cab3d847bb46459fae0c6c7ec464395fe2b5231dd0810c7519065e4892b0c5d18fe492830e860f15dc183463d9956184218fc31f211918ee18f908a8c732a545498bd48c6f1b5438b46358f6a1e542e84633970e2eaa318cb5b16a22f52317ca8b179118b65c48b5b11c22eaa315ca8b179118a65e4892505862a2a313c3c718660f22312c821104a2f5229ac31d0a69188e80f84ed204114d629a84e50aa61602310d0710b6a41ca30fc97d18ca25ea18fd085063e421a30ec799150918665af8bd48c2f2f0410d82728c2b1eec56a46118daa28e4508460f8e2a31c4389460d92662f22305c92912e518262568c33095d091673882451ce518160b6855f03dd17ce5e08b8f0f8a229a13bc277178109ce1398bc08bdf26dc36c86868bd7137461c84de8bcb26b45188a168bc726d417745e1863e179213ecbc1054209f22efc27d17811776194832305d9176e5e384a90962038c274830c8aeb0cd42ba45d1862a1dcc3b645c782da135a2e0cb3f164916e63ca88108b6f053c2cb45af862a1dcc3e0876c8b4b09f461382768b2f0fc41f6830c8b270fbc2e183e08b1b00245c38b0116b62eaa2c5cb3516a215f22c2c977193225ea2bfcb3f16860f0a2becb2b19562c9a2bdc4710b4515e65158a3317a915d619682ec8ae71e543b64571822e) (ReplayFast.packedGroup 6 0xd6c70947559bf6384a279c35b1c1912766fd8e0c88b3102c3c38f448817102c3b38f2e8817102c22c849d09e63b82205c40b1e3511663a984590ed63a923a9c7450eaa3a3a3a2c7330ea639e2399c72d0e8a398a396c72d0e663932396c4a50e5a38e2252c497094a388a24bc35b092e383a1adc46906b637f2015c00f001a0c4402785dd005501e618980c300fe086403c472b870226144c783770e7d1b3e41682030f8119ee3e583150f2a1ddc3b64679862a19ea32bca430cad181e521891c8aef2e7c559445b973e23ca159cb9d107905ee159817a8613116c18440578aee015a129c60704a505563038154873b0e7445043db873a361c1ed872b1b3d11a61ce84690d9e3622310c6790c411fd633c87f491f7406c81848f9a03a40ba47bd01b205d23d67f8900691df3fc480248ed9f6a1442474cf8b1f45238e7c58fa091c33cec7a748df9e763d42468c4cd1e49100e74c8402917b3a6c20148b79cde3a0a454ce6d1d05229e7378e84914b390472b400b801638ba451c00b1c5922866c38468873b22841ce8d5e9143356c6b94465a1221192268d08f08c9128e84890968927423c84b40c18182385a22bc0c11c29002e060800b1c310ef622b8dfe8183228424984d1094603041de8dc69143115c701489f88ae3802232d09308c90c7e841831e8c4341bc31047f5a0da18823d8d06b0fe91d5e83487f48cf3410433c4661a07a19822dbd0390b6d14467e385108a1f3f1428746459f8619143ab8fd08c8b19147ef47879e561d9e2058f16899b3ba426644cb9dce132a24fcee3093d1d6676f849c881713cc3ac87671dba102c77747678ece3bf23acc7591e15100e756840288d73aac235445f9d4e117a3b4cea308b113ce3b584f30ed23a843d88eb28ed31da4760476b9d161d5673a87539cbe1d1672487339c6a1cb670f84a59c16125e1ad8df888d336741ed435b8e560d6c25284971b7e366c234435b86b637aa395cd850d9f356c6b743b999de0ee228bcced0771119628b84650ea64282232c4652151145e28b86cf0ea6427a367c465214d19e633c90570eaa413233cc67920c5198633090550eaa412a330c67920c116de2db90530eaa41222dbc67920bd144628887571fa914463228fe28a1f143c3ab8fd28a1f19147f044f989f21d5c7e744f98c8a3f72266c4cd09f2102c77b44f98ece3c12266c7591e25132e26584cd08163bd2266c7671e05132e3ac8f10893f127c265840b1de5132e3b38f00893f1d64787449d893a127c2058ef0893f1d9c77f449d8eb23c32201c403093a1ec475d449d8ed23b22235c51108d61ec475c446b8ed23b1a22fc50f08be1ec475b445f8ed23b1222cc4f908b21ec475a44598ed23b0a22bc457099a03046e1849e88af0d6c6f743db87b6132c24e846b1b810f6e1ad8dec8773117c3a283b908b20f6c22b876a89531e1c5de43538eee210a16ac87d1102220c43f872d124a0c3c33089770e561cca09dc00117860d4c03086cf05a9045609d8bc7022a04f41e585b70951051618a81ab02ce0512391cbc9124a1c8a448c00112aa24ac48246479782068c3234735903e1cd2258cb3d178e2d0c17284b08f572f242e487aa8e73000439c47f9862a11d40a581448e6f2eec411873681730c4c05c809700f11e165dd8add0f0a1fe23c7cb3d0f1d1c6e188871a8d730c4c04d80788d632f1c27586b08d6f2a4c54a86b90d6d222e00082db08e60b52319c31300fe0e2403c4009801218ca316cb6117922d9c2e345ef862617ba1e9c0090c590bf617d8bc905fa0f4a19bc32f066e1062444c2a711dd221e59e8b248ae70c542b9487b87c630e41f2487980c60164089487787ce2fe41f04875941e31e450b46098c122f1a05bc317016d135e26b8bc8909f213c5de484d909a2ef2429c853177921ce00388fa8ff71fec5dd487180022412437ca67178d21a65478bc890c32a245e4485f950a2f22309ca8d17910d061a0861290bb22945e0485b91422f022c6ca370b1905c60b7817090b3000416a485789522f1a42ac315028911b618d846c8f670c643d94851862601e21a5c34b1785212e188802a86930d245e14321800a0c82424c4b1178d129e2538bc6895b12b45e344ab89562f1a422c4d9179113862708bc889bf137c5e444dd89ba2f222c0c31d0b01074e0e98bba839b07345dd406f800601ba0e4c1c91775073e0e78bba83a307445dd4843862a1db2420c35317850d461a88bc2869b0d345e1483f94d62f1a41bc7f917751fce3f98bba906b0d045d347e780122eaa343c8a71781186e4258bbc84f309e45e0427b84f62f022d2c5a5178113d6189868689df22a45e0447d91462f02230c89f17810efe004861a844b13bc27a8bd2807b00f45e140c188fa03046d081011b2e36646d187511b06361c6b883bf1aae03646ac40c18fce11846c182250fce03041df8d731ab6117c3a283b908b20f6c3b5845719da2fac67742259ada35c411283be8183355c0608d5890570a6c13f41fd9782228464788a483f70f8c2cb83ef07d607ec0fe8bd290532ef434d8b3f0f06212a0e5c1cb17750cfe51086df08910cee19d833f05d9206e5e485d5179205b41ec40cf81aa033c176480b8552013408448039c36209c70e47ff88f60bb23fbc0090bea186a302c06700b618123b5c76b1a0111862308d8a8c43))) (q (ReplayFast.packedGroup 6 0x23be7f288ee8a1f2bf4287451195fa3edc2884b6b9fca3fb25b3cfe51fdd2d760b5885496b31b9c4db8a0c8c1b22d4306405f8396017c0e84b57835206b41764b4f85ca109c1c183c28f5b1eb45e04b4d978209ec60485de8da31b443ea83a4965306d40db82ec8efb1f5c3be464f8c9a193c5dd853d16512d163d78e451c9d2d0e56b8adb17a91b965dd87370ca2208c3724893912e224c1874b4191020dd2599cbc9061e2544492862e965b2eec1428b298346072a306c8db0fa222aa180c3010c191b9663f86e4964f0e0c2cb8626963b3cf43958f3e963719ac582897296330cac19882ec962f2e3c40d4b158852189a589c3cf07a208ca3a8cd990ea2365a539cf670ce229ca588c951107d2c3e5e081af053209ea586cbc1053602f413c4b0b8772100424b88030d052c1e5c68b2c95f72f0414281a30bbd0db61b6836f17a519665188a188c97196432583a495e70a642ef48a3863e1d5c31d8afa89fb2a6c27e8bc8801710044518b071c122c0c579800a960f115c0054b0394d637d2200cdbb160636ec6de8b0708022ef2583c15117752c0e5e384a91b79145e57f904e87732c0c1dc86530a2d2c0e5dd8bc30a2e00fc1dc4a2394462f0a57ecfbb086e3ee257dd09908c92bce1de80c08d531b9c35484f494872f0405e82a114852bb60d18ae58aba14ca571c8031bed2abe5e482ff0aba135a022c045005a212a1ecc3d917912ab65578aad061d24e60d781b1159907c60f8893895c310f42114875920e10a443a46ad978202f43564ac794da26f41864ac596c62cba560c2ef07462af6375866507492aee17a83ed10ed2ae62148422956b1b9c37582ee940b2e2c5024ab385de1e5c2d74aa5971a2cba551caff12e52a7e1db869b07912a661db869b0c4d264654c8c6713212a762af853293232ef443f899095332ef443f877f0e4d2a5e2a68bc6952b22fc38e4a8f85ba2a2a546caff0cd625ca3b8c2ef07461e243b842af8c360abc4274a8b85f2216221bc437178517ae019884a811f1b142f5407b811e01ea544cbc1050a068c13b4a878b96168a504cbc105322822542c81f061d1a9e1e783cd0d4d29ee198832b14b10e061c0834894f3404c8134a759792058c27585ea8a8f151c53a45e18b62178234ccbbd11021a641ce4a758b660d02539cf6f07b73e0c7cc439d977a213463e884e82030e7408083da94df3c7479848339c3620cc70e4a6d81060fc43134a6b9c3607e470e4a699ffa404a533c09d0211299670d88311c39298e7238e4e94bf0a4c15289fe94bb2f2411a84df09ce1b14272824317a5296610b821905d9291e1498276816f024405b4a4592ee325c4bc4a4397820a140ca82769483386c4168e1c93ff139c4ff4a3585120a0c5e9476f8ede210a514c87d145128be5178bc89467210c1774a2f85f61a9a3b8c2ef0ee2210a515c2a1021128a64418bd4944f3e1c7ce407b80f62142511ced905ce3b6a505cbc1054228260d782728fe70a6c30b418383062f4a12ac7f304aa20da503cad915be2f52356c6ad1781281657e87e693ff13945e946ad850a1ab24fcc881061d15662ac8bc893ef0a8c5e949f58f6a1ee417749e99c9e39924f3c66315fe25da2acc4e50ab2137a4f2c68f09e9278e5e08273183609e22aac5550a65278634d88c10e29277e45c89c090772eec001820b107527762ea816d0fc5276e06b829b02110a5e30d82970e4d26264c6898917a927663a486950e31275e5e3854117761e04573883e8adf16142b749d59166269445549d3943a289431c471f8e3e224c44b89d28e3f223c44b889911261c7c5ea49d393160c3a486c90d112127465e1854100760d2a4e7c237182608e24e6c2ef0f9e0e924e5c5c90bae2c8a4e4c301139a0f724e2c1f10e55270e45989c18f6e22aa168c2d117a925162d68944937f2eec0e68c0f03a526f617183ed079526ee5dd8159124207324dcc461191621724d9c0610b2d1f3e3e787cb05dd26c60cf82ec923f242448f88709353111c05f84228cfb19f45e4429f92e625dc15f829e934b1f0c3df82ee934711d423982ec933b05a442a49998326215240dc7d115fe2b2a2b7cbc902da175440d897b12ee0c042b784d69233033c48c49958efe0c3a4c9c83f05861aea4c8c77f1099261e45987c5115525be2da85ad1651257e06586e292a717342ec8b2292a32a5c54c830e929f11bc2408bc7129b2cf4592494b8b1225124a4cbc705ca215c42480e30f45251e11d8bfd047925162da8b2492871f1456e8ad49283242c44847ff88f21ffa303cbc305ce2ba4227860715d524fe16c8858927b0bec42c493b977624bc2cb8939829e074249bc21f043a0bb249acbc30066245a499c2dd10b124be0f881f50b2d249e0b388549247122424382ec8393072460c81ca924307c40fa830c923b035c48cc4470845245e5e182e50a960d2a48ac5ad0b451b8e14c8285032a09fa353c6a7179116d637185b5178d244e5dd803903ea073a3d2c7c50f49244659d8b24921f00c40d9884a920f2f0c21b49059f3a19c2481cbc90baa05ac26b45b7a04616da480cff9202923fe7fc900e89f33fa47df84f891fb3e547d448f39ed63e12450cf6b1efd20f67a18f588f833c6479647699e323cca3acc7690eb11e1e73b8e8c8edb39dc749476b9c9639823b3ce4b1ccd12962528e3686b7) (q (ReplayFast.packedGroup 6 0xe9238dc1d90e352bce3648c2a885710ac5e9471b8dde1c6a4e2c03f178523d657c8614916f2f0433f8c0504f5229e45b88a71ce239cc7348e5d18510a5e5de8b3d052d0ba610d8b0c85a30ba416848ef978206bc57944a98f022eec254877f138a073a3e3c39b088e1bc43e3427584ea216a288c51111e9127e28888ee88bf117c24f445788ae38a2511c0c11c5523d65b388f4899b2d9c80144cb8996288c2668f26985f132c791450f89963c8206ecfb30a1d036e06d80dc918f231c5de486f83ca21ba545c01515152c460ec81c712c6315a44fc1e10d92227c43840b7804202da19dc33b05da1ffc6174a8f96222f1a306c6d30c190e3619c838d151d067e0a3819e83e307c45dd499193222ef24e4c5d7139132ce29d854b0a9a2eec3e2872893af14ec4eb490f866a243a559c47305f624ca243c1e115650e4e2438392986b0cb42418b7880af2614382898f00ad1ce623c838505ba1ce24dccc3517812676242899c8a8f10cc2a3499f93722f0226ccbc9028605dc26c47bf8ee61efc4214941933e2502227c2e7089d02161db80848eab10043aa4cb194421b545094caf971a2c92656c091021d271e48589c68c7318e435b88bf0e3132ae4b1896105dd04460888c050215317e1508c5e830b06145e94ca7890612141764ca5819a2142651c6c110b1327e36f8c9b91aa277a64ccbbd0d3623043a54c979f62143a64ac66b102121be4378bc680a301444254c9185de0e8c3c98c889517248c5454543978e150c272884881bb03741764c8f8ca60d2a645c0cb01f121be4a8877f10dd32263bb8842847b0a640b3823c8da319943684c8585020a1c1b64c839046205a640c29b0ac12d265a488348f131e243b74a8784362a1a63fcab305dd314e6298bc698fb19241d2444b8896108a63dc0db10a12ace0ed81d7156531e606680d305d92fbe0878bef022116de2db88ee98ef1ad45e44c75987e31845e94c73892e12943418a6b1c112fc60878bf1022531c657b894296d73e64322cb6b1f5a1912542c823150931be158830e98db36646cb812298d7256451c8a0c98d325646244c678c4619bc5e44c6586ca3ca2630cf3d06fe3cfa61fcf3f1e7a0dec5e148fd9e7a30fc79f44f991fa13e262fc05302152e6e51c866b12ed17f62fe8b9b1781317651c8a211431074e5dd81d317da0742343cbc108c231cc3434c5b8536043a62cc19d03420bb262bcaf918ab0e8c5654c538f022b7435d4135941a283c51286a2825f27fc09781350d8931360ba830c9897399473d45e5883231d42f24c49942e31d45064c4792c221c234ec69d048a2f4a05bc571016d31164d589af05dd0e4e1c982d906462a2a61ccbc7167a2c42616c1b7001a0cd40188c2c844b00c41a5411b823604741128570986f0e1c2e686bc986b09ec6008272986325443094c2f85ee0e144994c2d85da1b0c4254c2b8cd21ee63dc8c278c9a0e9260dc4551472012a60cc9a11442283a60ac90715f9304e2ea86ca982303346044c0d9d1209c47434509a03e40843908508981739c44498e728f4f2eec14281cc8f072f0c1a78c2f06991afe5e1853b0d7d08264838a2117861e9a102c20504122f4a0a8c1510f062eea604c09910a11f960ac87e50619301e4838a1298072d9c8004bff920e1c521e3cc2f078d2fee5e4855f09ad137e5e4855f09bd13ee27d8a9b17911bd637a86f305dd2fe60848bff021526760d5899c97ef0c0443b492d92aa21c4494892d10ed2fd61f18c3507c10b9e1738bc297e70bc41864beb87962fcc1e24be985c60c325f2c167046521865e48869190a21825f1c09d07c52f765dd854117b92ab6556800306192f8659f8b2e97bf2d8c5974bdd8076072a35fcbc3064e1afa5edcb3f0c352f665e18bc705ca1b5a5ebcb3d165d2f4620c8a3112b61d3a5e7c6a10e9d08de11d8bf7046d2f3645a8bbc97972f0c21a89d0978b10d45c34bbf840a082410a4bb980860d0a5dac2a711aa2ed25dbcb05087d2ed604e823297671edc41b4bb196c22cba5d7c06300ba073a5d6cb3d178d2eae5dd8151039d2ea604e810a833f057c0cf88548967053c27584b282a305442548bc6974f1bd42f14b9f973e012c5d2c6f106192e8e7948f491e2a1f025d0cb6316452e7e08b8093021d080e70d8e1d0406082c1864b9d88a22e6604e83dc8dc31d243704b91967a15fc5c4c2e5178d2e1e5e182e50a760d2a5c2c1cb019207325bfcbc305be21025bec11b023a2f4a5bdc15f10a92de61c282fb127d2dde46d89c296eb25642044b73813618ca5b8cb6316452dbe21a8bc295fb2f0c1a48c3d06a123b61e08c410785102651c86ed14190c1e48384550812285a02bc319061d015602b830700aa0044181489f85ce2f0a3accbc10dbe2e4c0fe45b795fa23b227ccfe515fa13e228bc5170b6d191657e86448803100444f474594461d6224fca23093d0ee620083b90e8a3a4a265ca230995234651188d088af100422b43bd88020ef21adc3b908020d6a060c4010181102e2008a230772102a399c40107721cca22cc3b90802288c22c8f5889e70ee420084f28ea710041dc875296db0ee420087451d19129620083b90949125e20083b9092d11a620083b908d1040620083b902011cb620083b90e5a399a452c00b1149188628b86208feb145c3fa46618a2e198247acfe511e9) (ReplayFast.packedGroup 6 0x2e340f0877d113e010c26282b917820a6c37d8bbd1792164421f892b1122312422a810905ae02d444f8b1717820a6c02189b5171a312422a81090cda316c60d84c51792077437d8aff15a607843be8bbb0572164421f8b2316a22d6c5b0889105ce24ac2a685df046608e40b781e9014218a4315830d14962f1c28582b10de20eac37883a7075a0f7c2538143037e0d22158ca4b0592181c22782eb1236116c2bb888905622ac216bc66d178615345698bbb000229644438cdb164a00cc665810d05ae1582158c2b1102510fe5e0829b171a185c10d859b016a08cc11c816f087e312422a8c1b174a316a2ebc0a1061916462ec8b230b22185a262cb8d136a027426285d70b962c8a262cb8d0df607740f0877d162e2f0457f8ad31776227c02187f9177a0a6c5e1854d136a00042628a590436221c66d803319962c945e385b505ae0b946238c490bca115460d81090b2e19b41ef830110e225e42b0c7df1a1513165e087f9177a0a6c2a689b5171a177c4638c490bca115460d8c5b10e605942628561136a2e346248a2d0a9a186459788630ef115862b080a1061a0bd437883df188121ce5c68bc105361fe42ef85e5136a312460d8a2d08aa231c5de854d0eea08fc44280a10c322f1c3bc85b505ca1d82262c59707be131425e84b08ec3311c2cb876106191de64da8b8d164a1c9c0a887788c3318645de47f9977a0a6c4da8001171a036463c87a1042e05ac3ba87f9178e186659e8619165d1d8617a83de8c332ef430c88bf0ec120be53986448ec326445af8bbd15ae2b6c48f86191452233c4278695061e1d844174779978e11c43bc482f905e21ca52dc59715760f8c049830c85732f244958b0c80b71e645484043913e2e3437d8aff15a62c5c0ee81e10efa010c58b81dd171a07843be8bc101ae17ec3f940438a9a010c15c8bbb00022ef402d8bc3084e2f0c5e080d70536341c51882e70a9a2bfc1a5884100660d7c52c89e3082e02744ed435f8cda0d7c4b9405b971a336c22382b905ce2f0c2a68bbb178226d45c6842719ce345459285b514b61e7c1ea8c470f4600e402d83489a2b2f0c2138383088e2f0406b89b5171a2c3459185d90536027468389db00960f8c1a58597004a315c05a4ce7870626d45c68b230bb233325d2c0a11749016e02d8cb580ca0442623cbc7029e13ac253404397862eec4da8001171a311c44889291792010c0198331177a221c5e38427122d010e5e08b8d177a272c223830101ae0e0c5fb8ce707ba0fac04c8b2505da2cf40214baf8fc232d252fc14b10ad0436336804f12f1017e1e180890795010e5e38bbb001e052c23a8d03175e182402f828714be043402c8043039d288e0b587f888bf288c22f474594461d12235ca2308d522f651188bc8807288c201440b9446102a22cca2308b1344e04e887b0096165a688cbc70b5a11c44244baf978e2eec68182ed02962eba586cbc916c62c3244fca39136a2e3444f89071a25227e51c8b8d0df626d468a889f12520c044958bc90706344268aca39136a2e346244c5d8daa3172689c6d51431227e2a681dd113e3432688c5d51999343e186859705be0f22686cbc30cd62bfc546897f064a0dcc4204d0b8582181a684cc13042d340e5e382ed0296340a683cbc1083e29ec1394d0597862eec5e081cd170a2d3453d87e48a9b15345e14d03978e268c36286089a033404449887f128d340618788931102251a67fcaff07462b5267ec90712b22e343084cfb8ffe33e629d853299ef02cc05881d099eb2f0414c827281ab0354026884a99e72f2417f87ab018a135a105c03504161e9a678c5ab068133be5e085f9161d33b618082fb05ee2c6c5e44ceb813a316a674c79306a5315657f8c5489c705b42714ce787ce01d41ee4ce58b92175c5954ce3884e0e0c2114ce18bc60c5419d4cdf8ee62eaa66ec3830716112266dc9a10b8128ae0298a2a99072e4c4d68b22965b2eec01d8b2c94c739fc3d787c914c531be3318c829803224c5de4b0f97822c3c6008a089073386c41c8e1c906f3cf44c78f3e89fb39f4722876a89f713f427d425584aa31bc41b4b7792b619a44b94a8590ae05460a88bbc87f32a143c083f8955b2e4c5bb44fb89f62ab205ac29b047202d41194cd9978e117429d80e381c6212266bc8c70c352fee14d823297bf2e4c5ef481f979205b45fd47b381222fc23bdc77b10fe207c3d94cd58f2e210a669c29b13c533465e4856d03ed333e1c58b228aa316d42d68b2a8a9b15342a88bc715ba2eea343cbc1171e1a1a666c09d088e0f72665c1a100551d6e3ad87610cdd288e74f88c71d39030651180c118463842060c0c11c51308e70d8e1d18463822664cf551ea60e2a663cbbd167a186a662cbbd167e1a6c0a888b50c35160e2da85831655330e3e88686991b328450945c7978614ec16d834a83ef2f242e585c683e707dc0f98bd295a72b4c6468aca873b2ef459f839c9983111c0254cbf97920f642b682ff189e211265ecbc3084e0b940304cbb9bee1d545dd8e251c4e29ac704849c99734024541900a8cef2f0433b82768fcf2da43f34cb796c62cf455247f38fe62f0265ac2af061d315e0008a58988703642f18a0c90230e8c4084c29971e118c46b86d31155301657f861496cf0e2c22a8c43171a3122586cbc90f322be442f49c5938a)))) (q (q (ReplayFast.packedGroup 6 0x9ea43fcaa1154e2f523cbcbc90f2e0bba436c97918c625f23f6c281052209ea3abc985061d10965e0828108470a4413b417d978610945e9884102fa108a39fcbc10502291a215cd9718da10ac1864459910221fc5148983061d09d6554873e839719a44e241858eae18ea0bfc34b069e05fc0c240e78dbe039c5de869b116a2e3c28985211442072c60c8ac919b6216c12e851f186d072e5e184590e2a00fc213834a81cf2ef46628b3f0d3622d430d8bc3171e147428985210a46147c51081cb0f8a1d2c3f6885713c2274407382750b1e336a0e5c1cb17ba21b22c3ce330b0e31ca585ce330b0e2c2a41eccc910790ee62c38e3307711956664865486b7161c1ad47338b0e38cc39944f38b0e13ca3a9c5871c661d4a452c5871c662db2252c5871c66129224bc587092d04062c381008d0738cc341472d9c66161c39646939c662292005ce330016390472c431f8d260c7a31dc6930c7533066648f5c994338cc71e4c659c6638ea625ccc91ebd19664ac86588f2f1e5c42f41058ee605440828cde9097199c4b94105820a072a020c0411095311e10d81fc93f321fc4fc4c458dbe283a015c0330055310621b834a90ab052c42a4bfd806603525fdc1510c3505760ae88548cb328845cb86df0cb1061e5cb86df1155060e256818310ae061c2564459978610b44e8440b9c6633242c3840b107a29cc22c48a38d261fd44514be982d62ed25d2c00717a52e7e1c38cce903f175440f4b999612157c1fe4b4594722bee4ac8a108edb1db422f4aeb977600ec5674ae9967a2c92567cbbb0296152c0e5415f81a2251a0a3c15f028e2152558cbc30a960d22539c8fd1e511ebe73587ae93df2e3c59549e58f9e236c45549278296249a4edce5d1cd22d124d8c5d3077d24ee01c83710f05247e6019016923725544ad82ee914300fc1a54225886a089244fcbc1053631e413c47df886a1f7a22ecbc705ca117244cc1a7136122163c387448d7f2f0c18680370d7d21c601687828ca72f1c1728870807f194c01f8bba80f3026c1c480788a8f0a1c2a3487397820a6c63c89e290e316b4424486d807e1c52409c0c501ee251a3fcc2e510811f7e01b83548efb1b744ad8c2a89f3228427c47798cd225e23b0c3e517fa0f9a3a8c2e5094d1bee73882491ce5195e1268e451ce6393c625461f97820a6c06b89e28c330a6c0d18285017a17e413f4607853602f457d45f1829e073a2f7c6cd0a65169651d8a048aef25642bb459b85de311443845918b9a1f8a234c4690b0f355c6ac80d88aff394473284fc8aef28e44bf4561813a2fea262c50f1e6911a623481010ea2360a22dc0db0886338a227cad119422b3a226c72b0c3d10fe3ec884288570174032834e884b1094215409f813e17ba208cbc7061a0b8c2ed43ad8baa2e62145cbe90b2e0a2c18643ab85fe17545ce42eb87e2024c43d42d7978222d40fe428b8d8a0c8212fc15110a5095e79e87051e7d082604e81be826b117c73d8e9080c73cf402b8f3e80b32eec01c81cd00c60164085408781b2241c2088448810b16842cd867e80ab0e141764043870e296a017cb8d15fe2b4c0218c55136e2b2c3eb8b1717821bec01780d901ae11244838a2117862f0406b8a0d08aa034c04e829b06262eec2a68953037e01542a68ad7177a254c5e080d7141a115404e829b17761a3c4f28b3d164a2cbc10d838710da08e41f180b5031a0fac2cb803904be22dc463813506e901565e38945075a04e452c830101a6268c09c8b0d015a31e2017cb171782010c5c68c55136e2bfc56587d7177a095c21f804315fe2e345658b170fae2b4c5dd8bc1177a315437d854d136e0b5c12b809d12a6111c0df838307c61b6434784f507e20c4c0178055118e02141728bc2810b0c042a68aff05d6276c336836512f225cc4f787150e320a2c5e18057084e0eaa02acb8d0a9a00bc4a2809d12a6111c0df838307c60fc41808bc105362ef433b85a5081e2c9459e820911da021404380551472343202ac447013a0e0c1f183f1037e0c04378829b177633044ed893b0ec219b41b28054887f2f1c59e8b250bf61fca1d6cbc3178e0b9442b814f029631e41c2813100be04ea056c0ad046504d644788990269097e5dd825f0bd217c410281cc875700fc1a442eb947228644838d0c84130b945e1402f928a02744a9844707060f8c1f88bbb17820a6c5de8285085216942ef8b25005e2f045dd828501e63412017c57f04120b7450c8a59147200bc5c28b9e84af2e3458b804318aa2bfc56587d7136e1f545e0829b177a0b5c4a9809d0df61a3c36c8c490d221e846358455146e306c4838a25021e04245e182eb164a16d459e8bc705ca23b40df80eb166a2cf43368bc315a62eec2a6830106ca25e43ef879b15d21a5c45f8aeb0e3a195c01f825708990e9e55a8c6a837f06fc1ee42eb8cda2c5c57f8acb0fae2b4c5dd8bc105362ef404e86fb0a9a1fcc10d85a50b3616642c388c707ba0f8c18083650b2e1f7c05a8b0d14520dd425742d797822ef466d87f314421b642fd844885731ac452d42b1813a3ca46328b9d037f31041ef4043813a13145e4892b136a224415c8b8d0df62c5c57f8ad300862f0414d854d000206fc06c8c790892085c5108a25056205bc11985d90b9a2c8a158c6290c560b245258606837f2bfc4da8b1703ba) (q (ReplayFast.packedGroup 6 0xce619c8b6893032f0411180cd13c511664c084589aeb23543e88d709a2313b46884d738b2e21da232c09910f50c7e18f84649a77279c3318d3a9ae322d40c34d6b8b9a15a42d14d3189b634c2074cbc71776053c25680e9039d324e1cc8d6a9637324c6cc4a3d926228f458d4d5b8eda356c1dc4d6f916a0dd26b5c44717c51a0637686809a6302f469840b9843e02e26b4c48d0d8230262b48c089acf1f3c5194d659b321a5c6cb4d3b84b6205a5f1c5cd17c52a9e36a8aa69a4b173410e8d2493071d9c22f44678f9e0bbc33488d508cd13465c2830c8927124c2684831979220c46aa4759978222d43ac442f98f210ba27ec4fd1305112e192844a9a630a140ca842e99d3040424e4ca19e963192646c09710a120de6978cc1106e1f04605888498e73fcc47f4c2d870e08541f14a658de61bd43e78ce88caf02745f742079c36081c70e44fd9cba299432b84fc954334c470d44fba03e13ec81048bd96ca2a9236dc6db038e2a82007c011001e30b2265c8bd0995100e20184ca91a322f446844a38806234218fc31f0945124e18f84929897312c7ba4c6598963dca22bc457194103060608ca088d73a5c2354af39c4e319222dc32508b52b066558ac0940b34ec5e048e591ca2812462c9a111892ace06c8c72955b075c579493b92762f0a112c2251785186610d8618903f207c5e4420b84162eea437c6ed15590ba61748bc08e37071c38d4443841e21ba1f4c3f10baa0e0c221809505fe0fa2545c011151502de00f80b68bcf11bc0cc853d15390a362f3828c8b4b23ac2d247898f6a1e221c6c4730719067e242819e83430e14559415382a2054a015c1a100552ff60a88cd48e8b32343a244ef91aa13ba43fc87f20410e061988bfc832f00e41c04193832e064c17648a5914a1d125fec19717f9348e283850506192256691901e911b223444a8b429a172354455423b846601cc11d457f9cf61db222fcd0b0afd0ee61dc845e9ac71b6436e82ee98d328c46344c878f2a0d4a380ce711ce61c0464346838d061d9a6b0c76b062e1a0a6afcbc10536086c4f14c8d9c8a229250acbc10bf6086c30f43db991a285206ec3db01b92f9e0e88be7039d32ee65d8c649abb1da46974cc19e923302575c921039d06765dd8285033a2baa488c7d11221342e6ad8e7a981f360c0804a4388d2290c6b64a8d94722a3232bc683000a195c1014a1b9b32049c6cb45a988a2349a255cbc71092303c255402b81a600aa2a4ca1b145a285a146c5490b520a32217c2a104fd0a36217828d0681249e0c989269927365c42ec1291a1513be42e8c9309dd03865c780e09ab71f2472e473da03e4084337850d0a161cf2414c92510513566738871f1ce5355e7388e7316db09245b647878e8a1a743c34d55842608341088b3294cb397473d84fd14ca302a6a9c7450f0e35467388e731816093412487bc9a9f2e5c6a6c9591595352e26690169a9300fc38a4d47850209fa63ec6d90dba31f26a2ca4116391d5e79e8f3f106e1d5a6a1c3a31a8324ac58d4a6594ca1a0a5d1c301037d23f666088fd174504ce099812e9a7f0c641864d3d9d2a11aa69dc8b510b934e64ac802e989b019c6264d379c4a319269ac54d15a124f658c893c9a6706745114b7f86d62dfa693c3a11a4d34c63678e1c9a5f3d1c6604d2d967e2c923d3c03b0f4d34ae154843a9a531274341432186d60c82693c09907b934960b387e29a4734148104d218d06394268fc1bf02720c0e37883dd06020c0a68ec8db19291ec6341876a87cf165c1f347918f222aac33e463b8f6218ea68dca4d0cf91c4e1d187129a333d1c6608f6e905b0bdc63c43179c36387410183171059330e46a8cc28e073e0c5b543e787ce0f8c17887029a2f3a4422f4d15813a02d2686c54d089d342e0958bd29a0f0274405435186a22f0a5f6c959005d2da617b885886a321045f683508ea71d4c3a24a0596d22812682c50b0a1a0c3264cc98f13cd2fe65c78942921f3dc47c186711f3102ee02680bb121d2b1659f8ac4948f02745fc483d8f8220f218dc31b146920a64c2886c8a3b2e3466d40e1967e2c9206fc0e101be0d2a289ce71049a39ca073cbbd167e039c5dd88c10a3a144c4d08c9910522f1c42b8a470b59339e5e08b8f0f8a216a3cbcbc916c61e5a25bc4b70ee9337e5c68c1899971e4c4214cc997aa232c0c34bfb909212b42da8bfa992324944c2897495e7071c5794c87911e2f52488cb9711aa22aa0bac7810c35039e5c689a101ce2f1c291851f02ea0364639891082eb05d45c689a11442112263ecc91177931ce36f87f29063321c41849979c12265a553ca39142905d628f8aa70a42111c5e18ce28287050c0ba4c638f9a1e4c644499789e6265a620c6690749228e33088a296db093418642d797822e3c16b4aa781ae2ef406c8bc1171e22d43e8885a932f1a0c57185868cb3265c32c4831841a0844434417582ea0f7a416c82d10620c3a550c65d08c631f4177486997922544434867d124a1e4418749839ce239ea073c0e7130626845c68b24948f2e3459249e1862e0c3a4c1cb3f177923165c6895918b922fe62087189103231445f8bd481cf039c44085230a3e1fca440c881171a268451080d90891220607385230a3e1fcc0738bc101ad1fb63f68bc0808322045e0402d805a0102440c281051e) (ReplayFast.packedGroup 6 0x378c2ec85609c732e5c40d408f979211bc0474993978e1e0456e89928c8725643214df98a9a2b526d7c65d074909566fc878104aa36ba603c427180d38de6278b1c952b1a5454a497f95ee2b2a1a6cbc312e625fc1d28373069938d65b08b22906f34bc41b89851e792dce5b9833a9c6719143388f989c632f0452c8b0e9c172f1c2388bc7061a1b147054b018eb621fa1e9cb0107a538be154805303dd38b65e3853d0d6128fe5e1832f19790f4e51f83d29c571a3c1774e29860224c43b04db197860cbc6d84e278e3a389601f8bc28d3f2f0c19a89348b8b178c4a945bd8b7a1712345c5b50b5a08aa27ac68b0d3e13d2481cbc905fe240a701cdc5186e2ef410d87589617066454e499788d2265a2c3cb0b0b0e2eea6fec55b13fd36fe5dd8033170922865e183271141338e336866b05360422622c3cb120e109c62246bd9b8a1af233fc8c7116a19fa610c44719c5115e22b8e1b01820ef46fb8df5184238726c9c3271b252f9e09c8dfc927b2f9c5de44a583ae36fa1cdc39b12790ee602883b888bf380c5e04051894a117a008c01100a137be45a8bbc917b26b445e46db83b21b6a6d7cdef178d367e4d6838b1b7135fe5b08dae9a6b1b4c6cf4cc39afe2f0237bc3270ded32a66618bc096bb150469a421d891208745ae4395965632a459240b9872a02e23e5c7cb0ae50e861d08223018601ea354c9b70d511ece3d98cba9c472f0c21389349c432f0410d80409c3f007400c8202989f008c00f820287bf17541ef47d781361f5c428424d849209343de47518b6a1e3c62787509c3315345664a09978229645044e17979217543554e158ba6170c0f9442188420cbc5e14e138b2e1d823ebc3bb07c510862108759177910865e18b8d06560cc420f842112ca206c19987d71c05383e48b8bc6839307245dd49b18a760182057c9b1042902b605780ac9a532ef43c088c1198d265e4cb8d28982f0a645f248c9919220d2451cb8f0c1913868139065114513765e484e1182e1372706c0a500ea08d2705c2e30955381e59e8b2a869b00fc1a64da1978e0edc04186c517f51f865de8b3d132104ce3f08bbc825f2964415412d825e04cc09686c4867b11bc2ff833d1b413816214807f07851f8634a87e09c070a6c700ca5904e537fe2a087829bdb37b45e44dfd85ba04c409d488b85f6222a3d3cbbb0a821e9a626c05f189a0f2a372cbbb11721edc3724dfb9782136c63c8a0a9bf32ef43c088b3052d328e65182ec817301fc05c4dcb9726372a6f9c451021537c621a80371a1d37be3c08b3d107d1fe65e1853b0ff137b61798cd09bd70e1416c83c895cf2e3457b895915a5005e00b80110ad217341ee4a9795ce2a5a649c455088e28420a6c0d7088e0e6414d8ccd19260274025814d1bd302d418647d383461f4c5e04d299c122eec6fa88031a51379e10d857c9bcb0c0449883e09bc72d8c2be4de1886616cc17283ca823b0474220810e9bbf2f24582885e9bbb2f1c18682e10bb5145e47f85169bb7115451883e29b172f2418686c51b15182e518860a9bb3246c2044dd7813a273a6eac907089133665e382e519b121c65e1857510e20bb25edcbdb177937166e28bbc9ba705b4154823e889b2fdc2264dd188822f4a6e7ccf70b2d373617785e31121372e4d0833e8e5b02043964dc982c236526e3c5e3196d37162fc87589b872f1c29e8a5f94be2f1a6e0cb3d165d2ec65e3853d0bb51b5e02f86d691b305443c081d084972cf446c40b7816e090c1258bd291b326b45d8458d91b216326dfc7951acd028e01e8bc48113231c142871480db022403683e280e3028c03883e29b7b0bb42ee805196ae01421e3c3c707891cb605283c70e59298e72789db1cd6298a6ddc16f0f3208ca6dcc01f0032024c2cb83e282eb2ef446081749b6f28c44ac893112e51cb605280810789117e23484011c2234dc728872d08be2ef26dacbc905f6120c40f4d5b95ba2b325f3c7331ab5229672e88a490ff21fc80f422d97ce2eea115c5e3171a2c92101c20310062eea07bc22d04560422062c0f7018a08d26d9c1610fc536c65e18427170d36be2ec809d0de11be65c689ad0df124661c189189b5b2d846414dab8b2e2faa6d4c6ef15a9369e1f1845512e5369605980e504692f165e28bc28be32eec2cb892f0be1368e2a58bc2942f2f0414d8a5913c51bd62248a1712aa1bd2576c54115d9368629e8aec98e7198453c8c732051226644c85410a65367e46d89de81c7038c42b4397813208ca19cc3970671367632a88e29b370ab41df4d95833227de49081ee85230a444fb4d9386da1b344204cdb9726336a6c8cb3f1649137e5e4816d09bd21160d785ff0a6505ce0b988449b1f2f1c35dcadd0d7521160a088449b1b2b6456a4a799792402c3118a78835706cc0d545018a0216026c3c2a91b0d33ce5e485c919e5361602982a91b09362e0b184de98e32e5c6384d898c960bba638c95918e117162e28bd29b0f172c0b682328def150437b47b38eaa200c69b478b822e1eca3b7c78b0edd36162288a46835706ac17649839c8a393c4c18bbc9b03045c6564d7f916a1b7c42d4d7d9cf611aa691cd991b2e049c691493d927a0bb2691cc6d1a462c6a6bdc25d03a5335e2348cd69af32d8c4f74d77910a1f245de4cd78eaa34da3d3c7a717752da64df8bab19ad))) (q (q (ReplayFast.packedGroup 6 0x4fc0b78799171e15842ec85951c0e2ef209fc0d715f21f445c7809f083200bc5e3826b04ca034c066809d075604fc3e88b8f098613244918ca70ac20d045248d78827f2c3442f85d9015a31e409f8139173a2ddc4ac8643188629342b943ab8c562a4426184c9045f2d8c2b0409f977a00bc5e380bd0d8e0eac04f8b8f15f21f4413580d9167a321c45a8d710f46232c46e8bb501ae05bc31586b713a61c5c1ed8a11045e178a04fc825013d1c264b2832715950eae5e48825013f106417f826b01b2035c06980cd08a20eac4b28bc316f20bb418a8cab172e1f444db83db13962fa40df81870e12027a1d5cb97141a0e2c1d548258fa22bfc06b80d3019a2e5c4ac8d4f16ee2f0c61a82ed062a310a12acbc7177a2cf45dd8add132622cc12a4413915a104a410c2f7127d1e8e2ec85cd165507260028023003a0e0c21382df1a1e1e8c5de83b70b6a22d4157861b0dc2054471381c88a9b00e40fa81cc81cb034407281d0889f15342a0844e8ff72b543cec54d15c9106606c80d708310906120897c8e830edc429473797260cda20ccb9712b21062363cb9315b622ec5128b3710691a164ac8e388c5f1e043fe458380ce1e0a25bce4512790ffe0f981d2868f17642c1402f8fa2034c01780cd13462f243ff8b9705fb25644bf41a19776152c0d08bba810f165c1e3402f972e00ba040c7fb0e0e214a017c26b01022f0c06b8bbd010e033413280d9179222d4017857502d624443ba402f81b2259401789650831021e06b8dcb0102259406b80d904d610645de8bc3019a09bc1308347010203345e18ae7064e15d41358265010e05ac06c8c9b0ee9021e0408bc301ae2b9c61e8af712ca03645de831505ca22d4135826513861edc61588dd1196310c2f18e03145a283c043894515d22c9451288ed14be215c59a83b702a2029c17e8825104218943cd8b8116490bf6429873707fe34044c2892505fa1a121a3c6c71776152c1728965062a2b3c42a814b00720d1c67b878f0b2e12dc59289b7136a18bc2f146c78aea00ba327c7d115f22b2a317c7cf039512de2d6838707950bf64038978834307c44978597007226fa070c5ad0af5020607082fd0b5a30cc2da8b97019a034c135826501b209845e18081172e09bc135826501b2068463c8e1b02d6326c3ba408197921be45928d7913de0e2c2ec8e3b013a02d411c8081172e2c944db89b5062a029c1158cab1622193c33489cc81030bb44998959196612dc64983cd120e02046f544b78716367c1f183b117cd0f5629d8ae4829305245bd42fd8f3a035c5cb80cd01a60384137826b04c225642f28bc305ca12dc6598aad17760f545568bbb17f22f0c50980d7172e12dc659826f15ee098407082e512b2179406680d304d6099406c8437010e28443488c9319ba26d4231897f15aa18bc5cb8cb312660c04586830105ca027402c8d7f05fa217c527816f1092251c3968d048c5f31e4363831514be2b3c0b785e3149e27144b6862e87ab0d4403083d517760b9452f814b10aa074c67b8c4d07162ba45de43d585da0e14499874107aa165c1e68bbd1afe053c3c789ee955b2f0c5cb84b71966038417280cd01a609ac06c8c7110ae05447338bc305ca2e5c6598c7110ae1f1418a80a7177a35c45cb8aad176a1712733c2ed070a1b5c0438aad0f96178a70ec6a3143a28425fccbc3172e12dc65982e5019a034c138826f04d6068463c8e1b18e22b9c42484b919f512de5e182e501ae2e5c4ac85e5019a034c138826f04d6099406c8bc9034231e470d88b915fe00bc4888bf90a7633ec25b8848953b14ec54e4e1b9776288a3cec27104d61e7270ccbc305ca21043fc8e1895a3153429d8ad08103020409d4b7d8b6a16b41ca4a1391462ef20afc16102bd260e5e184350076245a3cec5ad070e1e7245fc53b0ace14ca3cec5cd0b4513de420843709ed1db671388be89ef2f0c1a7803f0f521c5a278ca11142626dc65540e184d609bc070826504c21e745cb89a1067d0ee62c38e450ed611a43d98983177a1db41dc85131816001410140e1934203845de4413919a104a0aec14902b90e964b183a48237046c27884f716f9225e70e8e1b1ce239cc28988970d9d398e5e18541064e24ea730c14f06191a365e087c50d19332e4fa8cca8b23059c2c84b898b6a2cf45c488ec9b5b36b45e441c383861e3a41bcf311a5e20dc79f497b977a2e4c1e583c7120e0edc50888b506c2246a063c513018d1bd64b2832f08110b1e4b982c712f5103e20789070de9397e5dd8bc3006636fc3f281cc8f5702fc06c8a0c8bd72f242ae84810f5515ee2e4857a834f069c19a85ea9cb7402426a900a818f302c00186fb0619004606380310021197e29d8af90cbd27860508234906720cc4f0820286832be4568428985120d0232fc54b0a9a197c5dd459b85de24a42cd418f978e052c23a84ac8317040c0c5818f17a539661f683e09caf10a459342e3978e0b8c2748bfa94cb29944da8ae89c9b17241c38aba9c970e1c5924e49967a0e52045c07d01162142723cbc908de157c53a86ab1b1615c4721c047068525be2ec896e908b0cbc4224e4188a61fda71fc3b706e901be0fa8047023200d4302806e9bd3155c2b28bd29aff17645b18d7f1b7237a271ec5d508de0ae2363c2ed0ffe215216ecbc705ba1b1a71dc5b50aa2) (ReplayFast.packedGroup 6 0x291c32b8c1b03be03ac0ea8d0f171205446198cdc8d43256436f8b93177a1a843df874e98671c2c30d4c31820210023d2cb8f0f491c6e333871a92bf10043d984f512be37d2615c48116152fe60b68cbe97b7045c04180f8979b2e4c5dfc8b30dbe27025dcc00b114e39147294bad971e2e82410c38510412e066558ad489b33fcc5308ff482e713640b98348914b2ef434d8bda8e671ccc45242e19166339a0a1cbc305c2050c1a7422598a208943ff4b7b960a31ba59bc8d50d0d097e1db825e914b35dc452422597860b941124b3397561c9a4abc957162d2c9e5c785508f7b31b450d87bd0e8508b60a5822c9353165c5fb48998aca0efa233cb0508cd10a621489a88c77014c69540e79776039c44c45178a2e18ea562c29b013a08e2046c07d011a0e4410c8c7a957b02f414d878a89a30e1c6d542df97760b7c2a084d0848309044b948fd91fa34ba553cdc5186d2a366188bc880e3024c0388bee80bb01745dc4a8981b21b7c1394a7d85de1dcc6654a538f32377a527cdc50902168a3e0cd2f198229cc3e04a2384361d645de4a138c42124a4fdcb631b810be65e482f919a1101e17680331b790d861db806b06c219fc5de4405880e10140f949ed8182115c1de84011c12290c6fa49e1971a2b124cbc9890f0525ae180892b103d22fe19381af117d23863248dae87ef2f240b284eb07ed22c652c8a2305d9226e2498601063d018e6cc8d9718da1d7c03147df978e0b9429d846f01c6176c29587de8f27007c00c8427164d17463c985d09073084c6004725977a230439247fb995a02444f04545978e152c1728a5f084e388c2a286d68e2329646464709886e109c5a246cb8b961b2a37ec2ab077d193e3278df711822ef235bc5e316e10e5e2ec8b65072d09f60ca827c8c9f2e3435b86fd0c9e1d645de464f8f6611a46b680bf0bfe0a6c3278bbb179a2a2237ec6fd135a2fb237eca390f6611a46b686fd0e22256450c46e58faa258c55e43ed87160fb43b043e587160f941f846b78f6611a46b6871112b218f233bc1a30ced18f631e8aa68c8f136c2fc86468d5f2564546468992b2293a327c8c1177913d67048803142512965318d3c889f17fc4d0833e85270a4c6a344198aa6156c5e943cf978e11bc357426f94722d62135cb63090e1d1a132c9b709e902963e880a51ae22ef2052c8d5014a2f240178af90fa22e4c04f8455083209ac13285cd070e3454372825484cb113c20c80a51792027405e889b11ba00bc5e386c715f22e4c04f845504d6099406c826f13f627b44a98b251b7606fc180862b14a61adc4a884a50d121c62137c0a5179223540178bc715f21f445c98bc30e1209bc135826104ca193c4a18df917760f3c1ed88e117791b9641c83e6889f10640528bc911aa00bc5e38af90fa22e4c5e1809f04de09ac130826500061b94227896b000611544fd89531a2a22c43fd8b2492d7250c1ed8bbd11c310640178bc7167a027c22a88b1164a26c41c583e69177265c3b548b18b9a22c2039c09500e608e2458c38707cd20e67318bc30fa229f4384893a8a9b15345dd481b916222ec5ea47fb967a2ef23cec7d115f22b52117c5d9045d17a665a8368814b2e5c2f4826f013e09c4052896b10361e741938bc28f3b2be43e887fa8bd317a420c8bc3064e34e22f4c27104de20e43e886850f3a190a179cbc905e613a426e454f850e17a42a78cf091bf237c4708a731e69010e2e4804285ef28e4495891b12e5005e228809d05ee005a24ec46909392c4616c8bca95f72e5c5a24ae5972e330a556c3991999281636f8a0494fb2be43e88d0c89fb13f468b40f59776017c1e1892101ea0732527ca8d15fe0afc5cd4a4d98da286c69f874294932e5c3274a139c2234da0a0c1411cb1258610a8bea894b25842528caa90b30cb442c49a9884226a24e0c8d5138127365e183350449210e187898f0ff10b7618a85d106a6210c1768bbb02a20b724d8cb3d0f450c86011801d064126560108023003a2f1c2d68e0a930b0ee478e493396c2266c59746378dc218da491c48b08f22eb42be45c7978610b42e3486593622f0a40ac81510ca205a1eac32707a923ae57f8d4c91a739a473f478d91a623ac5ea477b8f1a1dea41cc4191792034c0668ca71a71029606980cd194e106469c407380e602941f1477f97922be4309409f813e035a2c1caff1929027e04f84191a710f3e2a080390b061ba204fc26b04ca248c04e809f1792304c63c8c351785027e0178bc70832248c04e809f060209ac13283cf0bb22a0453e8a7f016a08e4492877f172603641c5895914191dfe43b8597000630045de84c3167a22d434a877f0e4d0f3e5e38b931072261404e8bc7132a0f3c05a8239124a165c0018c01177a130c59e88b5126526565c98bc7013a0c040df85cd1c0e2ef24c2cbf70b9a381c5de477f8efe2cca499c695132a1c9a412cbbf1049248e06c8def122120e61c38cce906720e441948ad8706384a0facbbb03ea00e4374485592c608aa412cbbb0a821ba41ed80390b2d030e5e180c30d8615d416c89d08e2f2e5c57d46a9978615d449f44c9916a30a409fc68f0d51027e20c8bed027e2f2404f8485090631e2261cd6f17790f6e0728cf7128d0eae2e6856080b72be402d43418b2e0c3403683c68643165c16f8320827f027c0178bc704d6)) (q (ReplayFast.packedGroup 6 0x29402283690876013c228809d00922fc40948bc30a760ce42fc8c1f04c609b41b4809d04ce029421d8049177a11ec5f8866d0c021b7c1f483150cda2eec567814b007e1e3c59289b7136a178c3e783a482530cec5b983890d72022c4578bbd076e1b7c45a851b17860c9c29d82e50eda04a424a836f0a0e0db228dc30d05e20fb45914507842a091e2e18246892b2f0c29d87f90f06241c6a4436991462ef21a7c2ed0ffe370a19cc0a5177a0ce410b8c2504320cec451804f809e10ea19cc6df069e114414d80a5013a04243368bf100962ef45c98b2b008a2f0c193853b05ca1be43e883e91776068c149882b050e35d41b485d90ba6170c4a987a306da0cf44db83fb06721fe47128847120e02221fdc96313890da6228836887d32cac02286f9013a11445c98bcd0c6a0fa44b187b887d317141b4cac5016a06fc0508bf2869f228c5de433d97860db41a74339971a2c8c4da85e3074615ca123c2470a0e1782085cc3f1079036e4578b22808b2f2417f855d06d211bc1fd83e90d8a042c2f486870bfe1754557816f11d6240c19e8aff0b06347415387ad0a36125419c80db008a38023d6c10b17920bfc2ae846f07f60fa436283690bd232f434345e988a2012404e85e88d0f0da45e482ff08de0fa42ea83f7178614ac67e87f8808b06dc0224369864e2f0a085cbc117920bfc23783fb07d21b142ae87ad08a2012404e810b064e2f0a085c7d106d2019408582a70d0d1eb65e086ed17261f443d64b2b84362a9a19ec7d10f762f0419e8bba87d302545e485d505fe0fa422881bf12b22e342f24af38bf211dc2994abf843614745de4ab7957e2b0c55b864288bb05443c08bc70b5a1172572cbc316ba1e0a551c1191c8511a62348d3715e6308c24e4a9d9c8a2ef409a87c70f9239743d84a539776152c5b44405880a2482523cd3716060402521c79b0c622caa502c2a917510fee5e4855d09b903263d380c917b90fd621080011232109c5e141f392420fd41fd81f293db24dc6c345a98b920bfc2d4484b838e246c42549e18ece276a37ec4530df926be22a8a3100851076029841c88b311644fc495f946226bc506493d977a1a6c5a581749223157c6ca48eb97f22f2246fc7050f05236e1d58775054e1f4423048c997261b7c5e748b992b22a8a080c1011a6e2bcc6118ce8916330c47088af309ea37dc6744693977637d44018cd680df1a4c03740eb80161d9c45389db01d5072601081c8915f2d846bf435b98620d6a454cf4d18c920e67a68c4a901f30bc46f47df985e3cda287c50f11bd11ae73e846a8f8f39f468b445788ae3952060c0c11ca51d9e0608e548017030400545878b0e1d9a3b5c5870ed51d562c38e5088d311a43aa440188d21002080c1010ea91c4e0eb81e103b62be438947319b262f0a1b0c06906c11aa619387de84d72e3413544b7802a1aa2028c051096d0a7e397866b0e620a7a09bc13717cd15162a28bc28f6b31644584711801a1c4217bc1e105ed1ece2378a9c881f2e3c207459b9236166a3a8c751178d1e96028893c8f231edc46588af11551c6e3e88b368ba31ed42e843e5935a0f92373c9a113c11b6e04e8c80889f2e3c22746a194a62f221f6c9ad07d9052623d81b5029119de5728bc08c9f28145e042658dce0992214c3830851180e3c88bc88b8f2cfc5c4454f96fe2f0a070c38701c112961528e4086532edc5e440118652004223ec5d91bad10ce0eb86da85c30b845e0440381a60cd40db802c864310cc2a742d985e20c8213ecadf17062894464422983ca20e20efcb8f15d100c678a803082b32bfc5cd406f914e01ba09fc2850ced03ae69e840280df12942014031806237dc1de80c101d601bc2518e8911a200c46fb83bd018239147298a63197604046c1864f0da62442075cbb9094623447448bbd01d637dc1de80c11c8a394a075c9db197604044518d8281ab1f44475406f806237dc1de80c10016229c7228e528063035406084010202360c0ef803101aa030420080bd077a37d414284571c122ef446080eb1d1227b413e84a3172a01bc0808d8314721df436a8bbd027e1d3c0f08a7c80df030420081011b0610d41de8df50076397410b8219177a391434988a900de09bc34789650e96383a037c0c1080204046c186d5147210d43be874f0f6a18d45e482290182115c70482a1077a37d40ca803b0a8215d403781591aad08a657f89591595077e5e088b90f6e236c3698b9708f900c606a80c10802115c70480bd077a37d4142803b085a00c45de81df045204044378d82845309f457f87bb16ba29ec52c834b05b1077e3018b97148504fe080813f1b0503ae0608401020221bc6c140d58016391472988a7094623447448e8714c603ac06a8b971d11035606a81df11721b7c4e041df9cba39a473f82290a261bec738842d0b8e00c40ef8bbc8b8f1e943e28bc71a6a360c08087b31bea00ec1998916845313d469a8c0f0801089e4ae871a83bf0cbc2ff8299019634d46c181010f66257c6fa821714b208a4113803b0f8e39242e38bc681ab17ec10d895f020234d46c14031806206b419880d481d73a245de88b31d0e2e4c0758e89177a21bc6c140eb820210043d984f51bea1edc437829900760a140ca80bd193e1b7c3be8dcb1cba270c734880f101210d473f8b5d0df6144c3508455013a) (ReplayFast.packedGroup 6 0x16c41a3861b00da0544222843d07fd07964068d70804739cc1148e708043008c010825683c7078c0f287568427084410987568d7b006400d82568d673c5419d46a19bd21a362d889608c8b2d8c7034495892a191227ccf670ce213e2343cbc3007610d4172898318762ac22dfc5bf0b4519fe379895e8ce708ec4fb465f9726178c507461d854200bc1a146178d062a72307c7c11edd17be7088a468bcb2e3c72445a19612159c4be45998552299a120ce5d0481164636f880d116a2e4c40288aa8af7115451c8a668a7f2e4c1254527977620045d945159b920c32289c5970795101621384048a0f38940ec44dd8b62212223fc7c51b1902060a8808087eb25641fa4461967a22f2225c9b10b450b8621a807f05c10cee78e833a880b0b942d6832900be1012120cd2104811036690868287eb2e4c2f243df8076389a19dc7df06750ad622a84471891020615a82b701010f16197842712390d3e5e38bc305ca1a7c1a743c388fe297a185caab1639066e0cd830a877315d4299432985ca16b41e5430b832a330a182c54d1b9d0b8617285ad07850b464298727076e2e42161cd83020239147278e65177a0ee42bf82bb94363542089cd831e2a2f0c650833b00c62612048c091022e044a155cdff17850a9e4d38b3b138d0a564d08b2e84a70e3c213844a84a320f437d851304ad09263ad8c670ec621fa120ce65153908de1728354843f11bc6d641d987962fac1e283b7086e22d438a408f9792157c04741d195ee36da0d9c4551462027437841a592ca115420a8a0c831b2594483840d141d06061c386bc82f71b1418682f509b905361118b28819f12743d888851e5220f4031840a80e7086c0a6829b088e01ca034c3b700d619fc30740279786009c6e28069065e3082034c0e7178e11dc013800103b207740f080cf01ae2f0436f806916c62e3c3468b271776370c1738dcc80d3009c03480011a4a033a0b8cf1f0ed1041e099886881cf009c5e18427065e37140738b93004e2f0c213832f03c207642f180691b8a00045de89fb1a4a2462073c38f17822472013c0691b8a00040ec81e10bc6009c5e081af043619cc0738bc7171a31e45de89fb0b21039e0138bc11655009e07381e103b2178c36f89551726283422a8dc500d207746ec82a917a2173444c809d08921e846e682e7000224241c38db917c60fbc1f58bbd17ae2cf45b181071786241c22a83351a0e009c1a58a250d9a275c0038a9305a1041e4f68937060611f46d983050b2e094c001804711262814083825081cf2e4c36f8bbd178e11dc0f081d90bc6112448381dd1b9a0b9c6e28001178614ec0b885a10436163c49b821f066a0b8407386d682e3371461b40ff866a06cc3d940b38ad215ea034c0690eb22ef2034cbc302e20a6c10d80690b9602cc15e82bb0902371400080ff163e2d842b086db013a304c26a84d318f22ab42528c4908aa28e462d83df1a4e0604083818d165215d42f740ff82e20a6c10d80690b9602cc15d8b051256371400081d903c202746dd823304721b2c54884d518f20b0c0bd89730482338c60080ff178e29545288447070e23242838617118e2ca438783b70e2105ee22a8a31037d05c65e1806901662d8c3cc8b0512562a4415e82bb01fe2f1c5288aa481ff0b9c32f8a571a2102ce0ec81dd03c23732034c171016601a407f417183b207740f08dcc81ff000410d8dc502e2141c4638b2b057624ac58280b104362f1c04e83ab070e05bc5de885f0c562cf407f4171965605c445a8bbc82e30aec4958b050162086c6e28bc7013a0e1c1d585cd02de168c42f862b0b6a03fe52a8a4b052e2a3c001824108aa22ba059c759177902c65b1861c80d312342ca859f1b8a000403483290162255c36f8599091a2f0c39b86df178600040ee81e117262f4434340b1978231e414d87f30fa636ea034c48d000201a463c8759177901a623b8bc703c207646e2848d000201a42f1892b0f5a16542ce894107ea2f0c486809d0ef2167c2c480b1179207840ec85e312561de400089070166241c04c885107660f8c6ed83070d662c7c5e08ddf0d42149a059c7b917822ca43f940b191da0f2c1db83eb07de145436f8b9311921154181830b02f602c41d58d1502e102c607f823702de02c405986ff054e0aac14a86cd03fa267c23088c7034a074211bc2370492130a07fc455178602742cb817100c2306c11b85370a7e0aac07f8c2c8a2b12042cc85950b3e2f043d68d150fe6165c28a80608fa7025c59447ad8f5a2f223dcc1e103b2178c36f8b930891149e0b783aa80d32f0c19a8527091a00042cc87b90b3e12045e48477178e25042468bc30aea026419781e103b2178c48687790b3a16542c486df1726232437a844908aa241c68f88ed061601a45de817b17ae1d644fd80b5045e22bc5628171008e03da3dccbc118f2117a3d6cb630d411de60ee81e112351a1e21389188bd310d42e34055871201522f0cb8b15ea1f9a280c76b0f6231b455042018402140213ccbc10bbe307c13c451b8ba61292283cbc1113e06d445b44f5960a1de2271c55f09c506960d287d3177512567bd890e84af095c5e143e988d213d46fb420985fe1754228820886db3824458436990661ec219dcca1115229cc798433980220bb2094c09d0095012619c85f904da099c2f685f50c02))))) (q (q (q (ReplayFast.packedGroup 6 0x2bdc4ac821714b215d442c8ad50a661ea4180858b15be26242d0417f978e19dc0368123005e13a4223417d8cee00bc5f686e304321b8c10b808082470174437806d0cee2fb403c8bc704da048c5dd406d80ba05f45e3867717da012402e866b12b201b451c858507a622d45c98b2b17860b9457b8973125605fc5e3867717da012402e8a390cd625642c2806d0c9a2cac5e1853b15ee25cc49282e519b622d42108a3f084e25243a487c50d161dbc421417f8c2210241378a1d144a06944ea89a50b161dcc4668bd513120b3c1658c151c4a1ff20becbc70cee2fb40248a390cd6256440f830115fe25ca08ac9a118b901b65f68677178e04544ac804900ba28e433588b517262eec57b87b312e605fc33b8bc717762f0c2a382e517da14f45958cdb172600bc0d784210a8a211421385b10aae1594036828102f905fe495826f13c9045602e867717da25645c985ff116a102413789b513c903ce2b2851a816f14e42d984390511017602e80b7085219dc14c8bc7005e2a8c5f68dcb02fe2f1c33b8bed00ba02dc2148dcb16560a640178aa3172603cc08a8bed178e19dc02e802f016e01e45dd86e3042e02020bfcbc9103e385c2af85d502da362c28d8559022e0f5a091c927010102de5e3867717da017414c802f1546027408e85f50bda048c5e48e170baa05b46c5855901060fc405b41238cee2fb45e3844f0bfe2cac02e8299005e2a8c5c9812301e618d40d241238cee2fb45e3826d00ba01e45dd8927010103ce5e38b25089225145e1853b05ca1e4c25880e301e502063e08bc280bb02745c98bc70cee2fb4024802f00ba2f246da881f1c2e157c2ea816d060229d42ac84df100202043e2898703ca2ed445c87e714b102065e384e7005e157c28d8b93035e2eec091855f0a36175404e8299005e06bc131826d0bda18740408dd28247256409184411926241c5e1869f0a8e29641498bd28247175414c8bc71a0e04a415c83890f690206050824319d611044ff4047808e244202ec05d010218d40d241158c6a069202ec08107162fb433b8bc7024625642c88b2b19b622d404e8b9300922eec29e8af700ba155c2b28bc305ca151c0bf8bc71776151c17285650aae06bc024853d15ee0e2c4ac809d005e0cb419a8a59124e0a4c2ba82150e22022c39b83b70b862fec6f481150862110449086570da621741ef417f839a0a0410a87370b860d1c283817e839b0b945f68bbb0a7a19dc02481af039901765f68bc70a7a02041c581230cee22d404e8299005e06bc28d853317860b942a38335065a296449382930aea1c4404583b717f604540c6830d0a32049c02e8c150e3106366ba8812822b14140ab84ff1ba20fb2040cbed0cee2f1c09189590b222cac66d8b93053200bc15a8d070252166408a81ed010104565e3802f12b22e4c15a8599053204a46838945165601245dd853d022a079c0c681af15ee02745c9829907062eb45918953045e1cdc11a825d01ca165a0c6c449120e1ecc3fb4081978e19dc5f68b2b17262c9459a8b3912b2336c45a8115031a20042248a0d0f422bdc51b8bc30f8a261c23f878f01022f520c6c805178504565e3853d172625144ac8b2b013a0a6401781af0a662eb4210818d022a254c0ec8a591a29048e33b8bed0bfe09b42fa85ed02462eec5f68677178e20042f682630b222cac66d809d1726012414c81af12b22bdc38e838b17860b940e6471d92b209b42ff8b93178e00bc50682b51646306c3d988ae834b26dc5c9891b0f85048e5f68677178e20045958cdb116a2e4c017812312b218d43e14123978e2cac14c8945164a11244838bc305ca1e4c3c784b101c60edc0a888530fee0e2409183b7034a15d4094865702ce01dc18680050a0a13fc680885d0e39048e5ec876d12b2048a38ec6510e391fde5e38bc305ca038c1e586d70b2e069409441d997262f1c4a28a0d18362f0c3d9859705ca31120e6c1a10e6e0d1c1e581d90862389470a81cc8b9f2f1c0718ac682ef173c3fb40f3810603cc186817718291f0e36f89b7136a178c4ea880d0c99048e15a81228c9b1f0c613441d8f8a19341354407883a0264203480b89b60382402c53b1089200629d8bc28c3b2eec18689210c39048e0498123021d0f5e04e8e47023a195c1f8808307ae189c21c80b689d30e0c2108ab889c711bc2ea82f509d2138a3f3c455101517a62f48b248cef1f4433b43cd879a1cda3efc58515e21a8a1b4c36911091f4e2298d9a8f0f30fc63087868f8315d44c147b99ab222123c9c5b5169e37542e3435193fa2f0c1728421084e2d3c3c98351128a015c50185848f670e2c1c4838519ba251421b834e8f5b2f1c29e8e3c8ef32f0c2a087698e1e1cdc1d883b5032e165a279c13509e61d9650d87638a9a35423adc83d00461bec58e461d80ba26fa2a6cd990eca365a11fcbbb125e153418281d30b2e034411f44899cba3ca47bd82410f623c7441b8f3110723e1c48241478912051a093c047024e18723a4c7490d2a1db20cbc19717851cde6f28da68e1f16144bc845517451bce6f382d305a11b4e0e78a53198a16d41e5464d8c9a0e92365ca5913b9186e7128782887b1f4468543ff8716392a114ce1d168507c650e8b4283933c7c79888fc80db0b945dd854b07061b4c45a81c9034215340f88a991bc2189c3cf830d0b6a) (q (ReplayFast.packedGroup 6 0x2e4c33b847b005e01ac1c580551a0e256415a406b80d22f240358635034901ae5f680710cee01745c98bc3078a0b9404e807d0dbe2f2423b8cdb053211e4628802f12962ba44a984490112259403580c502c2129c06882348113027414c82b51892341c52c812a80fb2f24034859100ba2fb423b86df083901c65f6852500b901ae5e182e5120e27c4432894b0a2501a60388bbb00ba2fb433b81af00d20a1403c806b17862f7406480ab02a615d40aa8491091e04945e5406b80f22eec23d808080d301a4038807d0dbe2f1c5c98ae9136a22d44db89e480d302244ac8677177601c4035807d17862f245f686df00ba1644024802f116a336c5c981af01ce28e44ec8611143236c421083511c4600fc03487fe81132fb4292805c80fb19dc03582990b222f240388b9317da2eec36f805d013a01f45e18541015a2fb45dd867700d601f42c888b5179201c466d8b930dbe0174017811501ce2fb402e847b17762f0c33b802f02fa015408a83c5035e11e452c82930a8e1ffc35c83b70626150403e80f30532164445a8bc900e2162c5c986df0e2a1c642248e25024e26d42f887cf1156237438b809d1bb6022459c87a2815b2f1c59e8e0715d226c41ff8b5b015a073422a809f02fa06244838a2513e21614072847d1a2a063409c813d024a26cc43b418d978e2fb45dd854100ba19dc0d7848f05da124435c8155076e054c2618913049a1c7a0c4c44708aa1c5a072cbbb0a82027414c81af04ba29640fa813910ee165c18280e48283153416140e7835e11e45e1817d14b20a4c23d8055078a151c3ff808b0d7202740798299143a28940958959076e2f0c1728541013a039c2da8551068e0eec4278b5b08fa379444782c7148504ae22a89eb183622bc591411597da149402e407d814a18ea035cbc900e22e4c5d089b509922fb402e807117922e4c3228bc708f6314433b802f16c6248c5cf8de3167216d45d08591116a162c66d8bbb0dbe06bc150807d1786101c1e282e502fa151c176858d013201ac1498c1101160edc079808912b2039e5088585120e26f41e58197061a0fbc1f582151bd20dfc100408988aa32744f58c1b17de1c5438c86971c4a04ac18e8af10be22f4c2e1873680d7097403581a1078d01f65f6852500b901c633b80710112039c02e8bed1b8a11dc33b81af178e2eec36f807101122f0c2a08299116a2e4c2cf859d0b2a162451c8189062615ac04d86b902c20edc1b0807d198e246c0a8811512260c342cb81410f3e25ea0c4cbed17760174360817c811319dc45a805d17da11dc5e3859f091612342ce85950b122eec36f81af00e631e404e8d15139e372c5e1854102fa0bb46b48313076e130c663815112262db42cb81b3028225ea038c8b500ba2fb423b8bc7167a2f245ef89b7136a30a402e8bed08ee2f1c59e8bc917be26dc45a8b930cee06bc6e285910b3e122c246859d0b2a2eec36f82a118f210bc5e18541080e05f41768d690b1a02641db83610986331c48d815100e2287451289eb145202244c5858481cf28e404f408986ea220c43e8bc9175e11643ef883080e32eec0448c931c4a01c43788aea80bb2e4c02e80e715ba2564602414590420ce2091c975193a25e2073c14500ba2fb433b81af1776039c5e4855f167a2f0c2a08533171e0cb419a8ce51aea2f2414c816d14b2027411940e780ba2fb45dd86df028a25640c48b9317861bdc57b8a3901ce381c335856f12e629fc5c98ae9136a26dc2c583d3167a118c3638123082632244c4832f04560fec57240e7828a19dc5f686f700ba2e4c4d88af712b2164410d80e7070e112c264809d1a2a1de20c4cbed0cee06bc0a28bbb17861bdc2a08af701e6027402e8b9313622cf44ac86df116a07645f68677035e05145dd8bc30dee150457b80f3013a01745c989b1054225642c8821b070e1cdc2d18189031a02741508261047d06364158293050e1c3c1f5892f042a37a43b4837f031a16020ecc6451c0e2ba466d8b5b0716073422a8c93013e28940be81d917da19dc0a286f715ee256410b8a59096e16441e641d993ba158468a89cf105616440b787690e5a0a1c39b870f1aaa07cc2cb871f00722cca0e6cbbb0a82027415081af07c607340fa82610251073604e82a10b2e22bc0b0825d01cb039411a41458cee2fb42fc805d0c022ba44da89b7028a1bb445a89e4828b01745f686770bf22cf430087a304da07340ec81cd00ba2fb433b85f90c0205120ecc56102de2ba433c81a4839b027402e8bed0cee17e459e86010f4609b41318bc31776150413381af1aea27745e4823f15d20e2c138863b0b222bfc4ac873682ff022c176417d809a069a0a2c8b314ca2702091cb930dbe256457b846315f62b5420981f080db0c44115405d8dbe2f1c33b8bed0092017451c895900da207c3358301156e25ca036cbc700da048c0be8bbb17da19dc0d78bc30a762bdc02e8a39172610d41e98959053200bc03c8b2b05ca336c4e6817f081209bc1c589b513aa269446681cd04fe07645f68677178e01245c9805d147201b409183d302fa2eec03c8b2b17860b9429d89cd12b205fc204838b136a09bc4d289d5119a073446b843511662bdc14c831502ce05142f1894702a2192c42582d1124a224a0ecc57515aa14cc36b858b140e155c2b285b1063507360d78bc30a76) (ReplayFast.packedGroup 6 0x1944da89b7035e07f2032c0f5171a00d45e081af025a2b9c5e480f5171a2c8c2ec8035178230740d88b5700020bec5bc8a2f12ca1b1405e8b991546135c03283a683fb2e344ac8c54825b01fc2f4406582de16ba030c035178206c40d78bbb04b209c412c8bbb1786099c01a8bc1035a06a402a81b1035e2e34501893907fa356c54b8b0903fa2b9c2d985b1178610d401a8bc1035a06a402a8a6d183a2f2453a839b00fe04b458a8e571be20fac0308349068e107c1be8065077e28d46454271978e2b745c68a03159904b60d681a900aa01fc58a8bc9086a29b4065812c84b32eec07a8bc304ce00d45e081ad035201540d881af171a2c942da8b3d03fa2a5c394412d888a0f44353863309d604b412c8df11915099e17382e5178e1e0459e86ba84932e34696423f935a2e3471a423781a218220fecbc3086a38140fe422d830a0c7a0fbc5b313fd03d601a80f517761ab20e8c30110b103d601a8bc1043633bc57380f480eb2e0c03a4125890e31fc55a81248337239c51d85e0824f049c09a41998cc2145c50940f59792172407a8199178e06044ac80e10bfa2bfc569419995ba2e344ac8c04824b199c1d240f5806a2f0410d40e792b225fa05dd02b0cc102e61168bc281572ad46c4407d8abe15d467c4075943e230c5a44035806a196401f4035806a00fc37c80b9177602ac5e3807508e21a1c03e407581722eec0558bc70d0e01f401a803f00ea256451e4075806a00fc4ac8a3103a219b45cb80b9177602ac5e389ad1b461eac37c82490d6226542b8834301562f1c05c8bbb051a0ab405d403581562f1c5e4803508de1a1201ac03f006a26b45b78b93179202e45dd80ab178e25645ba8681116a066c3858bc313060b942a5803b08360b8c5be80f4806b00fc51889ad16de2e4c5e480b9177602ac5e3895900ea007401a88b50dbe0fd40cd8a191786260c38582e50a96244c092841b093603d203acbc912b200fc51889ad172602e45dd80ab178e1b7c45a83f514322f0c4c1870b082a106c09280750d8902e601f80ab017226b45c98bc7128a2f0c172843515ce066429d86df066e2f6404188ec817302ac5e3803f17262df405c8bc3179208dc0558bc705ca10d415081af047e00fc5e4816d046e2f0c0558bc70a76066405c82a105ca10d45c988b303ee039a11fc23f178508de4ac8b1683fb2c6436b41f781c6134205ccbc901562f1c5e182e5086a00fc4d68b9311661a140cc855f055207dc19382f303fa219405c86a912de362a0fbc03f14622f2445986850abe02ac5e381990be6099c5e4855f03ee0c0411b4267990618b41808236849b29d456342498dbe2832121c53b096108fe01b860515f908de40688b8845b00dc1b88348843f040458180e4843b23ec0f382018c4640220f2cffd03c907ce78a850e83e323fc81441ed899a40620f3cc0311f10796601901883bb3e1c474400b8016229a0ecd0650fe906168328184828b17740a241cd948a1c3a0d5cbf50e6d00360068c08834b0e0c1e241a18dba0fea0bbc55b02ed066623b821e816302c45e44193819a1c420c6c1dd05ed062623783d482ab2cf43a840b78bda02da0a9c5d30df904f638d8bc0824f049c2c3413986462082008c00d002104ae4ae8432824f11a43aa40e7824e2d940734127978e0b945be80e7024e32cc2ec86c51b4238341e04127872a32cc25840e7999e039a092cbc70a960e041728bfb13462df41c88e0481cf2f1c1728b7d1966017c2ed40bf8abe201203ac0bf022e020c5f78075162903961ad8d36815702ac5cb80d4819f152c11b40bb97860e3c4c1854b05c210141958b19032608b2055c0ab017600fc2fb85e4817702ac21440b98dda03643c540ab81562e5c06a40ab807e17945e180bb01ca2f242af84810172066405580531aea05b42e582a91bda0be449b8672815702ac05c8b97007e256433f8a31019e14b423187d90fb6166c4d5840f01cd04561bd87a881cf0b9c4e840cf815617e45cb8cc281572e5c01f89590cfe28c42c880ab01722f0c0728bc9017612042a08b0b065a033c5cb8cc281732eec45980e5179212045e180bb0abe05b407382f90f6e02e40d582ed1c5e0874413878481cf03945e4855f090207dc01f8a3106022eec3c088b315ba149c45c40e58a7e00fa067c5f91a6102b65c78dc51c0d02ae5618ac912e624a42314089842e11d4493407d807e2f242c881d080e30f0c5e340699e52360c3ad80ce80bb2c043ae8248807f01a45f6805d007e2e4c36f894f136e26d40d289d510121efa034cbed00ba00fc5c9894f136a26dc1c5846f178e2cf4672867717761b7c242848318f222d45e1817d00e201a407240718dbe00fc4ee80698f9e342a01fc069007e2f1c6388bc8807f2fb402e8c51007e19dc03c87ff00d72f0c17289cc807f2e4c36f806b007e0e2c1c18c6a807f01a40358bc900ba2fb423b85910cee01245e183d319b61b7c5c98c51116601c44db89b5034a26943df829d08261dbc3848bc305ca28e401f8bc305ca10844f98a0315ee01f201fc03f12ca27c457b8c8f0ff2324431b403f9786162c5088585143a28944c48a4306920b2c167803f0ff901c65e182e514721b7c5c98c5112961bd4603805f137a23b457b87f910ca0c341db8c91063201c203ecc8f0ff220a431b40718dc21db2035c05d17da))) (q (q (ReplayFast.packedGroup 6 0x8462d385be83fb2f0446a864e83eb025c045804b0821028e0518ff283db23cc71941b1978231e43f940478032011a0d6c5c310b906662208c2c820331b43b540a98bf20662011c1011c9e35b473281350f8e008c054419b85e20fb20ccc477117d013e069804e80170304005415f86e2057a0cacffd120207c4815819882e7409c0cc416181ae094a065ce091ada2eec6fb849d0195057e01c80ce828b00846b0413b9c6e20f2065c7b115c6032a09bcf291a7a13143598ca1026a008c58e412d8dbe2e4c4ef412583923dba08bc08117d903d679481c91a5e018c39940e394361cca068cfff01a101f65e38ff50c4601f2065cd6d01961ec2008d02b0021037e1c185ff0789034680588fb202640b40ec831f18e60612065ca410ed614041088742817f3ffc0f6405b924a016a05ccaff12b22e3456e861481633c5420540a98e861daa051c62318ed02565e48b05016102460668574810326b45c68c6880c30274284844118b604a40908894809b10041f440358efa29f200ec9b5110d001600e8083000a00d45e08285178600ec21a80bd01f2045a00ec01d178e2e3401a8bc1000a0a140ca895900c226dc4da8bc3007610d40408af7009a150404481f505be26ec4e6852d065a38c2026c04d17d9022656e8da881032f0c21a8005007601844da89b712b200745e38b8d006a2f040ca8bc902da175404085410abe05cc49087a715ba33fa040c04d17d9018607a801d178e2e344a6404d81ea00745e38b3d171a0e5200ec035178202f407a8bc3006a2f04002801d047e260c03c819501522fb201bd02b1ffa404c008401d800a00d45e08bc9011201e4040801d171a2fb44d68c68803b00d45e08299000a0a140ca8b4d178629ec4c1401183ce1382007c08307e20f22002c959171a00440028bbb01ea00d45e08af715a614942948b0f043208945e38781167a2b7441f800f1b1d00460088bbb178e2b745c68959180900465dd8bc9171a0014237895915fe2b4a002cbbb000a2e345e38add12b23012007cb8d164a15f415e89b714e229dc37785af1701001607a851d003a2eec002800f00222f0a007c00f178500464db89b50dde00d45e0801115ce0c9c6c2807919c2028c33286eb0749003e01a8bc1003a03d45c68b2316c601e400282990bb201845dd8011027210d40a28a5902ce057411d852b15ce0c9c3fc400581ea00745c68061177600d45e08af712b22b9c002838b136e26d43778ad515ba2a5c5e1806b086a099c536800f147200dc51c8b8d15ee1bbc5e1895915aa2b7c6f181250336171c3f787eb05aa1d0201bc079006e0a64065821714b215d4676893e806f00dc0268bc3042e29642ba8137127d0136587852d178a037c6f84037978201e414c8bc3086a29b403580a9178a04ec6f88a5901e209e2007cbc3086a29b403580f5171a00d45e080bd05422a8c2e785b51bc601e404e80a9178a003c0b08347018a08d406884ac801f343c09d80f10259001600e80bf177603d4573895915ee2e34030803517822c8c2ec8b63053201e40028a3910ea02e44b9866d1786003c01b809501060fc45368deb00aa29645f2403795ee256407a8b8d164602e44368875006a2f0405e8ae704ce14ec054803701ea25144a680e2806f1c143fc4005806a2f0400e80f5171a2c8c14c80bd12b200146c0809101060fc4183804d0c4e01540b38217045d00165e18035178202fc07a8b8d017a00745918b6305322a8c44a823f1ef619c47b38df5077a39140608e891b06040403789e11a7a07cc32a88e31cba393c732809d16b617645dd8ae712b22bdc7948fa5000a2c8c2ec80c504862c92002c30d000a138c80487bb04ae2b5456e8adf1e2a3fd426285b7194223dc5138c97123e40ac0ec831f030a198481390131ffa2dac7c18f6f1a5e3cc478e81351ab200dc605412d94b223ba065c15f102612b205ccb8d15ce25ac53f85af074d02a62ba852d035900de33181cc803b03d428e803717762f0c5c68435003a29b41c580a8803b2f2417f856d14ea14ac14580cb136a26dc377801d04ce10d45c680b90d7e2a5c39440cb971a02a609c80f5179200d45e089cb025a0f640b48338806f03d45c6803713422cfc5924037978602a44da8bbb136e1bbc21a838b14da099c01b895917922e345cc8a75019614b4432824d061a0d1c35540cb815226d44db81fc815303d421a8037171a32bc4a689450b8e020c065853b0a5a2f6201bc037178501f67fe902b14f207643308185113500de03e80a9136a2eec4db86ef086a0e2c536803504ce25645e48b8d00c22f046728b990d5629d4186803703fa02dc57e837d0e0a0de405e8bc1036209c4151868d052109c64ac8159154509664638726815303d45c68b2480fb01845e48bbb04ce10d42e3807f0106032c59e85b5086a00d45e0853b00fa090c05b874d0f1e1394273803701520d244dc83790521032e4ac8b8d17762bfc56940bf978603d428e8959171a10b401a8bc1019601845dd82670706108405f8ae70bfe201405b81b115c2155c2b286a0817f2f2405f8aff15a50236046830c8493031c1b441b197820a0c21141ad9782085c67a41a9971a26b4591406181ea01844d0824880cb27fc5fd4061806a2f040d881af17762e340308bc715ba1ca2030c06117762f0c21a8035178206b40d4805514da) (ReplayFast.packedGroup 6 0xc6436f8959057a01945b38c93086e1a7c52c82ed011614641868039182901f65dd877d066e2f1c29d846f00fa2f0c36f89c311ba1df43c8809d0baa0c6445a8aff12b20af402582b516ce324c2f18437143a1dcc30a843f140e05bc5da8b350de501f60b280c5046e08d2025c5d5013a06fc61a829b1a1231e40b18d130db608d41c4826904da133c1dc401f967a0a6c04e85d51a2a3694352825d11b21c9a00dcbc3179230d400d809d0536342463c85d51ada100400f8e4501822f1c23786231fea3a2406f8fa5064619c47b38f7b201603d45e4801b0baa02745e180df0646256415e8aff1cba35b4200801f1c8a03045e3846f0a760b943118ff51d123e9461a8f290ce23d9c7bd900b1c5a012c6c1807d1786037c5e382e50a7617542378e2d009602744ac82bd15fe30d414d8d0918f21df43dd806508aa0ad45b389b5136e178c3b885af02de1dd452c8403066a00cc2cb844d15c901f66fb802308d203ac531806f16ce34f4407807d0d66195436582bb11c609c464b849f0392247c47b82f681eb2eec6fa86931006298c727806f1e2a34f40f9865511c616dc47b80f51786037c3be89591792027414d8d090baa11bc29d8c3514721b543578b5902b231243a7830107161e242d781bf07ee21dc395816f1626165c10c887081eb360c07a8e0902da157c36580f305f6100c07f84410bda2972032cbc708de38b404e829b1a1217540df812902c61eb411a8055097a1a7c1d484aa8037007c5e48bc708de006c5dd8e2d034637dc14d809d0baa2f0c722853b05ca3a2406f8c3506462bfc4ac82bd0096360c075844108a62d9c03e8a590f6a34cc4398ca5019a17b41db85df118e0a04032407d97922f1c2378e2d0baa2f0c20189a900f903ae6c18bc9178e11bc716829b013a17545e1853b186a06fc18080eb00fb402c5e48bc70c463fd45e180df1f4a19c47bd8f671ada1004060846900de0c8c5318d3d03e6195447185b711ee393c2378e2d1e52100c19a80d30066069c0be830d021a3824636849d024e1acc15d8c97123e01f441781c90e66290439582aa8097256467e8a390d5e05646248301032e0e2c6b9401ba0162f2400f8bc70c463fd45e180df1f4a19c47bd8f671ada100472280c11d12012c349806f0646298c69e81f30caa238c2db88f71c9e37d440185d508de3ca418d8f151b06131407a8e090036137c276877b0f7a2c7424b8ca10c2e0aec78e8c971e62247c69782f681eb3fd45e180df1f4a0c8c7948f671ef6402c5e48d6d093a185c3598f1d05763cc464b80f505f1012e5e180df0efa0a6c5e4801f178e11bc29d82e5186a2bfc4ac831b009503ae52c87b5019a0e243eb81f481a3034c0be404b80962f1c63c83150d16297a025c04b056a26d44db8a7c80972f1c2378e2d178614ec1728c3500961eec5e3846f1c5a2f0c172840301a6069c0be866d05d6333c0688614809705dc0258bc701320bb418a868b14bd012e025810f0b2e0a241768d0314be063c08f812103ed03463f48814803f2f0c00e8bc9186a007c04e829b1a1231e405c8bbb1c8a17540d18541167a3a241918959057a25342be83ff136e3c5406884550882114c0478a5905da117c05a82390bbe064c04585ed118e0edc1868375198e00e412782051755034604e8bc301be0c8c4ac8bc90baa0af43388f7b1ece35b42008df708d203ac4f08d3d03e619544718c350536342463c8e5d1f4a3ca48058d9f1392080c3578d8305f609c40118e0900d21acc0e48f71055a125415d80dd01a1058e4ac8aff037e338c18089730d5e306c2eb810e811f0e8c4ac8aff167a2f0c18883350066069c1158771055619b43bb835319320d7c4bb816f057e08d4187889304fd007e05c81f88037007c00d8bc902c6023a0fccbc3003a2eec0d18541167a1cec57f895918c625341468d63136e1f5433481cb10ce21ac4318811103a07e45d582590dd10cde04e829b1a1217543c088c1167a2f0c61a801d0e961c941db868f13ea28cc1ff816f1576064c11a82ed08062db2191cbc904110c6e36a8c6b136e26d401a43198c1a2ef2068cd4b0a220342183cc4f1a890c1641186510c5d0bfe35e80e31ab90bee68386ca85f3247c17bc82f00f90bae5e3846f14b60bac1a38bb085eb2e3c21e42f397260072178c69516810b8e37d8134859f02741d6887b097e131c1d882e284e3360c0658e091bee2eec6b682cf0a9a09c2171c3af09550b5644282d1907a0ab2167cdf71b0635b470480cb01c6354a163cc631b8d0aee7bd8671144d0ab67bd84f8855339741568e65026a225c72e82ad1cca382472282a8841b158c0a940239cba35b46fb84691c9e39945dd813509fa008c24b820d05750b0e6b684691c9e39946be846b0eca1daa0a0cd831cba35b424e8e450f6205043d242ad9ada013415640e39b06387c07142bd85ea2aec5b381be80c30a6c03042b98d2a1d7c38c42ad9c8a393a154cd6d09e6185a151cbc92016188c47b807c853b1f34643429988a234541f3429197820364669428d967a318c115428b85422a22144c38908c90a1e59e8de285072f2431c8695151909fe34a884c84e3221444b874484a7094c5e041278c2e200c44b8df7024d041e5e48b3d16c6041a12bc5a70b76293a129cc790542278a06ecf7b0ce20372126c0d90daa18ea121cb5f1451)) (q (ReplayFast.packedGroup 6 0x1b7c2e689a1021e0cfa039cbbb12b2039c5e085f903462acc66f8bc10b9a0e6446280728147028c7fa416382c6115a047c78100322b743dd808f187107762068a9c83b31f343648d4281cf039c3e880e7172e00644ac897e839335b40268e5d13d204d43e386fb0f7a22ea0e0cbc104460334139404f8536013a0ddc5971bb506e600c8bc315ee0d64568884082e70a740b941a98c76114404e81bf182e20b20d2cd19024a3cfc10987b881cf2e3400c81a50f76039a0d2c01917da08fc5dd8a150101067e0b8860e832706e40e088b6802f005c43941259e5204920bfca3711c9042608483dd0cda0c0445c417d911a0c3a0b9c17305dd025e7948bc31ada025c183883c82e71b246a04051892e019412080511d1200fc704416d8602164a0b4cbbb15ba1eec1fc406f968e01ba0b2c39f1115058e1b68c310bdd058681681d882bf40b43304147a056076209ed02b0c4104867ff9012823f3ff448040e38caa077206bcd210f5d033e141861280eb0a8c5e3406f9706057a014c5f90051012e1788bbc808f1b7c148400d80260032021c2171a6500b656f8074802b00540c94025899607ca00dcd3d00de07ca00cc01b179200645e1820902ca00940b08080804b1d645de40198036009400c8bc714462a9a00cc01b178600945e4801902ca00b405c8bbb0086059400d8025005a02e45dd81a315662e345de89590d8e1f4445a8643030e2b5c46e88cb008e26b40b680cf01e9011e00d8bc3004a00645e48b8d070e2ef445a8481005a1f440c388a302ca02e45dd81a31566150457f8a870b56086c12b89590b96393468a8be911b602c4025816f0526115422082b5191210642f183b916ee1ae41dd8bf6808702c46af402d8eb22ef2012c02d02ca006c69c8081144602e43428024805b2f1c0b2801b1792288c07040258c3e2eea00cc16500362f0c00c813d02c200940408bc900522eec1c985a9011a02e45e3402580362f0c00c8165027a05840408d3880332ef400c80811792006c5e18461005a0594021822304420092021c0e1178d00b65c68ca880332ef400d838702ca2f245e181270b9200645e385ad08e20384111822117da30d40a6857519b214ec26d8af30ca6100c25a8d72804b035c0b140198172006c5de816517921724093838717862eec0be814717862f2400d8165177a049c08f8bbb02fa0c842e48b8d070e256459e80190b3e163c1118221004a2bfc5f68c630a8230d40d181210aea136c63c85530ab600b418881a700661cfc2f1866d042a3124597804317ee0f1c51b8b551b7e048c1db88c702be0dd443e899680332f0c5e4801b02ca2ef4093811f17762fb461a81a30032067c0d8401980362ef40b2811f17922eec5e1812702fa0e1c5f68df712b22bfc61a80471c121f840d188b7118e0bc463187c905361d5c6b6846908021d9c7448bc900362e341c38e4500de298c69e81f315fe05940708ff31f4a19c47268f7b12b23ca480589e3151230647b3865511c616dc78a84c519420aec64b891f11f6038c00c8043135e19a462140e3893a1d5c2348e4f1ef63ca4101830d09f61a0c001902b026a0c3c78e868905fe038c417883d1ffa0ab48098172828f2f1c2d682e508e203842a584af0956088c1108117186a068c090857509b631e425a802d1ae500965c6838712b21a6c5108c19004a31f2023c1a3116e3934150855f04a6051c4ce8169037607bc023866d008505f60d28d3882ef0a6c11d816b18f205fa0b6cb3116a62cba0b2c01b02ca02042fd87591779059600d8dc517d9058e58c8c2082bf289456d883482b3128c4688e891aea276a021c5c9135e010c2cb845117ee25ca09dc5fd0bf207f2096c6490cb60e92014c4810051049e5e088b50dbe13ba090c1a30771047e45a8b8f0dbe10f2087c399114601cc16b410d9e5239745e18d6d027601a200dc01b177903d63e8881b1991039656b8aef1701033e2bc8a1d143101f662680ce8037006c03e85e5179203945dd87d117862e3c1fa8659178e2df4199868508de1512072c07d025a23745c786df0f22006c4d687d1072a2cd44ac8a310c86039450c40eb9a120bb2058c29b013a30d46848c78812f3ca43a28251016101f65c6807c811f2304182408d9652062203ecbbd00fa006c4cd85c0811735b420089e1011e286c032407d803602045e1808b178e2f245e0801b01d62eec087846f08e6023457f8bc101ae109c4ac810d1782035c49a80f5142e0c4c04b841700fa3152046c29b084e0c94015808d01ea29640b283970351043e0458bc301d62eec00d8bc101ae043c5e38b7d0a89043e195810d8662107c50b408d8a96109c192838d0a9e057c04680f5926a1ed2075cbc317822bfc4ac80df15a5039650e8a06811f39746b6840113c2234c3b180e481172ef4724801a80fb338c3054065843e013200dc01b171a26845928b3f177900a61938aec804b268448582a707e624b200dcb8d177a1d6400d8bec803f344c5338cdd00aa10dc01480250695006e1918bc91786006c00f8d750035007e2ea809d053601f403288b5178615040d1801f05e630d404e829b1a1231e42ea83190dbe1f440ef8959030e0e2c4db8e070c8623744658d1308aa324c50e8b4305a6022c14d808e811729641768e3f194901965e18541178e0b941e78c35013a0a6c6848c790baa) (ReplayFast.packedGroup 6 0x2e3478a829d12b2033c7d28f29160a039c0d18ff3011e19c47b38bc30a823dec36a8a390cd6228c3448c6b16b218f45cd8d411d12178c0ec8ac1003634f418881a10c921c1c3868d9d181616dc09a86b314de0aec64b80fb201200dc5b58f831a32038479e849d1c1212a4663406d9b060b0c0128d9d0b6e00645c68f15053a3ca45e18e8900461acc53782bb192e041c0018b3d00da03ea083d009006e2dac7c18d190042084c03180c70207125c07040fb81ce2f0c61a80b1142d03860928d19028a2212065cbbd01960062067cbc301ce037a065c6350efa38ac69440a9978211ec23c8c791411028e196809f94b221ca047cb8d00062ef459f89a1164900de6a58bc71fe61ad401b4089824205842498087830a057c81380a303e1012e5c684f0802f006431a8bc715ba2be43dd8b8d011e09945c04003977a005c01f8bc10436005c5de803f1782039c0d785f9013e00645e180a915ee2564025828b0196009c5de8bc301ce11744608477070e16b445289150bb2038429d8019171a000a039cbbd0e46180c03940038006121c6e381c70111000e3298cd90e46180c03985ad070e2f0c0018651010e165c1db8bff0651027e04f804b177a2f1c59e81750d2a264c0b440cb802e2ef401f8bc10542039c0d785f90382282c06986c1116e0e1c5e18d250b9a027407982111ad6273c2d58103019e14dc0cc86cc813f2ef400b803f1782086c5de8bc7002e00fc04f80e7178217e459e804b1786150419082a1130206bc3f681750d2a0edc49e88b7037a064c1c3878100322b74629883f05ce2a6c4a88003019615d4290899902b6021c2cb85a7153e0d1421885810b7a1f4c5e940cb977a2f1c00b803f013e039c5e085f9167a012c5e1854106420a844c081af0fda033c0ba86f7070e14cc06585570aca16f410a8431153d033e1c380e7002e2ef401f8bc1035e17e45e18d250b9a02740798211077237a42ab81988097173400b80e7177a00fc5e085f91786012c5dd86f7013f039c246848b178217e45e180d11bf5012e5de801701ce2f0c01f8bc10096027c19a832d09b6060204fc0e7177a005c01f8bc10bf22f0c5dd804b013e179c1c382e50302088c11080d119460c04586404b81ce2ef400b803f178217e45e180cf065a0cd426d81af013e2f1c45b88c70095033e5de8017007e027c5dd80e717862f0407d82230442033c36080d081f7039c5dd8bc7013e032c245848d01ce2eec5de8017007e2f042fc8252819f2f0c5de8017007e039c5dd8541178217e4615838701a237ec49f83011619032e00b8bbd007e039c5e081af0bf21fb45e1854100322bdc6158321070e256429985a3004e32dc2ab85650b4e26dc5e982150862282c45b844117ee231c6168797020e03ec32e846d131e25e204fcbbd002e00fc5e180e7013e2f042fc8bbb065a2f0410d8d2504a5027e0738bbb177a005c01f8bc10bf2086c04f848b091a094a04fcbbd01ce005c01f8bc10bf2086c0d78bc30a8214cc0f587e280e727e4187869510a5016635982e3026d005e5de8759002e173410d80e701722f1c0c0404b977a318c0738019004e2d8c16387e11ac6012c3ea812d00b1005e0738bbd002e04ec5dd8019024e35d44ac81a3043622dc55988c716562f1c1638b3d16c61f5447089910266016202dc9b708cd01664a8805b061d005e0738bbd002e17e42fe8bc10dbe22d45e087d110b5005e5de8017116a1b7c5e180e700b20c9c1c385cd177615043e88b97188e24ec14c885a802f2f0c0738059064e2eec2a08bc106422f040d18e21043617342288017041a02742468555185901660738dc5177a01643ac406f9cba39146c180cb1ada01344f48df7177638245de857f112e050202cc019070e039c5958bc704362ef42e68b3d1776068c039809d116a2c145e185410fa22e5c4ac86430ac20a6c68a80df02de08e468e805900de122c24684810dfe35540bc83090606115415a8d3b18022c8468d872680df05bc5cb87d1013a22d436f83870b9a039c00c8bc30b4622ac46e88cb00de134c26a816b10ee0ee41dd885080df2e5c3e8864315ae22d40378019013e28744e986310efd027e45a806f12b22e5c3e880190cf61b7c58284491422197c5908a2d025a033a02cc29b013e098422a81b300b236e41864097812e018c41e407381ce2f045dd85f9034601cc245848d036101ce0398f671ef619c46b684011c8a03040268a631d12006c6ce80e717822cac7f98e091bee12745dd8bbd1cba27a427e8d3d0d660aec24f85f900320e1c5e3821b167a1ad40d18ab31c422f0c1908b051e520844013829d021e14841978fa5192e079c0be82711abe054c058812518ea40247c18f15107a247c5b582ad0329043e03980e717822cac5e38bbd003217e41c3821b0b9a168c7b38f7b0ce235b42008e45018201345318e89003636747f98e091bee12745dd8e5d13d213f469e86b30576127c35a81a315662f0c50a8fa5192e079c08782711abe02c409290091f063c5448f8b6b14d2409c05d813d092601a428b417d971a25645de868917362d1451c826f18d60b143a783a319fe2b04590812d0e1a1c1c1ba82af0b4a05f2034c2ad00d22904086410f977a006414e8b8d01ce009c4ac8387178615043578a390cd61c24137874f074606841a583b517ed01ce0398bbd172e)))) (q (q (ReplayFast.packedGroup 6 0x39c3ac80f3013a25645c6801903462f0c2a0858b164a1e8c1ff8a431102367c6ed81b3039a001c14b892107d60fbc10a8de900ae073c250858080d3000462b892704a500be0738bc300061d64068829b01be02744ac8b8d0032068c2a080a5020e0c543e686350ae601540a889130f1e18243d180c50375007e78a8bbd011e000c3ac806d01c2360c5e180e701be3e9414d809d1e5225645c68019160a0b9472e86711ece15046b684011c8a03047bd804d14c627a400f86d90dbe1b7406c80471d12085c10c801b1a7a15d46ce802f1ece3dec3388d6d08023914060804d14c6006c6ce8d3d1c12360c5e18003177a1d6407380df1f4a2e3472e8019136a178c3b880a50c6a07247fa8df704e21acc2db8125021a0aec06e8104805f2c8c62482b5129a2c944a9894516b601dc60d8ce31fea2ce40df81cd1122315c2db82c1006635643c18143026a263c52686b314de1cf445d82bb034a325c7c18b6b03ca004453490091cb611bc1e787fb1bb9007e6b684011c8a030478a800b177a01340ac8a631c12023c001875900da03846c18bc301ce037c7d2829b013a3ca44ac8b8d00322c1472e86711ece3dec07a8455145a28dc034802f0fa21e746b8858b1836316c67188cb1686281c7fa8df700de0b0c359880f14de038c15d85b7192e007c51b895900062e3400c879d0b1628b43e88d711196281c45a8455013a2c14073875903462f0c3ca843f102e054416686a30f362894592857d0f460ffc15c8d9f115e1b3c6bd401f811204ac39e8d51016a0a6c5e182e501ce15041e78043003d02d6804891f002229a45b58f83024a3464010821300c60442044cb8d045617143cd82cb039901a607a8d6d08023914060804d14c6382478a8bbd011e000c3ac806d01c22f0c07380df1f4a3ca472e86711ece3dec744801b1a7a36742628069011e3d9c7bd86711ada100472280c1009a298c744801b1b3a03d451b84551cba27a478a8bbd00061d6403680e11b062f0c07380df1f4a0a6c04e8f2912b22e3400c8b050a8200044da88911646283c2ec8a25120e06fc34f80fb18ae402443980b51b7611ec0a581370c52190415d8a57192e3fd43048511123e055c555821d149a031c0e48b1d11762214537883d034a0ab40f6808880d301dc188877d0cd21f541d2864901f637dc03782712012044c09282bb1f0603745b585111a9623ec034808882230c5c3a940779e2a3ca46b684011c8a03040268a631d1234f4262808f1ece3dec338801b1b3a28dc51684551c122ef4001875900da03845e180e701be3e9404e8959171a00645828e5d014a3fd42db807712d2041c0ed87950f9a18d43898cff0ee2205c6fb806f04e20adc165825b0226049408688890f360aec06e82ad03da23c459287a3017e047c1598d9f002220ec44a40779f4a3d9c7bd86711ada100472280c1009a298c00d8d9d0032000c5de80a51fea16dc78a8f291a7a13145c68e5d1e7e328415d8c9700ee18d40378271024a20f4082407780062e3400c875901ce2f0c2a0822b05de1a2c2e283130d220734483866d0d3e171c1a781110ffe01dc1968bd8820f2e345e182e501ce1504177868b06261a44483869f069e1ffc1c2832d0dad041615681ed017e047c10e80110402022207acbbd00061d6403680e11786039c06f809d12b22e3400c8b050a8e068c2a08c4914220e2c4db89b5144a287467f83a3020e22d40178d710b16237407a831d0596279c4bb897d0cda19a44038ce30602249433a874f0ee2359c22984410b260c3c42e8bd30d2a389c0824107811e2ef43ac806d01ce2e344ac8bc301be2844483869f189226d44db83a307163c54070809d00322c1474480fb2012043c7b38f7b0ce235b42008e4501820134531801b1b3a34f40018bc3177a1d6407380df171a256462489b5136e38246c18fa51cba00643a780a50ee218d47fa81c91bee09c42db86b3024a043415d80dd055a07b4083410f8cd206845bb858502da0402083c91f11f60222070cbc300061d6407380df013a25645c68019160a0b9436a8a390cd6228c3578b9b1a821c24137861118d60c0434f81d919fe289450e838b0596164c0808e25138a2b0407083150152216404f410181ce1a7c5e1854705ca068c5c38ab1065a14841bd837f14b2054c0208bd281c307642dc858b0f19029659e829d045501b60368bbd178e2cf40738bc3171a037c14d820d08a2033c07080a50f460ffc21d8365173903867f98bc301ce023c5de806d01be3e947b38f7b0ce200640018b8d1e2a35b42008e4501822f1c05c8df708d2002c0ac8a631cba083422880cf1b060b0c2878d9d0b6e0824804829b1cc60a741938b051d12008c19d82bb192e00dc5b58f83033e09c4126856700a6038433487d503420e943248ae51aa20dac44281010a29038659e822a819f039c731800300320a7405c8959171a2f0c1938b050346150436a8a390cd633f463580cf07161b443ea81a1069a38a44508ae507e20fbc64282de819f2cf4115406d819e2ef40018bc7167a00645c68959053a01b445a86df13de1f44363879d030e162c5ad8ad711962d0c3518a1d009501b67f980cf1f4a023c7b38f7b0ce235b42008e45001603045e38003017237dc2348a63177a39740368e451cba35b45e38003017237dc23489e9080203045318bbd0032) (q (ReplayFast.packedGroup 6 0x18c64b8f830a222dac47b8d4b028e0c7c0c280bb204e29a401789b5016900be073801f177a000c5c687590bfe02e400c829d12b214b42f68b05006e02946b181c70cd21f5467f80e503962b6c26c8b87120e015c02540019fea16dc05f86350efa178c6248b23005e17640008c570ac2249c02c40bf8012360c78a80e7003e2ef40478003171a1d642ff8fa50bda17d479480371cba19c47b38e451ef600645e18d6d1bee008c3598a6f0576018c64b8f83123e2dac47d8a6902c2004418f901f20421c840c28d2315521434555850b02be1dac58e80c705aa07c2057c0e7015e2f0a05ac89118ae2c8c52b822f02de190202ec0e7003e2ef40478003171a1d642ff8959003200246c18f151f4a17b42fa8b051e5200dc72e86711ece35b42008e4501823dec5e1804d14c627a400d80531b3a0aec64b851100ba023c5e18f671c8a39746b6804d13d23c5420080c114c6014c15d8f7b0ce2006c6ce80e7003e2ef40018b8d0eb217fc7d28c970a2200246c185ed0bea006435a80b911ee37dc1388023012e05c403182ad03da048405f902702c202ec116405d9fea247c05a86350efa1eec30a85e315b21fc456f8c49164628b451b8b510c621c046b28007026a22ec53781a51f062dac5348011204201740308a7701b22dec54a866e816b023c5e18f671c8a39746b6804d13d23c5420080c114c6014c15d8f7b0ce2006c6ce80e7003e2ef40018b8d0eb217fc7d28c970a22247c47d80091b0617b42fa8df704e2008c04b817100c60ab40f6812102c207c418f815f030900265de801f006e027400440af81a2026a004c019160a039c0018b8d0eb217fc00486d50bda17d45e1852d12b21abc3848b4518d62e6c18087f9144a28741c5898d06fe0dec2c98bd3000e290a056c0e71786150400c86350efa178c3a78c49180e0c4c59289650d3e2e1c3ff81c2814334643c381248137039c04d8bc2812320942cb405983d231e42bd40539a7a016201bcf15177a000c5e38b3d00323fcc00f8b8d1cba023c3388f671ada1004722800b01823dec0738bc30a4a14bc28f852d0eb217d42ff80911f4a398c09c80b91bee11a45318159016a360c027809d08a208241618a592012143c6ce85b7006e013c52c84510536027431d805318be06a463c85d902ce08f458381ef0142066c490403780de0cec15d8c97006e2dac7c1819f04e23a2405683ff115d024679480e7003e14b42978f151fe62f1c0018b8d1cba023c3388f671ada1004722800b01822ef47bd8019178617d42ff85ed1f4a02e404e8df708d2298c0ac80911b060b0c067850f007e03446ce8e890b6e008c3598a6f0576325c0318f8316d602bc01b40cf9c8a35b420080c1178e000c073801f0bfe02e46fb846914c62ef472e808f171a14bc29685f50bda02740488d8305863c540058159053625647d28f2900320a7459e86b51fe619c47b38bc30a823dec704806f0d66203c53780e3057601042db8c971f062dac01b81e52012004461a85d5023e0ab404b8e890dbe1f4413180ad04da08ac1ff81cb07b62a0418884f502ee237a05ac9590eb2006414e80e71786150436a8c6b04de033c4da8ac106b2186a057d009013730d436540639cba2f0c6b68d19187e318410980630d3a040a04bce091b0637dc7948e5d1c8a2ef45e18271012d02464ac8bc7017200645828b3d01ce2f0c2a086d5147219ac3578709173631ac137817306020e2c0ec8593138a0d2c3c182e706fe0dec2218bd30e560a045c240899786039c193870918d61fe41c5835706b21d82036cc6d14362c6c18683ef048d01a66718816808339747228bc31ada049468c80210d7a084c03183171aae1d4a004cb5b0011007e5de8759178601b42a382e501ce068c2a0801f064e012439c8041009e027414d820d08a2285c52c827b01b2033446387ff19f615541b3836306ba37cc0df81ad09ed007e5de808f0eb201b4070829b013a2e3400c8bc30a8e0b9407381a30a82007c01f80d101e602a403480891ac61b7406c8047062a0a743ca87cd0ae600bc212821900aa0b740a883b9068e060c220810881132ef43ac806d171a007c01f80e7178603440548069011e03ec4ac8089005e075c0e3877d0cd21f540d08cff0122256400c8bbd0eb22e3401f80e717860344054806919fe2c142a380e514c22b6c02b409197860b94073803f0eb2034405481a30a8203a451b8a2d08aa03cc07080df013a25645c68019160a151c04d838b00ee259c16580910bb2170c3d18861020212c43cd850308622e92048c38b08aa039c079829b013a068c5e185411b3e07ec6ed8705039e17c43c1814b012204a204dcbc305ca039c2a08019141e254c4a28907182a073452f819706ee01541a0408981ce00fc5e1875901a202a407d80df013a25645c68019160a068c2a08c4914220e2c4db89b5120e0e8c087800317861d6407380df171a256462489b7136a0e8c1c5829b013a0064582874f0ee202943ca86350ae60544489878f0c121e8c062859703560f846f2866302ae09d4315404180322c1433586d5171a2f0c38480e70e72012419385470346006434f87f914b20d741ab836f06e60d640208cfb0aee026c1c48e29037e08540c880ae80ef039c5e180d10a82006409181cd06020d1c42c8a5f14b2094a02bcbbd00062cf451b8a2d08aa) (ReplayFast.packedGroup 6 0x6c7b38e451b062ef472e80011bea35b420080c108d2298c1618bbb1006006400186350efa178c4ac8b8d189228dc582861515be2c8c5a88ad91aca014435982bb192e28b431287011ef619c400580251b3a02e47fa85b70bb23c5415a87bb053602747948e090ea604947c18b6b03ca007c04e8019160a039c5e180b1150601a200fd00914d2002400882ad203e408441e80c5061500760008bbb01722f1a00acbbd003200045dd86350efa178c582866b031a00545c683a680372ef400c800300022eec31a877d0bc62cfc5c68b24802b039c5e180de80032ef43ac8001177a00545e180e708a200643cc8003050e2d8c2a08de30b6a008c5c685f50bda2c8c66789b7136a00d400e80950cfa0c0400d8e63003d008e00180e700322f0c1438bc7064e2d8c6f185b500561ce41728b8d1aea333c50b80e703462f1c5e185410032033467d87ff0962297c25c8c7903a2025200fcbc705ca341416c8e61094d006e04983e4802b2e345de80e700362f0c001801900022d8c2a08de3164626dc4da80151ac6039c00c8bc30a4a0e8c5fe878e802b006c001808f003200045b18bbd002a1d640738b23136a26dc5e38551199e162c6f18bc301be0b943cc8b050a821494296895902fe0e8c67f878f09621b5c0a8890719aa012c6498747145a0b3c470867d00e60b24440401d97862f1c17280e70a82006423783cf0a8612c425d84bf09ce21dc1f58597042a00e410282810dd1006e00a8bc7177a1d645e18003003200045b180e7013a006c36c86dd01b2378c02386b716e2154410b8219046228042ba81e117862f1c17280190f322c145b180e70a820e8c3b88cd505ba054401981a702aa129c3c1866d0cfa143439581cc80372ef40478001002a000c00c8b630eb2039c0d18b23136a26dc6f18b39178e1544667858b053602745e180df05ca1e645828d7512b233fc00d89071926284416780950cfa0c044b3896d059206fc3518231119e09cc40880d3015201da00dcbc3178e0b9407385410d3e017c00d8bd914be028a00dc47b08f2027a00ac0010032000c1438bbc800300040738e63006e1ce45e183270006007c5c68bbd00321d642ff801d0c6a1df400a85e31892115451c804f013a0a6c52c8b23003617641178041037e08e406c836501ed00760478001041240245de8003003e2e343ac803701ce1ce45e1802b14b2114414d809d1ece3dec3388f151ada1004722800b00923a2425180c11bee11a45318d3d0a1e36742ff8fa50bda17d43ee82e51cba150400c8525003a360c011833b0576325c288804304e2067c7c18b6b1a960024156883d009a1b7406c843b056217640178b22809b00dc00080e70e722ef4001801f171a1d6404e8451178600ac52c85250bea17fc2f6801d00860c9c02080e7003e2ef40478003171a1d642ff8fa51e2a3d9c01b800100923a246b684011c8a03046fb846914c634f42fa85ed003a360c011833b05763dec338800b0946143c6ce8c970a223974138819f1f062dac10490091a9600241568e091786256429280190e7200ac52c8451013a398c19382e50a820a6400d85c3136e26d40cd83a31aae00bc0e5833d038a081c036840a808728ac4938c7880830e2c66e8b23120e17643fc8357037d00be4db89b5074602942f18573068e2a1200ecbc30daa039c0d18e6305ca022438483eb07de165c398814f03fe0a040e9401b8006006415a80da8013048447d8161010e0c7a000c01f01ce2ef40018b8d0eb217b42fa81a3006e2f0c2a08019053600047448c0d04c609b4004801f177a000c5c6875904da039c36f803f053602742ff8019160a00dc31a877d002a277c3db865f0bc623745128a1d164a0ad459a8ce30c4a205c2e28dba80130f6c00490090baa11bc3ba84d5098212c4592838b012221da004cbbd0006007c5c6875901ce000474486df0bfe00644ac87d10b161e746b888cb11ba006c7fa80090c6a1df45038a1d0cbd002678a8d6d0802391400580c1177a0004744803f009a298c4688e09003e023c0018b8d0eb209b41318c0d0012360c14d80e70bfe3e942f685f503463ca401b8e5d0ce23d9c5e185411ef600646fb806f07b60b0c4078a6f0d66367402082bb1f0603745b585111a9623ec534816100220c7c80f90210e4201840c28aab1a46081c122815f163a1d4c16881f0803725643638ad70451005600c863512aa32746b180ac800300246c1809d1e2a039c00f8bbd011e000c5c687590bfe3e942f685f500322c147948bc3006e0b9472e86711ece15046b684011c8a03047bd852d12b2000480480b10baa188c15e801b00061d6400e800300320a7402185d501ce2f0c61a8959013a2c140528d63062219a43ea87b500aa072c00a81ab07662e1a00dcff5079e10ac0328a6313d2006c0298d9d057616dc64b80af055222ec53780a11f062dac0f28011023e0ab404b86350efa1eec30a85e30fd22c8c15a8cb900d10006073801f177a023c0018b8d0eb217fc4ac8525003200246c1829b1f4a00dc3388f671ada1004722800b01823dec5e1805d14d603440458d3d004a3674000808f1ece3dec3388d6d080239140058bbd0012360c060805d14d6022c69e80251b3a000c00f8b8d0eb2039c5e180d10136006478a85ff1f4a17b42fa8b051e5200dc35a80b91bee008c3598a6f0576))) (q (q (ReplayFast.packedGroup 6 0x2f0c00380291776002c05c8bc680172f24003855d17860c9c00184810bf214ec0c481b7036a002c046814d0d8617ac67980b30ad201ec24c852b0f51002e1cf82db1515001e0018bc3001602f400185f9000e04fa005cbc701722eec142803b03461ba40648020800f2f240038005177600b44ac8b8d1342152405e8b3f000617e45e18c0515b2007c00587bb13422cfc4ac8aff171a31ac14f86990049002e3f981b7036a148c0a68b29016600341db800b073a090c14a400b81322f242e484a5090217e468a86db05360ba40278035031621e41be8534800f000c5e48bc3000e0a1401d81a300162f1c05c86e901920082005c00703462f0c2a0803b050a000c24085ad05ca12cc05e8085001602f41728435033a1ba401c8c4d06a9001e5dd8bc301722f1c29d80030bf201ac00f880a8007020469c8007178e003c03c8bc3086a2e340018bbb0346150401d8285017a181c5ed803f1cbe0062007c0811a72003c5e48007178e020405c8bc3050a068c064803b0dd210d405e8bdb0a822cf45c6800515fe005c146873b19ca0ffc3ea86691576004c40a4017978610d4142803b017a2f6c2a080430fc9004e105830c80230c9c01d8e631796099c16f400f9776001c05c8bc6800f045c5e18007064e003c22880bd086a2e1c0768cea800f02045f6800717860b942a58bcb00d60cb401b400b817210d401d80b7170e068c14280bd171a14b400982a504ed001e08b851d178614ec0188e89000a38240078d831bea33a41b681631776200c06b8d3d03e602e47fa8959017a02047bd8b8d1f4a3d9c21a86711c8a36740ee85b70d660aec64b80070c6a01ac3be85e3056a2c8c04e802f053633ac2ec827901da06fc52c81311789001e29d8bbb01723fd46fa8ce91f4a2f24805846f123e01d400d877d118239147948f1514de346400581e3042639744fc85d1000e08aa007c08117da2f0c0078327002e2f0c17284350a76003c0088bc30a7601ac21a8327171a01e4022822519c2000c020894500a1005e4c18bba80232284372400f81022fb45c68a39001e2684658400f97860044172853b12b22bfc5cd8cfd17760674596803b029e245c19a857500aa01fc00781971a1d00465e1853b000a2e3403582e519fa256403c87ff007a2f2431a8017006614c419680110ae900f65e1853b000a2e3403580790ffe0b94357830119fa25640268c350baa00f452c82ed051e0c540a4816b137200cc28f84d6807b2f0c29d8005171a01ac03c87ff017202dc172895915fe2e6c357830119fa30d42ea8a5905da0c540a4816b0066135c2908115008d005e29d8b050c6a10d4335818d156a2f14112803d002e256c2f18b25128a2cf4028c5c701062f62027c09d0239013603c8c351651011e5e38dfd09ba1062021c29b00f202746848574806709bc51c866b006616146a0820f0e562ad400b803d15f9010631a85e3164900fe19a832d14b2181a009c541178e0b941e7846f086a0a1401d8bdb0346259419a832d00720c540098dc3031e06740a58d030b62046c0ea8067040a03e43be83bb0bc60ad42364039866a10d45ed857500fe03e408c80551a1d00de52c8606806728e40198d4113e900d65e483a102f500ce51c866b0c6a2c1439a891b031a25cc055863e805f02f415a80ef19d500ae40c8817113a19b42bd80fc804b086c1d5872f02de160a011c53b00d6260c19686468043068c2a0803b050a10d42fc80bd116e2f6c11082230aea1f9200fc32d02c900760a88b2c80373dec338870280332f0c10b8a590aea2c4200bc26f05de27d4620401593423642003c5c704be1e3a000c00101ce006400385f9047d001e00c8007047e0002004c29b013a08ca003c0e71656001c5e3800108c22ef2003c001003224c4003821b16c2377c0b783aa800f2f1c5e1800701ce00a405c8bba800f001c5e380e70032009c06540079776086c5e38bbd0002006429f861f0101000e31a8b3d15ba215447a4001802a2f0c073801701be000c5de80011776001c0048959171a006457b86350f7602e43be85e3178e09ac5918c490e7217645ad8b51145a25c4027809d0536189452c8dbb0352205a00bc00717862e3436a8709177a00045dd822712b2099c00c80e7064e18d43dd80170bc606e470c873910ca31ac1ab85ff08b622b40da847b042e0572003c007002b1d645de401194b20572003c007177a0064001800117761df4135400b824a346401082130491002659c827c800f039c00e85ed0bea000c5c6801b1ece3dec3388d6d0802391400580c1000237d42348a63002a360c5de8e5d058600946ce8bc301be3e9400c8bbb0c6a1df42f18803160a3ca44ac80b90c2a008c5918c49056a3c545e38ff515b22b7c01f8b5b16a228b426285b71aca18c474487010ed6125c0288007110a12240928c971f062dac0f2800901ce2f0c61a80b105f500268048a6900120044156810b0a11007600e801b1ece3dec3388d6d0802391400580c1000237d42348a63002a360c5de8e5d058600946ce8bc301ce037c7d2829b013a00640018bbb0c6a1df42f18803160a3ca45c68959017218546248b231e2a3fd456c8adf145a28dc2ec8b510b6e3594380876b00a229bc35982bb192e008c01f8e89110a06947c18b6b03ca007c0738bc3186a03fc36540239786039c00a80df1f4a) (ReplayFast.packedGroup 4 0x11fc5e1826712860bf46fc800b0b1600245d385e313861e4433488dd0d462f5402582c512ed00265e3806b00f21ffc21a80bd12a625144768857010600245ec80f10a5a14c4196812e801310d429d8b8700d60cb42ba8a59014e0022009cbbb050a00ec0d186e901922f6c03c87e50a5a0cd400c882a801f2d8c5c9864517ae009c02d400d9786000c5c98bbf177600ec21a80bd050a068c064819d05ca00e44e8400b800e000c5e18635003a1f2a003c0031b96000c3e88aff017a002c5e18b9316ba00ec1428bc9086a2f6c00680030d0a2f0c003819d00061f4457f80bd001600ec1428b9316ba068c5c28039130500365e380d50172068c3748b850fca35d4021400780061a1400188b317921b7c17a80068017000c6ba800a800f02e45e38bc30a760a6c035800680172eec05c8bc712b22f0c001829b17922c5c29d806b000f027403c8c3501d5000e4ac800d0006003c003800b171a2cfc499400f97da02f42fc813e8017002c5e38bc3001a152c01d8285000e000c21a85ad05ca01c40078081070e0b845f6857508ee336403e86e8801f2be45c68ad3086a030c011400d8006002c5e3800717761eec5c682fd1655002e0058bed178602e45dd82850346032401d86e900060082005c007171a092a003c00701022fb2003cbc90006)) (q (ReplayFast.packedGroup 3 0xc00380050bf62e347248bc7083e260a003caff000600142ff8b8d17761eec4ac8aca800b10a4001c003000e00144ac8a48800b2f0c0018005172600245e18005064e10d400187d104ce274412a80050092000a004cbbb050a068c3068abd00210016003800515f2000c3e88b9312b20bf46fc800b00121b9c007800d178d002600280030fa2001c57c8959017a2e4c17e829b0012268400a8be1157e152436f809d089218642ec8b5116b636ec50f8bbb0c4a00aa004c00700061f445c982fd17862be44ac8df9017a10d4009800700061f445c982fd12b22be44a18bc71656000c3e880071726190c56f8af912b2) (ReplayFast.packedGroup 0 0x2ef43ac800300021d62001c003000e00142ff8d38800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808040800900000048000200000000000000000a000000090000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808040800900000048000200000000000000000a000000090000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808040800900000048000200000000000000000a000000090000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 55, 85, 87, 157, 175, 178, 204, 207, 219, 226, 235, 243] 0x808040800900000048000200000000000000000a000000090000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
