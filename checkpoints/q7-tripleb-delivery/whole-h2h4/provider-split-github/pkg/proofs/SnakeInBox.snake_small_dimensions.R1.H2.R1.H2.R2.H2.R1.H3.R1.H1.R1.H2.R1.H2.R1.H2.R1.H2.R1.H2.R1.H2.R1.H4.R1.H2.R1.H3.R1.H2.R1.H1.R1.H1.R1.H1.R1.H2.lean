import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45a839)) (.fork (leaf 0x1ca1b432863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b635469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5)) (.fork (leaf 0x14227c4e899) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13a844))) (.fork (.fork (leaf 0x104159) (leaf 0xba56d236)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744a81d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3785f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17e2dc578a7)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1de344678cb)) (.fork (leaf 0x1021c437831) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a62cc49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xca58d240)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b45282d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x14e29451883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433829) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1141f7)) (.fork (leaf 0x14227c4d897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b23544c859)) (.fork (leaf 0x1922a444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb255d2b8)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722a452889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd1d9c336)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xea19422825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1762744d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x1021e434839) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622b45288d) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x5b036)) (.fork (leaf 0x1822844f891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbf57723a)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c32849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0x14624c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1de3ac678cb)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2bc53827) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xce595242)) (leaf 0x1ee2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822f45a89d)) (.fork (leaf 0xee1a433827) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422744d81d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d636c678cb)) (.fork (leaf 0xde19c2782f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a228448889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc6d8623e)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x18e31461883)) (.fork (leaf 0x1d61ac3184b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1be27c4781f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f636c6985b)) (.fork (leaf 0x15626c45883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb6565234)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e234467891)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x132834))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63bc768eb)) (.fork (leaf 0x13225c4a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd5da4246)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca1d434865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b875) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21b42682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e2444788b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xbd5732e4)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b235c6a859)) (.fork (leaf 0x20220430841) (leaf 0x1368bc))) (.fork (.fork (leaf 0x104151) (leaf 0x1f63ac5d8ab)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e32c6384f)) (.fork (leaf 0xf61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x101147) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10f1a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b472865)) (.fork (leaf 0x16a2744a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x121812)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc34867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3646b897)) (.fork (leaf 0x1f61ec3985b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11620c05803)) (.fork (leaf 0x1c629c51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224446889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61bc35863) (leaf 0x12a824))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13e25c4781f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19623445883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb4561234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce19431823) (leaf 0x123896)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1f62ec5989b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023c440871)) (.fork (leaf 0x1622b44682d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x72064)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x15224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1422741081d)) (.fork (leaf 0x1622a453889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x122894)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2d45683d)) (.fork (leaf 0xde19c31827) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021f42e83d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec4f89b)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d636c658c3)) (.fork (leaf 0x10116f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d2394718c5)) (.fork (leaf 0x13625c49883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc8589310)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a632c61883)) (.fork (leaf 0xe21b435865) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb8569236)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x20230440841)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1422644a889) (leaf 0x141852))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x124898)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62f45d89b)) (.fork (leaf 0xea1a432845) (leaf 0x12581a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1dc33837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762bc5588b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354648c5)) (.fork (leaf 0x1da1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7)) (.fork (leaf 0x1822844f89d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x11218d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbc5712e0)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x128820))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1da3ac568ab)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3446788f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d452825) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13a2644a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xcb58f240)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde1a433863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61cc3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023846e8d1)) (.fork (leaf 0x16224447889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc3d802fe)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13623445883) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb355f2bc)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1d439855) (leaf 0x105603262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1722c454889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1ca1d432825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3646a895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2c45688d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae33c63847)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x6a054)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc05792f0)) (leaf 0x16a2cc51833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21a433865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b859)) (.fork (leaf 0x18628c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd212422809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1101a7) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x10915f) (leaf 0xcf597242)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1bc33863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a26c4a81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x104a07) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10d1e3)) (.fork (leaf 0x340580a012223846010) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c631461883)) (.fork (leaf 0x1d61ac2582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f636c6585b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11b806)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c48851)) (.fork (leaf 0x10c175) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1722644b889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd65a5348)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xea1b432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e43a869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11d80a)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646b899)) (.fork (leaf 0x14622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1cc29833) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1da39462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xcd593242)) (leaf 0x1ee2fc5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xde1a433827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1422744d895) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c63897)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x14620c11803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11f88e)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x202304588a1)) (.fork (leaf 0x1d61bc3584b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15623c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb5563234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d432855) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1622b41882d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd4da2246)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b45288d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e88c)) (leaf 0x1111b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235464859)) (.fork (leaf 0x15226444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb155b2b4)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xda19416825)) (.fork (leaf 0x1d22a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd159b244)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee1bc33827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744a88d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1da394568a5)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c658c7)) (.fork (leaf 0x1021c437869) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x103145) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea39471865)) (.fork (leaf 0x16626c49883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x120890)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b435865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb956b236)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc39837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xda19426845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b22644a889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd85a9248)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea1b434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x85)) (.fork (leaf 0x14227c4e891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10f18d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbbd702de)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023c4688b1)) (.fork (leaf 0x17a2844e88d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1622bc568ab)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021c436869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2b452825) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xcad8e240)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2f45682d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629451883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f2fc)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf21a432849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e2844f81f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x11e23445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xde19c17827)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x140850))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1d432845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b62744d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235462855)) (.fork (leaf 0x1021e42c839) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x1622b45282d) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6604c)) (.fork (leaf 0x1c22844f891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbfd782ee)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219c32829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x18624c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63ac6d8cb)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xced96242)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45689d)) (.fork (leaf 0xd219c23827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2744d895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae34c63897)) (.fork (leaf 0x102a03) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc5588f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1a22c448889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc758723e)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a631461883)) (.fork (leaf 0x1d61ac3182b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10ea1b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19626c45883) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb6d66234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e234467851)) (.fork (leaf 0x102175) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd5da4346)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1ca1a432845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d638c6586b)) (.fork (leaf 0x17627c4e89b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021e43b869) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x10e1c5)) (.fork (leaf 0x1da1c43684d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15e27c4888f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbdd742e6)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2844e81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x12622c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c6588f)) (.fork (leaf 0xea1cc29833) (leaf 0x130830))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x121892)) (leaf 0x17e2dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433847) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12620c09803)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x202384688a1)) (.fork (leaf 0x16224446889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11f80e)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be36c6985b)) (.fork (leaf 0x13623c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c64851)) (.fork (leaf 0x1ea1d439855) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd45a1246)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e440879)) (.fork (leaf 0x1da2c45682d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x79072)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11e80c)) (leaf 0x3643c85d0b616628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf21a433849) (leaf 0x129822))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19224444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb0d5a2b2)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x14227c1081f)) (.fork (leaf 0x1722a453889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e2644b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xd0d9a244)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xee1bc33847) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3ac678af)) (.fork (leaf 0x17a2744d81d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17a2d4568a5)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d636c6588b)) (.fork (leaf 0x10a16f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239471865)) (.fork (leaf 0x16625c49883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x120810)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c634c61883)) (.fork (leaf 0xe21b43584d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb8d6a236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba15426845)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63b47586b)) (.fork (leaf 0x1722644a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd7da8248)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xea1a432825) (leaf 0x12589a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e2744d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b635c69853)) (.fork (leaf 0x1ee1dc33837) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca35462845)) (.fork (leaf 0xe21b43284d) (leaf 0x12c828))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x87)) (.fork (leaf 0x1c22844f89d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbcd722e2)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822fc5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744681d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043c861) (leaf 0x13683c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1de3ac578ab)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1d439833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x13a2540e815)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d2394628a5)) (.fork (leaf 0x16a2644a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xcbd9031e)) (leaf 0x1722dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d234464889)) (.fork (leaf 0x1de1bc35867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1a224447889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc4581300)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61b435863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63746d85b)) (.fork (leaf 0x15623445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11a804)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc32855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb613425843) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22c454889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xce19431843) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc5583b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2c45688d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x6b056)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe21a433849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0x13224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1be36c6b8d3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de33c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf616c1d81b)) (.fork (leaf 0x15229c52889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2744a815) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x122814)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde19c31847) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ba2744d88d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021f43a83d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc5382f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d633c6584b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x19222424809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10f1e3)) (.fork (leaf 0x13625449883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc7d8830e)) (leaf 0x1722dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c631c61883)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13a2444688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb7d68236)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1b22644b889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x124818)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ca1d436865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13e2744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e43a839) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5a034)) (.fork (leaf 0x14227c4c821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11d88a)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21a433865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0x18622c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c678c7)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de33c6388f)) (.fork (leaf 0xe618c29833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ca31452865)) (.fork (leaf 0x16a2744c895) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xcdd94242)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xee1a433847) (leaf 0x12781e))) (.fork (.fork (leaf 0x10b139) (leaf 0x1da3945686d)) (.fork (leaf 0x17a2844e89b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1f61ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d633c658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x18620c21803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61bc3582b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e27c4781f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19623c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb5d64234)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c234467851)) (.fork (leaf 0x1ea1d432855) (leaf 0x107607262))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1131e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd55a3246)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2944682d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x610a212422843084)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11018f) (leaf 0x13c848))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21a433849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23646a899)) (.fork (leaf 0x19226444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb1d5c2b6)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x15a29416825)) (.fork (leaf 0x1622a452889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xee19c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x114a27)) (.fork (leaf 0x1ba2844e895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021fc3b85f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3945a8a5)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be344678cb)) (.fork (leaf 0x1021c437851) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc9d8c240)) (leaf 0x17e2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x15a2744680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb9d6c236)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213425845) (leaf 0xea1942a845)) (.fork (leaf 0x1d62b45588b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1722844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xd8daa248)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17bc54b401984462a2c007800d151e0224361808d028a00640a4434985ca0b7c0d04347883210840378451034d0b6617882d8866f24d40b4893a8663072c35a86f90d59096612c8af504a50cbe0ed8a8c864f20bc41b8aa6864b1494106819b049d0c8e52d8a9085bb250c16e431f930225f4553431987660e6c18ac35706b20682174c2cf123e0b764a381ac85b72a344f9875485b30ba40d042d78a021f8a089c113022a069a16aca5509b10b4e47c88fb03490b461e78a97128624fa167ca95123605b448f42cd89d61eaa165c34f06960682164c35506a60682163c331066e069a160cf271e6d08ee11d8d7e857b08ec6be42bb847635ea15bc23b1af10ace11d8d768413082464942af84123242151c209191d0a861048c8c853f0824645421b8436321214ec21b19050a6610d8c80852f086c63f4295843631f210ec21d18cd0a4e10e8c6485230874631428f843a3182145c21d18bd0a260058c56844f089c600427f844e2ffa13ec22717f909ee1138bfa843308645ef421f843e2f3a13cc21f179908861108bc0842b08845df420b9762082c10a8ba284eb082c5cf426f950e1b4a136ca830d8d09ae543859c849b2a0c2c0414595020512044ca810111092e1d6839a848f2a343ad8b270eb1090e3af86bb0e5909063488693154d015602a804f00a619cc42c8a8c847f042c544423b9ae600046ba423798d21b0c635423383ae2a32117c08100f508b60d8872e80872a4c1848043062108ae545872d16421caa114cbd717b2088e2eb8a8e843b316c0e58c5c843731e463d815f82be1b44548415f82be2a3210bcc6915be31aa109cc95192e062e0c5819715161bd45464209990e073c6444207988e311456c8c1a801730140058225044e31041038bf11802304c0058227043231041038c43184e30a460d8c0f17fe08a45f74207986230bc5f38acb17d1002e115822d044e300c1128bf504462f9410f8bd5043a082410982170436081c0058f351e662d92005c00b16e5081e1038b808437086c5c54217842e2e62109c213175108261048bb8843b08745e3422d982e3012115c227044a08646158c2d183630146098c0117e608a65ef8bd7158e2f62105c20b171a06cc5c7420b84162e42113cbf7039a2fe2112c21904462f8a10cc225044e086410a820b17662ed45d68ba117462e745c880bf171d089e1108bc2844b087c5e842238446088410e8bc48447087c5e942219776000c5de421f979207145e5421d841208645db4209842608245d34213842e084c5cb42178436085c5c4421b843608747998f3116c508760058b708437081c5bf4219841208545d24209842608245ca4213842e084c5c34217842e08647988f2f16c108660058b6e842f081c5be42158412082c5c94209842608245c24213842608547978f2d16bd08560058b6c8427081c5bd420b84122e0c10582131e563ca45ad421380162da2105c20716ed0826104820b1e5a3cac5ae420b80162daa104cb79040f2a145ba400b95022d9a004c009163e002a102c009163a002a101c0091636002a100c0091632002a0f1c0091626002a003c00915f2002a002c005156e001a0e7c005156a001a0e6c0051566001a001c0051562001a000c001155e000a0e5c001155a000a0e2c0011556000a0d9c0011552000a0d6ca8715062a8a0d3ca8515022a820d2ca83150e2a7a0d0ca81150a2a720c2ca79001505de521800a82eb290400541739356002a0b8c9a7001505be452800682db2284003416b913e001a0b4c89b000d059e44c800682cb225c003416390f6000a0b0c8770005057643a800282b721cc001415790da002a0aac86900150546433800a829f1b9c003414d8dca001a0a5c6e1000d051e36f800682871b74003413d8db6001a09cc6d9000d04de36b800682671aac00141318d52000a097c6a3000504763508002821f180c003410d8c02001a07dc5ff000d03e62fc800681ef17dc00340f58be6001a079c5bf000503c62de800281d716dc00140e98b66001a072c5b1000d03662d7800681af16b400340d58b56001a069c5a9000d03462d38006819f169400340cd8b46001a065c5a1000d03262b88002818f15b400140c58ad2000a061c567000503062b28002817f158c00140bd800e158400240bb800e157c00240b9800e157400240b7800e156c00240b5800e156400240b3800e155c00240b18006155400040af8006154c00040ad8006154400040ab8006153c00040a98006153400040a78006152c00040a58a860022051c541001102862868008813f142c004409d897e002204dc4bd001102661ef8008812f0f74004409587b60022049c3d90011024616d8004810f0b64002408385ae001203fc2d3000901e6151800080ef0a74000407585320022039c297001101c6148800880df05bc002406d82d60012035c165000901a60b1800480cf04cc0004065825e0002031c0a700090186051800480bf027c002405d80f2000202dc0730001012e0388000809301b4002404580d60012021c067000900de03280048053018c002402780c20012012c0290001008e0028025000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2a42301c7af151d18063d68a8e8bff1ecc54745fd8fc62a422fdc7df152117e6003886e8bef1d5c54645f58eb22a322f9c72f15150d9e1b38a948be3000443e4203840629922f7c005115517b6102853a8bbb073430245db92422a522ecc93d152d175e49b8a968b8f24fc54b45c5923a2a52137c15f04dd170e00082a48b83247c54a45b5800616d22dfc1e3135916f60e5813486cb0d9454a436986d22a521b7c36f15290f860f183e086db0db454a45bb839e1baa03dc1c500f50c261848a928b7306cc01541dd83ba2a32183c3071525131610084c483b3076454641bf837e2a2a0dcc1b9151506d60da8a8a837706ec54541bd837a2a2a2dbc1cb0d590a6e003829a86230c44549430f861e2a4a185c30b152516ce3958a8a8b631c9454545af8e5a2a2a2d6c727151516ae1028a7a8b5324ec54b45a7926a2a5a004c00914fd16963d58a8e8213042454444d389a62a6a2d1c679151116860e285c28b3b19cc544459b8cf62a222ccc6751511151633b8a88852300242a2426d9516050409b811d04d909f60e587950d5a1b3c548403d807a2a4a110c29104fa313c1038c45188e31443448c31186a307c1108c0484fb09f42cc827d180a08846108c0904f614441148279042a14f413a8b9b15762e722cccc1b183e301411045859c6e10e471c41b7836e2a2a2c0c8290baa19622bac78305b915ce665876719990fbe1f781a08ae325644af8aa68a7b14f45d7452f8a5e3bea2b7c52f1df109f613e8c3a845308a45ed45118a222faa2b6c1ed0eea2a322b5ca93007201241854569951e174c2b3ca8f0fda1eba19ccde3067237922b2cd1d0fe2347a2b1ca8f0fd61aec3d94561951e2a443f587b3026e1f922afce37129238e203fca93061201fc185455d8ee607fc0d6855b800a069a2accd59050e355a2abc7dd15210c361868a928aab2a4c1888ab90619016602c85991511154e51585008aa3149c12d41df83be2a322a7c39f16060e622a6c94512822a9a2a5c2b50a93139c20c45478df21bfc0d24287850e2a4442f8a888a870984128454184c2094429fc20f041a06821e5c3c907962a241bbc5eb0ce50a261bb894915290896386870f034908761f5847f0831086e0d9857484331c2438181a4842f2a3c3d98b3f0f5d082635c87aa8017085c29f82090436087c63b821d0016301410c8c0f0512081c611400b8512081c1128c27187e002c62c453f8426328210bccb5196614fc6518217194914fe10f8c73053a0abc149c213193d087e149853f04fa30fc10f8225185114fe62a827d187230bc6188c53188e2b6c622427d843e309460282218416302a10fc20b04323042105c27d0a7e150410f82210a7a082a2a0c22917b914fe2888bec8a7b14f45448bab0b322eb229ecbab00b22eb229ccd65000e359a29bcd9f000a36821ecca931b5a0bbc6d743cf87b22a2473583cf1cd90f6673583d91cd914ce76684611d9d14be54d8ef709d23bd213fcf17040a3c62113cf1f00123c82112c219182a089c288822517e1086613f852f04520862297c51117dd148654b8d91112a364a28fc6c10f5514560a981e503bd144e54681e9008e0cba288cbe7011a2fa2287cc45188e1a7c34c81ac83b737746f88df31bc637946eb8b0b1b9d075e2bd865480d72a340eb806b03b514360d681cd034d142e2be872e8a1313a426d450380020b9c281450791b2238c2c684fd035a23a455344fd91ce13f2282ca31144e2872281c2ab0549140650f8b51143113fe3d88a8e89fb23b40d644f9896a13c227ac6090af615d2279c6070c1206921a1c343152513c645888b7073513ae547813d026e1eb226bca8d0eaa04e407481ac821b2a2407b810d0ce9132648c8a9489871ea45474139951a117c09c875489830d1419e81a6897f2a3442c86cf08bd12f650c8b47144112ee26b8a9a897326bc4d881a4896f1ca454544b587662a4a253ca890cee11ec24dc6830359125e1e4839c810f2a4c188804308421064043806f034d124e295839c891722bc45a81a480b3166c02c8a8c830b114422981a682a305c40a88185154d121654a891f169a248223dca890cee03d4339447192362a52233c95d12c206b2230c4931525117e3a88a8c88bb114c09f841c88b7114c09f841e88b30a0422bc17b04b111063bf8785154d10e64ab8951035900b60168a92886f24e454b443599a2339a213cb250cf910964918a9482c70f940b14415927e2ccc49e415b952e224c0ad893c881f2a340f08ae3065d044654482810221103677082011dc5102e0888a8888130e7458683988807381c70e44019cee078c73c43db9e020f6a085ca890502042a1fcc99b152d0fde58784d887bf1f9c54843dd87d6134a1c2c3851e150f6e1c28f0887b3268454b43d790b22a420b1c4e709b504be0b1812e87ab19e4591867a84232a441088a8f0fd61f9a1e9c6330c7e19e21e8c9a30b2e0de21e2c6070b850efe448893c872f28ec50d43958ec21d9455343919d621154759438b91c62c9c470438992a62a9a1c2cf0504063c1a1c1cb1107410de65448673166a19d21b9c89303490dae416860b0ca90d8654b8991127907860f08a8c86bf20d454740fb81f6052c0d6435d8caa2cd43294355821a06b21a7ca8b0e4e2d0c392412f825e0692174c89311b105261748a94828b080c28a408d9522) (ReplayFast.packedGroup 6 0xb9c29f47b7952e22442e3816f11c51ece3d682dd0b511ec604d8aa48f5f224447147ad952e2ccc2f187448f570ebc1cd47a98b5a03542d7479f944e28b4553479d8a8e28623cdcb3b096d1e5674c87939d523ae2144c289034d1e1676b84b31db11e063308401070a15bc14983db05391dfe2268aa48efb098422c421195221cec59982108ef31fb40d647778fda17723b4c2f905e614fa3adc39f160e0e6a376c6ed0de206923acccfb1a211d5e3a98b4f0eab163c51d88de8ea7163c51d88dc8ea32a5c54485eb0b520cdc1aa85a28e9f1aec2d2474b8fda178c2fe47439512266c3a14745952e0b740d688910b8d1d0e54485eb0b2e16723a0c5c90b411cfe1d7839e8e7b093c57482548e772a4436687eb0c1d1ce654486810bc2168a108c21115211cde2f385a08e6b175441a86548e671bcc385854315151cbe12f827104b1084636682108e5b2a540d682dd0ba6176a277ca5509de2a52395c8f311de2a9a394c6810b9e1962393c8270dd62092392ca31144a288238eca93090600ec184471b834a1c1410d4719946e002238bc8270dde209238aca8b03722b740df47098bbe1a0433f47058e0a1c040d246f7951a28d43b286288deb236446e816709ad1bae37d86f703490ffe1ff8a9a8dd31c1c51d8a1686170c2c57e830e8dcf1afc30046e5904e1bf4412410f952a174c301810f0b810fbe1f683ee8dc70aa42e146e1805e05f42dc416382c62a6a36eca9300661b7236fc3fd07f606820f2c1e503d2069a36eca93056a124418444dd89ce137236dca8b007207a40dd45538dfa154a36cc031033216e236bc61b0b411b5617d82fd03411b4e44985f085730ae454942b79d0e398c15b46d19c7a393a363ce111c59192e7088e268c9337a46ff463f84f2374a31dcdbf1ba514e66df8dd88a4314e429046399a4634da31acd231a7918ce67b8d0c8b3f33dc689429f853e339a109c213198515766548cc28ab3084c65e4537995232f21ecc3d90c96384a1ecc2b30c923802159c2970ab237aa14bc2790a6e375213cc3d904f20a5c1598d8887b30f646e042798a7a09e431f8d4e8a7b14d431d8d388a6b14cc31c8d248a67143431a8d0e8a1b14343198cf88a1b0a7c29e8ce8853f0a5414f8cd2852b084c14a8cbe845f071400982c9045d084e1458213195500ae007800d0366013c1a4802a868b0d1447588f5067a1432297c76d03f615721c0ca750da90b0653a859e855f14d41c0420b84160aba114c20b186a08a42998c4c8517082c14582c1186d1036206852e8cc7103433146618cc2198a362ceaf1d7d1ade7568ebe8d673abc75e46ad9d5a3af2355ce8d1d3d1aa67468e9c8d4f396c15e46a59c66392a351ce351c911a867198e488d27381c70f467d9c12387233dcddf1be919e66f08df48cef377c6fb46759bc237da339c2a31b9508ee6a1823a8ce3351411d466d9a3234ba335cd1b1a6119a66778d028017002c66f466780163372157cc350515082e157820b18190abe6048c20844f3c3c113429d9e1a089a149cf0d1e25087e10f8cc684eb087c662400b843e002c664422184ea32b210fc66705260abc14e8221043e31d2333c2751961199613a8cae844f3c4411343859e060e12297cef30a5d198e778852e8adf3bb42b7440d9d961032330cec908191446763851088033b1428842bd9cd20af215dce6705750f3e7328401079e39c2200c4011cf9192e6fe86499bce15666e8853787b236f2151cd8f05450a866c682a08533362c14c45219b0e0a5a1ecc2b307b214dc6c285211b2914de29b8da287b30f646d8423b9aaa08ea147cd53051d09ee6a8827a8a73353413c42b38c7e0acc29c8d4b0ab2356a29cc5391ad118fe69a863b9a4218e6685863599ea18ce672853d999e0a7e65d82958426329a145cc4b0451084e2998213053e0a546368c490515084e1098c988a6730cc160cc09183908565ce821484ff2e6c10a42278582089c13f8f1c844f089c79242c1858214cc13f8f1a8a67089c791440d881a3b7c2998ed4881b103477445118a223b742998ed28a23103477342bd857a0f3c73a42bd88023a0215dc2bb079e39ca15dc4011cfd0ade15b83cf1cdd0ade2008e7a85470a8c15b85211b390ade29b8daa85470f646dc42a185420a8c2908d9a854714dc6d442a187b236da14cc299054214846cc42a18a6e369a14cc3d91b690a5e14b82990a42365a14cc5371b490a5e1ec8db2847708ec14b85591ac50a5e29c8d70851f0af414785591ac10a3e29c8d6e84f70aec13d85591abd09ee29c8d6c84f30adc13c85591ab909e629c8d6a84eb09d4151822118e20a6213ac213193908a611482a1052e0a3c63742298426326a10ac27b0a2208a413c821504ea14f2317c99d152d13d62a3848b034a164c27a43e98312150a09ac1cb07d204ec09a450b95161d8c285462d836613d2152c00105560f9c15241e383c625644d6462b932226741d04051809a2a340288a3b0ea118160e5818f02b204d21e2c1c507890f4e1e98a8887a30f44544424384862a2a29dc6571656197228dc25115d60952240ca8f0f662cb43d8420587620814240851b0a7513662e981cd0ffa257c30244d59536136458884d489b72a6c26d8af509a90cde19b8a968c531d54546462789b22a6a268c4d11535189626d8a9a8c1f1f9454846098fc2))) (q (q (ReplayFast.packedGroup 6 0x269e48189050349269648285e90b410d4e1a982a905be21aa23ec19d001a0bc401887fa88f311f423c49699a5a341c68843d587aa2a223fdc1a10b711bc62ca86f10fe715ec10d46c98fe61b240d646c39a3a1fec68f456b951609840dc414592d205120a0c1410d862a2a03fc07f0ad6069a4d1c94b1d3126862e881ac82cf059c1c5499d811a169a4c5c8270b4925ce54a836f158a0da24b5c6bb035925a64a48a9692332a340ee8abf03bd1e161dd8784921f27742f741bb951605040dd4857827e114c211405f847e017c084484b9b9e37bc6dd863a8e6f187439b478d8f1a2a423f1ca8d1096215a0ffcccb199a07ec0ff81a689371a0424d478595260ad423f83088b3706dc03681b88a8b2a242a28b2f0b3511160af84448f03045c08c8aa4812302440d3471795161b0451585ac8d8b214c38b43dd9536139c1ee46a98066061c0db46a7839e06b2212c77703590aee54a84250b8909fe13f8eab0d8a24643c0423784fe243c3c28ddd0cea100c35086a70d521f8c74c8e8b0576395c7228e2f1c32076c7024221846e32e45468a8b194a07b41108cc119a9259613f87e292c309fc3c04665921e1a9a15bc785121e0ada1e7c90f079d148611b866484f31f1c2904215846e1f1c10a82791bb10a663e382988a6b08dc10a85351a790a863e382a08ce71f1c3394275846e09d24afc2370441084e10a82370425087e11b821e87b308543e3823707b2389a14bc2370f8e085414b463f842a08dc3e3863e8a6708dc10a85328567085411b87c7056637fa2acc215046e156229ec237042a14f24aec215046e14d469b429f846e085414f4295846e085414a428b846e08541454207846e0854103450d846e08542868d128cd3002c334466184fe1982206c27f0819198e13f86628a2309fc288440184fe1002355c7850d55256e3c286a892b3243c15d42bd921e397415e49538f0a3a224a5c7851d1524fe3088615034924be414892e927b063c0c981a09277069c0c282b1083524e60cd819d03411ffe5128a29154d129e54480b70b16129a3fdc7ff0ff606b249bca8f0f0e24d63f6821687c30ccc1f08aa4925f214c38388249253378c1a28de49117260c4454923952600c4185492185ce0bb40d0491f951a28ec26b8754923b060c2a1491b988e1a2462249199d763a847524915910a06b2489ca8b0af620d42d64335842a08dc14a8435053e15cc65c433386660cd45524911932225ea407c80f152d161e2c385790435089e1c2856f07b6089a2fdc5fb1696155a3c6c78d151d015602a85b8921b209c54746678c5e2644204400b846e199c4888cb710ea2434005491184ea002a43ac1ed19451e1674183ff1d0908de6348c6b0f0a08dc547478582822a2a13fced90f0a21d210ac911042a15fc13f491195162a4c13f803f0429243e73083bd1cbd089e78a8226921b088410f45e58c3a17942d048ed85021f9a46ec187114123260c488c5894611da461c5731949230654686cd0eda17d245fc2670fbe169245bc187113905b60b681650bb112ce25984a5143522ae0ca8197143122a60d282190c42164410d48a78966129451048a5834a1ae410c8a8f034a12e413e40eb875e0e92060c0eb01820692451c61d0c4206920e3ca8b113a00bc0e387148e971d2c54848a1809e22722e3ca5b0c49059e0b781670b8d0b162e1886b058a28ec46c489f951606942a386b50f51227601785b8819f033c06c85989137030405f859c9133168c066859c86db088c2ea836c912f1a143438aa6911b2a5415c888b8baa11c2212cb2b0849222627f8b290dcd221e54481ad0b1a129a43eca8d1476165c10c86f490f72a2434085df0b4521e6252847690ef17941e2487594762a32373ca8f0fd61b9a27fca8f0fd61afc27f4873855a21aa438ca3b0b2e2362437c187151521b641e883504a605ec545414b8b4a052c301474f951e20d43a7486b8586170a1dec86b077a2a4a435c98b152921a6544858d10c9219e01985b881af039406b865290cb2a242f583788d171a343458aa690c709840c4825290c32a343af86cd048d11e623c8aa490bf1d7c0d640f78b4e1edc2e380f70359215e3b0862890933a9475a41f7999607dc66647f39a3a1fcc68f48458ae632e429b44ed891a13b2421ca8f0fda174c105482b951e20bc3f4848089db13b42f642299c2a38ac720420b951e180459d8602840f082c10382288fbf09843ef8a8e9043370c6eb481b99961dec66641ed999607b466640359516069c0f280350e29206606c84b6902f1dfc2104449888a2c04224481395161aec3bd85ae901f251c2f085a88f371e6c2d9480b99961dcc666480999e633ea403ca8d15221b342fa814d07bd20165468a910d9a183c0a685f48feb0a0412946af8a8e1aba364cd1d0fea347a233ce3708ce38e21c0c5fd027a155a137c26f07021b22401c4b31519200613982528ffb23745a788de8ff31ad40d247e784c205ec12947e599961db466647e39d420e443568ea91d721e023d9c7b3152d1dfe227877e8fc3171c07b85a68d5f1abc2db47d78fd21f5a3efc6c115151f663ec8a888fbb06943edc1b30a7d1f6614081088faf1fbc55347d59c5e39123e7c07d00f51f267228e5689af02dc05980d109ad1f1e6c082b91b051f161408195049d1f0606980cb0b311efe1d9839b05da) (ReplayFast.packedGroup 6 0x2c362738420961700fc32a4b07856a0c42378c61711661bc2582cc050ae62a2c0ff89d913c92c0e1e4839c87430f241d04b018a4e1eaa57fca97086e2d5c2eb45f1834a269c2f84afb89161ff257cc35b07312bde6028a89185e246c14a428b8516301255accfd1a222ad2579c9531bb52bc61d7839e95df2c5425d47918f1e1e440d2428b8516081c48d8c30943f287c5a98a1c95d70d141c546058dbe18120c8c19103320c52022c3c107560e7201bc037008a0c32509c3a914252ba60a085fe95cb37c40ed8de31bca2adc6e188eb0d862b8613d8d271a752b7e6f184c11bc9152e1f2854a95af260c56b4adb92421b7252fc56714bd2b6609d841880c70d9c031836e95af1754492427b8f8e09ea13cc7c704f10a3e3e3828e8ce31f1c338423b8f8e08ea14bc7c7052d18fe3e3863e85671f1c1594ad589ce0f9421049c38c1a270a569c3bb15290fbe1f78ad188fe11da567c6030b4a194c06680fa959b25e41cd44f195260d341d684f0959701342dc47d989c213940f5479589ca17b233ecdc31bba076c33a8e050cfa38643508e2f13d639143568a350f2a258202bca8900ae1f62564c60b10522092563c0b1015a2a342cb8a5c940726c45014ac58abe388a404cd2b12d2159440449ff9362154a403ca8d0b1e27fa402ca91100e2ccc4024a09951a22cc5044ac1952221343cb81a50d9e0f7a55fcccb0f06333255dca971122250c20a4ab9951a165c4298138956f378c47a8de4956b34a467886328e871d0c42c8a88956710640a0c141151d1d1640787449563163c3b186289343268454a4a838ebe2a543b18a8310bd2abe00281ac955b217c360822a843b087423f806f80de1082554c65315512aae2f3859c955320f412a49a193420522551c83d0b49295654a894314a92a8600b801106292a7e35d87eb0ebe16ea54ec4d70ead078e34b81e28f8f352441e8d46843f1f1c10f8a991981087e10f8cd89533332c6668cb915de32da543c523150b0d343d54a838ba20522099c0f102660692540c8930b26069253fc5eb11310afe15f85c294fb2a2c413871694f72a4c23f82ab0611172e30d861f034907ae0f581e7154916862e585a094f32a9c3f78a490c0529de54b85a716aa175a53ac975025a0e6a391c62f0731010e54983ad056a010a390c7210e461692539c53f07e216f2538cca50aba2a2c66a8cd703da32dc29b4a658b82298e1da8a9287470b841d14a618ad2297e0a581ac94bb2a3410c845e929b213c30585a28bfb0a1c2fe4389929a0e2252dca8b0ebe1af42d74895912a2a5a4a5c94b0435295644282ba8c5b02ac3164a3d89161bc2509c3b115490e8e1d683a292b72a244cd88648c5b151c316494b807e2a4a3ceca2b0f3919ae3358d151a0d1aae6178c05040d199633286aa857b0af43554299857a256a13dc27b053109d613a8cd88f8f087c66d46ab92961aaa1e7c94b1d350a8e1e78e3d1ca90a8615087c7054637324f8c2a11b91254e1508dc6879f0f3c4a949599cb22562116c57f0459274654b8a5b1521200e51e8802907b20f4547492f8972284a057c0af13a12226305892e84231e34108410f821e2a3a39bc8f70b9a1cda3efc9f1151d129e05a84a684cf098413387df0b5921ce4448a8e87cf0f9c439486d905221b2437c829107a20d443782528f7f2bd43df47338e0e1cca36bc7910b9a1b5a36cc2f10db108be006822e93cf01344f3435387f60d4a353c9050e6d130647584c111ea1a9a276c3b909d90c2e1858a9289d314a427484ba8113088c044455d8a421572529c287109e09622fdc5fb1521292e45d88b90349291e3178991073d22964528a8e948b12342438aa49487083c54d4a41813a2a9251fc6b50b49105620a8a9693a7274c74c4a359cae2562517c59708bd288e0c98a1580a616e2509c1a504321b3c3c48a02941f2a3442686f4941b0a1c1408a8d14760864504c5950de9281e2bf8308940b2a2c2bd871694071ae42db4a0186660c4243eca8d10fa21c21e2c5cb078921f6449887c93ff1d8c2fb49f994ce27de52785aa902f17b440b49f389da2a943bf8487084127c635887eb0bfd22fe20d8421028211842d643f187e20fcc0d042ef951e0bbc2d24839951e20e436082ef117d27be52d84db07ca2a6a088c111151115de2bb821a8223013408849ed87920e924f5c66512b527a66dd8dc293cf05f444e4343938a0d0c55249e5852a0a7c21a81ed196d0df61be8a970abe2a524f1c9831529278672089db92a6394c1e74441999611046664689999607e4666411f823e1a24544410b9512015c085485f8ec6217a2bacccb199a206c2ba47978f321e5c0d2437d9c6e0df471c49d9988e311408f891b1511275e2f58a9693ab295c44b49d392961f2671787c912b10d0e6f183431bc9274625c88830be127166f28de306822a4a368cde31616379215bc6d1056d241e4838a968f5f26443d749c3932e260c4bd41bf951606fc55e81bc937f17f45a0860889df13bc54747418f1617a43a049a58c2617243c589a49373060c0c381a085df2d2c261412d85de2a4a094c77f025204b40c240838106069a4dbca911a0e15946888d268f2b252c3ca40298052103a28ac515151926d64c88a969117222c54a49b3951e20d42b149ad951a1d7c36685f493572a3c3f5820a93532a4444c83810ea1)) (q (ReplayFast.packedGroup 6 0x26c549846908ca11b4237846b040a29041ad84cd09960c541a68a97006616e4184830d00b20ef41c383a910021284547814516492906039846d152211a4232846f08d62904234846508da11bc235887894832a3454d8a93040a1264250871d012e09743aa825315120a1c1fc859710ca2a5a400c25d0eaa094c143895a828b1dfc210842314a212140a081450fe2180204bca9314262a9418880970749081613182048eab0974400471d9536137c27b86248adf2a4c01985b906420c3201bcc4513b200dc0d344a98fda1fac3eb88e903590f6e0728754840b138c102409988d601cc2378251107a026c54785d508ca11a423680990682169459782630e7a01c40528a9316460f6c234846b1646026c0398a8f0baa11bc128883d08ca11b404c83410296169459782630e7a01c405285431526260c38e8a97151223dc0a487c51116035c54689cf0f620ea418888b109521d5a1edcb2506220ef41d487b1139e11c42648b55152d027e2b783da813701cc234846508da11bc235878d01362a3c2ea809982821cf412880a500e220f40d58263013e0c2418680991481027e5478a9b09be189c548809f05de2944210409b952e11ac23284690f1a2cbc0398a8f06822a4c236846f01361cf412880a500e2098c59283110932284a592c09d16492cbe54d84df0846027c3134b2594262a9404b839c895312a419948cb89be138c552434189de294420c409b91ee260c235846508d201cc54785d50f1a2a4c236846f10062c8c445873d04a20294038883d04c61c7454487c5151a2a4417787890f16273c525841d01421ec404d8a1306220ccc1a08b1f13220694449838a8e3b1c745498a9b0c1a0d74465803f013a0c241c38a1309be134a31fcb25180a306c5448c2f123618fa582cb25160919f65978b310cf9259659883cf12c927965928c0513c909fe598827e846f2cbc5988236866b2c94602833492c32cc44b247c796622582324cb2f0c9108565928c050f8e085229acc05164a14d2349cb2f0d25100e59784028427301410943d9965e301459287c707b114ce6028b250a650ace6028b2f164a0aca2accc050ab114f66028b250a7925766028b2512b90a7e6028b25053d0a566028294840f30141034435964a10d2286cb25180a1432334cb250cd1002e592800b19de34121c2cb3107090f6e59883da96172cbc7014a73964a33b2507cb2519d524465978e0480e7126403948cb95261c74585830c884f22c448841fd8baa20a40db80d30ca906de54988290b022d7429d40af884e168a039c46b08ca11a454d80af06b62a5c54888f9151e20a42ea88fb044a23dc236846f15260e6c1de83b1075201cc49f8af9014606dc2778a51142106de547882908d21194236846f08d6200c17781410d72047435a87b110f22a3442685f503fa09740de40738e3a2a4c5478b5515360d6c32a807309de29445084073807e0eb417784c902821c7c4e780a1037606dc03984a11425031610b8ab2815f02bc54b8a9115262a3c2ea8b6d08da1e1c4148a9b08d21194237846b100612945468707109a20140628ab308ba1fb44658911141e0d641ab8b71062a04ec20e842d14e5283e54787871536284427785a502821074214842b09a20a94391853f16de283a5b9c4e7069a28420b5c0d705ba06b40b585da96e32a4c019830d068a219c02c87fc96df01644334a11884210a431248cb951a21343838a9714222094308893f0d9e29742c788c711960b7420a40c5909a1c1c54787870baa20a452882170b4a1fa43f786b9127e1d04412892f091603145368a690e562c7a5b6c46908ca11b4237846b1189010602085b896d7182c24d865e96d3052c0a44b67859e252a5b2c2cf01f52d8e1e483989403284c5004b6180660c223bcc7eb0ef12d7e019802a96bb00fc5adc3bd06112d5e09d85bc96a700cc01540af88d21194236846f08d602bc3838879151902be234846508da11bc2358879015d237e06688de9567180c24084ef15652d360658ace969700cc56540af88ca11a445780ab152e224c0578a8f0baa20a44888b4b151a11b4235880309462a44426891f100a0b7420a862f0cce0e741de8a650bb613bc43f8419035a05045a64b51828216925a6c7ed0bfd2d2e5488787151d21c64cd88709223260c537861912211ce6537861910491c6e544860b13361ce444340c5834a24fc2ca80c50e351ec620e87b101431064050841c8e3b2a4c1d9871c968f2a6c26f8625013e108214bcb25165e301414b8649166e0aca113cb310cc6089a5a2cd2919e618ca5a1c59708f61bd259fca8d0b2e28ec3144b3d8c6618d631a827a96772a2c01d8a8b027612440db46e5909e1e1c37243ef85b20fba59cca9309220c1a59bc6d11b9d2cc677e89d11dfd2cbe6fc8b2f1bf22a5c47e8dfa965f2a541a88dfa965b345c4b44b2b8fe22a4207dc7a50b02195406980fa83031c2c0c08a8c965315ec3fc494b8b4a03ec30140c5818a02fc549894b09220c32593ca9511ee260c2e04b2599c21e346714b239536139c1a684d296430ecc1cd4b1d87662c7258fc0a90b2a2bea577ca9b15de13421f4c52b07d10e861d983a0963b153c1cd875b0c5e04b41c54b1b86360c4258cc9a31d5122ce45688b303492c4e3798a1e961f260c4924b0d8c7209e22bfc2b5161900fe2bf803f1515) (ReplayFast.packedGroup 6 0x1eba3a2c9a31dd61d12354c6a915151ebe68389b71a222d123c9ce151d2a38ac4f047919a7609ea3a7c43519fa34423a2cea91d7210041134125824a2a92187c30f15251cae54982e114010c3e1888abd061d14f629e82788db31ab44d187930f8d1b5e47a8752856f0adc74b465395622a32303c8eb0f5d160e02686d88a93172c0d28593043506f63018601107a06f228fc9e706290b06160858289471aec240446f806216e2236c4ef0682134c09d831488d7293c5248aa688d306941afc5e70dad081631d8648818316b406082ee81271e243c581a480e72a4c1d9830880e30e742048a6480bb11a4232846b00e62a2c02e8a9b06be2a3c2ea80710c2a2a5c049835b11f20b4c3c886b501e616942778a1081271294546846b08da01c40398a8b0dfa0d7c234846501262a444268205172a1d8c2c782da840b1e3454785d5018a2a5c3bc872a812701cc545805d08d62a6c1af807108da2a5c2518093094a2a3430886fd151e17542348465040a2a443c3884d05de031435a893f09161cac449891f14c10f5e16e887f057503ce5478a510a3d028668e8b2b1a3d024e54785d514a21b045bd85a480e32a5c25284a3151e17542358073151611bc54d835f08d211944018071130623dc45889911522181c049878d1566206455d877881272a343798a8f1006093c102828705de2e2c4d681410a920522038c4a109322a3c2ea805d08d601cc545846f15360d7c234846508da01c41ad80f311f22be41cd865301262d1c50884ef09c62a943a7878d00ca169421586b50b861f72038c0731516129454686f3151e1754235835f08d2119423688030c0e01c43c68ab315221fb4395885f0ef2201c2c7874480e311ac236846508d201cc545846f15360d7c2528a8d0c0e128424c8a8f0baa093c128820500e22a441eb82ef0282106427180a11525206654686f3100e2d045c5474f849e01c41284745968218a2395c7e90fde2a2c37985d51576199c5cf8999131a0b3c3cf8a4f0f4e0e54115465395162a3c2ea835f17362a42303ca8b151e17545cd8a908b6f0ef458d8b7681b30364329410f951e20d43a7810f035910b65468a890b2e2cd44cd842d0c0e21f2216c5e10b310d3e544899b0bd6168a13ecde30e563792116c57d0d0614ea0b2c6cf0b6d04f654586f31456296a072ca9713361d1202ec0731516017441a8a8e80cb108420e84ef16a101762328469151e175409e878d018a2e5c54d8073151611b42358803152e206454686f300ba0ef44c38989140e0c2438b8a910fde0e6c2658419028208b41a7839513f6296442d88df001101760398a8b10322a343798a9708ca11a454785d5027a1e340628a9b15222e6c4d987ef01ca0d6c02e84cb069a0d5c3a0841902820194177850b0342293c16e87790366176c0b2887f082a069413e89f510aa08aa072c07315162a3c2ea8a911736206454686f3152e04f43c68a9b08d2119423588030946284427784e70b4a1ad42168b7d16d21d041b980e491bf18bc5bb4855933226341ca481988d21194236846f08d621e2216c0a714790396545857d1032197c4fe80e511bd04f654785d5153601cc545846908ca11b4237846b094612945468a911736081459182ef02821aec35a841d08a610b421485bd09a20c541ad81b3152e04f43a083bd173e069424583111526224c57547f795161d7c35d85f2827b01cc54584a5151a1bcc2518a8f0baa11bc23582cf0b822a0c4a0894517422a2c54686f3151e090c35d84c3027a1fdc123879f050e21541274ba1829215f45ca865f13fa03943ab4b7d91f628f416947998f322df25cfc62f16ed206640c8a8a972f01cc5458b97106a2a3a5cbcb9711ee2a5a5cbc07315162a445cb878d151e17542328469018a158c5cf48198afa206432f4b9f8fda2e7c5468a8b0de62a5c4c188b113222aec4bd81ad13f62e525cfc46908ca11b4237846b10f12e5e0398a8b172e20d45474b97972e23dc54b4b9d850e093a5cbc07315162a3c5ce8a8d0de622c44c1846908ca11b42358a9713222c8c5cb89fb12f52e6e5cd8a8e973b11a4232846d08de11ac43c4b9b94a22e6636082ee972f17544c18a8b172a090c0a484ef0682134c0a08387140e0d3a5caca8b0ec615f425b4b93951e24bc0d28a8d0f121ae4551845881a716240d64041951e1754020865501a629825c8c0d30cb12e3e1e183a907392e362ea820994a208225c5ca8d09ae1d4a212cabb0f5a0b742124b8996b618a406a865287af2a241eb859712b52e1e1de898307351c0e38186cf14052e1629f84d09707219c5494b81930619525bfc48b0da52df62f485a096f703c430a878f09721e442458b7494bb24bc2ca8a5c96f323dc3d94b77877a260c1ce46d3910626bc3694b7591061b4a5b8c1410b79221e4cf8008884f23dc213487b90f6221a5b7ca5513411db63b68773035901060208a9296db292c5aec99512f515de2c482250aee069232dcb5b0cb6032c06a862896b7033406c8628814302843d88a1307860e724e1c8b11385010629d803f16b61962016c02d00812cc60668652837b05040de4b2f8c261d02592ca5110e529062ca845e8e472644391487784ba09c412b48018f1621da102c4ef05aa10a421041459106222a04dc8eb0359026612e827104a501ce54d807301322a3c2ea8a91041a)))) (q (q (ReplayFast.packedGroup 6 0x10747108e4d151e17545288cf11a663bac6dd88031d821c0c0788aeb0da6060410c80c909e607144398c3109be0d340fe82ed05ce248429f84d104a2134c21e883d16e20b32270ca8d156a0a04436873d05de1e34106853f14861afc35c8569062a24842e180f1170e1c8c0fe889502d6238a061c74109c22a3455a828110da1cf4177820d0a7e290c35c8315124200042458b871726030c57544e18e06122c57586d30431137e54885651a0e32944af821f19fe34546958b2b12a6002c33683851bb619d460d828b0aba157c7608a8b1c1614d4201850f0d420a544f28a0f19fa1ebc2cf86330f222b945868dc314e618ec29c8e2f1616391470a8a351c56199472089db12c903c67108a91151e15946838ca512be087c6788cff1a2a34ac5958953001619b41c28ddb0cea294460d828b0aba157c54584f1115e122c705853509e603c42018c3110e61a84287829513ca283c67e87af0b3e18cc3c88ae5161a370c539863b0a7238bc5858e451c2a28d471586651c82276c4b2441d930622c44c886d3083a25ea26aca8b15262a5c401852705c212b4258849d07921e044358a8d0a7e1cf413984d515222a4c3c082e110d614fc39e8273151e1c0c52889a514962bac0c0821904a2124444182630e56222c27b84e089ab0e7450984f709aa137a270c4e109a921fe5478cf10aca21fa5bfc02d03412dd67188e4496db2964443469d885601922dfc69d0b7d1c6652c871896cb251c2ec4b5f8e1a2dfc1124b1f817202cc4d047b98f721ed23ccc6110f3114be2978cca962b26e412c4ab399961db4666459194a2200c2ea83b508e2220c546870303c6086449784f30b22196c09c8b6e93bf149c3c0876b879216ee18a854e876b2a4c1da8b1516ed129e381851716da29ac53385eb0c1a26541bc84a70b4616443428ab3177a250c2a682dd0ef21dac36689df0d7e16ea58ac31b061d21ae1ab886a941b06b416e85dc9223083429f831510d51e8654a87a116c915de30a80a70aed19c605580a714190e0e4c183828c0b0834009860488fb0044007847c854319c4150423b84760a82339c6710ce50e1611d867285270e14149469392221a4a578c9111c3529ce4888e1884eb09d4539421f843e29ca147cd41051d283e66b8a0e884b109454b410f859e043a0b5c16b152903ee3d080fa917f1a3c45f4acd962a2a6a0dec20b037922a652588a8958f23e45ba4ab1814e2c7a4a6c531159920064a68a888c5b029c316451792022ac2134c51704d11c0e3c4870283c717244004133930e078a064c0c9026515be0c3856e8f03061c5af4463869a2bc208cc11702321e0456388cb08c61a3a5a5c34d075e1d6a55ac2ed156908261048a8e92bb213c44c417d82fa05e40d0427992ba09e21d0c2e107660e845888b02956b05f45a548258a9a261c49245b7909a11b63c3882487070ed41c18b768813349c31a43f1975a2ad2125ce211c5507f61a6824a836f2a4c1708491036e20a42ea852715260f245af85b70a9e10240fe835916ce0fc42364bbd8baa294444189250b8a0d345c3453594a2295213dc53504f5107654785d514a21072309c6130c2e06925ddc0c70349179e2f085dc878b179c1e24bb9886a167a5dbc7dd0869125e1708496976b0d641ab89b90a812ece5288ad6965f2cbc49743a3869a0e8a5b6c9830c1a2db2110c221141d29c65388a0e961737bc5854bb19346258256ec77f15b92ebe6788a8f0c920a5c6f18de5156e23ac3614b3b951609840c18b3a975b2e8c6934bab9242219a476ca8b152612441308b1b16762482355c6ab051623b460d48dd951a216446e4ba9813a0c1a56ec8cb0d1d2b6e6238121188907ee6658ccd0fca07ec49442b3856619246238c4513b2378c6f28699098122e645d88b9125d1376549852709ba0eb4106820f15b614fa347c42115ba106a247cdbb152619241598de31bca311c62289d90d1e1302134c48f09c609a25d3c28104b509a61db82690bd92b1e08b8119158e044a092c2790d86202c4ae4123988a048c0924ba585463a522d0c5a1034929e653c8a8e974715946844ba1937209425cfcc1b194a2a2c5448c2f123627925cbca6f172322c45754b7d879e3aa20e4c1c904b52dee3eb821684d701641354b5984ba096a5a8c48b15d515ae01d87e7039215aa477cde311de379258ac3f116452c16475833d0c7309e43ee891f0c71107630986171725105e20e8b15082d2af660d8ca5157a10d40028b048137378c6f28ab701352d2600085408a8b16342a24b479d5225644d140c3818619525a2cb910ca92b1e09f87b0947b1aac145877d1835212e6528a8b151a32e40f68a3c8da32c2c368884a91bb1b3c5634229934637b44ac8b0b0451075665c81d5196d04ae095812885f30be446e4b35951612443544b2b9a7e0a3a58dca93007601ca024c04901052be666a8a0e95d7286c5ac8a16957b306c6528a8b086a27943f2850e8a5f14bc6664ab3925e2ac62e685e4950704b40394a619bda2c2a52dc03b0ad528066938a00947b14dc21a456f95260b942b745e58f161792500cdd71a7609ec6e149fd943a2d2451049fb886a33f24e4c9cd139211c24fac853145d247e21a863291bf118450d487f8c662c3242ac9db1b8639046eb8e2b103337b45858e148fbb332c66681ff0f8f07343b647af99fa) (q (ReplayFast.packedGroup 6 0x4966e78dbb151e33c46528c1b0516157465b8537141e33ec4db87911b86375c5488d07151a1e34549820d041e2484547870314a221cc2ea8a9315163bac092834d075a13c40fe8667061e253436989a515761b5c10c81a514be10942ca8643043504962af8dbb151e1594652895f043e33c467f8d151a562cac4a98dcf1bb6306c145855d0a6e283c67d8d1115ca2af43198b0d0c762c2c5788e211c5e3914005866d070a19d434986a31c1614d470a850f1c5604947208959057a382c2af8e210c960a8c4b241e395260274106820f12422a445478a970a4e2a2c2588a8d03c62a241f2885910d614fc4dc832b10cd078e549820d041e248454583e50f02244204ec09d152106de1ab83591741027654b81b7013a2a244cd8ec10a4e2a2c26a85eb151a12bc5478a510baa078c21e83ff06c6213c40088290f0e21a455d894a887b2a3c2ea8a51151217ac4cd843d109e2004414878710d22aec4a5443d994a257c10f8c1b0516157457b8a0f1a022e7c67e8d1712d22a2c26a8a8d03da2a2448d8c2f1972143454783f1051e33c429985650c6a27c46dd8dc303b6002c33586731b9e376c33a86930abe36ec6e181db1b9e375c6528a8b03da14cc2b28d33161a18ec5858af10d4605ec43b8d071c423bac6dd8533161a18ec2478e171c6239147158e4112b20af44b2843d0546382c1ec834d09a2134c27b84e5068510f6710864b08390d8e54785d514a213545468a890e7a146c143883d12b60bbc2c986b9087902760db80c3152e149c04e8a9107fe36ec5498803151e29442ea836314da29a43cc88290f0e082424582ef042e27f43f487ef144a272c41287fe86c732946788a8f07fa2c5c1ff8dcf18360a2c2ae88031d822a2c699873d1a0e0a1c0ea82810a6e283c67d89b70f22370c6eb81fb1c9a0a045468eeb07460d340fe854f0976248407e8362813b2a440618a97013a29b45348799151e29442ea88290f0e0ed221ec1a509162b1a1b1c36300f507ee5468a8f0baa29444bc896d12ea26943698219165e287c50485950fda251c2f185dd04362c3c32189cb05dd04966788a8f1b9e36ec65281fb0c760494586433d9b9e36ec5498a6109be378c6f28633067a2eda1dac4ff0412180c24587e90da606942bb8a5f05ba22444428925130e29e4254890e8407163c26b845f0d9e2bea0d5cdcf1b762a4c59589531bb619d420186a113d61e446e181db1bae29cc7178e45146a268c13f8e9513b639047158e1514c22c2c6f18de5156e18ec475833d0d9218e204ecdbb1a66329460d828b0aba2a2c293873d03aa14dc5078d0705022a3413980a5036e373c54980c3152e3b04775809d15161cf41408a8d050e200c4bc896d12ce25d45338a6b0da62a3c52889a50baa2cbc10c865b156228242ca821b017202ec3f689470bc618a45b78a0d176605dc1a6869702ae190c2688aa709860c8c101409d9c9a2a3c6788cfb136e1e446e18dd707460d340fe83ad09a2153c26982e705da10f427b83c301fa13941b18aa500f6122404e81a113720c1c12881ab0b790e8e2af8e21194a306c145855d141e257c10f8d011a2a20245958953001619ac1c28dcf1bb619d467d8d1115ca1a4c35085d51c1614d45398e2f1c8a28d415e83a30c6610d455e8ccb199a1f944058c310eda126c16e87790bd617721d1ce211b9e157c26f8e151c5639044ed89648407271c10141b7952212c40db8a8d09aa2a5a0dbc0c3151612740db8a930a4e0f2424e83a305c22a2c4ef8a91076a060c128883d151e29442ea847105de273a0dbca93103a208c4ef8183036e2a3a24ec3c909622a3454982e1093a12b40618803152e149c545897914de259c1f28a9110d61cf41438273151e29444d285d50c920d341ac8535111626e44418251043220f432d82ef0d7e2682324c4d1074a13dc50941fb9b762a4c6528a8b0c9207ec5d745bf91461d0a28fc51f073510761518964864324843fd83570749032654983b30641030e54b80c31006032454840c39516030c1308a930076200c54b8527151e0ecc2538aeb0da606042a18253041e0834548828712422c6c2308a21136216fc1d9841d073a150418c45bf9512256c0f18bba8a83040445b44a784c204b427c88b106ae0d641ce89b90a8209642dc828715220164080895a86430b84187831b06420e9445b8bb481e313f42df40c390062a5c0618a89094e2a3c41485d506be03c4104ca8f0f1e08222c8ce41168e3ae2270c7871591129e6dd8ca512be087c60d828b0aba030c57b8a0f1a022e7c67e8d1712d234cc5958953151e33c42cf83f10f22370c0ed800b0cd619cc6ee86750d262a2448d8c2f152e157c7608527094e030c54b84b1151a135454844a79386129c26a8a90894f2a3465c8ca519e22a2c0f68533151e1384548432b8656129c1d1859089c32a2c0f68dbb1b86373c6eb81db1a6632942b28b0d0c762c2c57886a309c2123c68344e19c9a385c7188e45146a199427089db1c82388471544e19dd6259226fca6116162adc31d86c316191356544859710b2256a061ca970186200c0648a9081e32d7c5a840c9951e175441487990f0e2d7c1048b5081870f945458a9115262a5c4018527151e29442ea80c315262a2c54b8a9109aa149c6e7841d1c9a2a3c2ea8a511a663bac6dd88031d8213845498a8b1522) (ReplayFast.packedGroup 6 0x33fc68a8d2b196e330403e8c1b051614dc5078cfb136e0a3c4a98a6f1a661e446e181db14e6002c33686731bba19d434986a312ea25b477589a50baa260c7488ec1151a0b3c58f8ab3086a03a429c80410f1a38847178e45053208a413f404193062a440fd852715162a4c24883b5151e17542e08a6b14ce25d44b68a6f1c163bac4d28e911d82200c2af883110d60f945498a6714d6260c54785d50b8220c41678979134a1244107820d1242010441e856f152629bc106820f12420b3c4ba896d151e1244401833b11e223cc0a48779062208441c3841690d738847178e45053208a45478a91067623c439e886b029109fe6dd8a910aca341c652895f043e33fc68a8d2b196e33041458537141e33ec4db828f12a634cc3c88dc303b629cc005866d0ce6377433a86930d4638bc72282990a722a345598a931516373c19e863b1c2a1cf471582871c8221f44ac8c3113460acc13f864b174908a619c822912c121ae143847a8adf15bc179853e9063250454785d50a9a1f5c418860286771d5c55888e30292224c19d481d87ca0d34273816308521a3a332c84d0e0e20121dac3e516e500264c98a5910b6002219dc6b103490bce179886a83f7199454d41199c4238ba074cd0710fe2a42064ca8d0ea6163c07440a58c0e06b203ec09d15160f9422e8803152e149c134881d04c22a4c58d80c905da0b9c01d83b31676248429f83b503f60c1c12a8273014a2b7408c833b067e039c03e81a6882f0f94547872b050e1cf412c878d041e26e42e1842b082e05042ea8600903b2a2c04e83e519e22a3c22e8ca512be32dc6608a8d10062a5c39d8a93163600ec1d982e1025a0c1c1a287fd0b2e30c41038537141e33ec4db842715222a2c04e805d07ca2a3c2b28d07194a257c10f8cf119fe3454695800b0cda36ec3398b1b15260b846e78a970e761174494867b051e254c6ed8df10d26157c7608e910a4e393471086a113d63bac40e8e4d14e6274c4b048258a9a10de2d48b4f086d20765b98e0a900b20a439c47af8a7e0d823b8c2fb0dcd1ac654787eb0f121ac4300465b8cb62a3a3b5c5d5105203123a0ca8f0f0e1754414861905de1e84062473b952221343c3847a8daf2a34544859713361b5c3a184bf0b951cae2778a108e03160c18c46e78a7e150a04ec05d0139048e0918c4684f718d45d1827a8daf214c38087050b962aaa369c7710c511b0e72089588d2f27c46ed46679c862562332c05d0139196e2ea8829029511ee54886cd0fd611ea324cb3307bd190e4498ac08c7306cc18a40e981d217da29acb0d1b8913a63c38779090113962ea882905dd135e2cf83f0899f163c47a87fc89871e1c3bc87b486ab053416e429d8d7e0d52149c293053912b65a9876a894f36ec5498a611616378c6f28b050c7512760928e2e89132d6c0d6447b87be2ccc39d445f936e1e4221eca890bd6266c44d8548885b3bac5788e2f1c8a28d415e896513b639047158e151c162c8a212c5d3083b178c2ee43c5962e134a195c2e113d9027604e8a9081872a3c3c78829171902765478a97013a030c5368a690f0e0caa1cfc6e106310d8e4d78ac686c309840bd8ba683f72a4c2448ba883a32a7454640fd840e14da077c0ef01cd0276549809d1516200c54b8527019207445458527013a2a4c1d9803b10062a5c3be8a8d152203f4107820d151e248458d8461094e07ec36983ff099e28741d187be83f708341078921151e2a443be8a8d04c20ecc01d84a70da607ec1ab831513721fec0d98259165e04041ce41fb951e1efc5238b2f03661654162853e81fb2a2c548809d0efa2a3429380c904c22a4c1d980c310062a5c2a1873d036e1ccc0c3828709f2291c3698b8b06c20ffc58b86df09d20714547892f0ce2178c4a38a8f0fda0a1c5468733038a13e4369892f0b2a04e40fd85d5073e03f42ee822f0c9a2dba1b0c09d0a4e2a2c3be8a8d0e66200c54b8a930766032413081b7148e1cf414384f917161b4c54884d106461ecc05c88050ce20d8c54741d1876a1e34107820d151e2a4452885d50dce2a242f589211336098401d84d5151a05ec3f38a5303a221a437087fb05ba0c5436f83190b8622541b043b59512266c13085430e7a146c0db8181050e2a3427c85970dea10b423d43a3934a08621b1c78b125d04966f88a72813b2a44061812514d229b404e878d152e0cae3cc8a8f14a2175441483b483c70d341d6839a824b2a5c2af8dbb1a6602745488a8f0aca32944af821f19e233fc6838d151a562cac4a981e31b9e376c60d828b0aba149c76088030186049457b8a0f19f634445728b9f0c662c3431d87af0f22370c6eb8b0b15e2135465c8c2f1512246c5458a8d03da0a5c70b8e311c8a002c33683850cea1a4c351878d133629444398eeb123617542b28c1b1c422aec715849b1c8210944ac8ab7057a0f6420e41259b9e2a3c2ea8a511526083410789211a0e2a446788ca518360a2c2ae8dbb1516049436f84cf1dd606cc55a8b87151a32dc29b8a0f19f626dc3c88dc31bae0cac27881fd0da62cba195c47111062cbc72683a2824b1e345478a51152221cc2ea8a93041a083c4908a8b024a2ad4140853f062a21b42e18723170e159c55d8895035a035c5a688da824b2a44547878d151a1c0c0928c3113360f142cb8859091621f436984f30e11))) (q (q (ReplayFast.packedGroup 6 0x345469580e91c9a2a4c6dd867303aa2a2c54d80411526072458d82e705da1eba0e4ca8b15262c6c1768a9b03922cec18a41c9806a2a5c54d809d15220ed41f2872b0391075660d809905161fac2ae892915f219ec67d89b7051e254c6ed8df10d263bac1da8e0b14e61a8c4f58961134628d47228e211c5d0726544899b0bd6213c54787871052175443488010c9a2da2074ca97084e00d204cc76b151d025e54582610406083c0e44035806a149c54d4035952603a4547803515362a2c020817b06b612c46e78d33152215946838ca512be087c6788cff1a2a34ac59581ed0d56157457c8cfb136e1e444f88ddb1a2212bc24f83e509221c746dd8dc315ca10b40ea82590e7a02640518263041a248404b40e9806a2a4402084a5151e2a5c54d809d07223a442af8e4d1a6615946838ca512be087c6788cff1a2a34ac5958a8b03da1aac2ae8af919f626dc3c889f1001619b41508ec11dd620747058e211d4236ec33e4035806a23dc54b403595262a4402084a5151e2a6c04e84b1152e157c7488d330aca341c652895f043e33c467f8d151a562cac54581ed0d56157457c8cfb136e1e444f8800b0cda0a846e78ddb0cea3b04257849f02f63bac40e8e0b0baa100c074878d10ee388421586a1138a37c45398e2f1c8a0a644b089a312b239047158e1514c2375c6dd8dc2803b293c53c401b803a006a00fc2fd0ee1006e00d801f0069123e6f88692885b2a5c2af8e21151607b46528a3d0aba2be44af821f1a023454404800b0cd634cc59582a10962373c6ed86750d261a846eb852707ca1c74547856519e2129476084af093e39340bd81ab0132284c1cd82ed05ce14fc39e842d050218fc585442b89220f9429388cb15ba0ec4196c2630bd9076e5868565151d04662938a9a81d32a2c40e8e0b09220cb45488a8f0aca33c42588dcf1d2234cc0f68d07194a10ac26a8b9f197203a46e281db1bae29cc351811888570a0455a849107ca1cf4436853f00ca0d5c173842b054904667758c1b1a662a24617863f1616046470a8e45053225844d189591c82123c363432d951605ec2b5425d8aba2be2101ca5b151506ee38a81bb154506ae29387bf0a85028e107873c80832a6c2938a91035601043c38a8e808306ac0518a9300822a6c1ad8a911006080c02088f7152d080e19e832d152d028e5498a9103562a5c401804115162a6c1ad88f700ba080c1f284911422138c547872b065a175441482ef00ca153c0a0842b0852028c1e187b109a2097459a838684072a44546884d11f223ec3828203151e24bc45a8ab115d629b45348417951e29442ea882914be085c1d5c8e709510cf61e4854e86770ecc1cd432d91f21b5a114c3ab0efd06ae54d852715360f94545804103562a6c549822900ba3b041ad8a91151a1e3454b854f065a373c39e855f1c9a34cc652895f196e3304683821f001638846dd84d5020e30c41038537141e340468a866b10120e1459589531bb619d45478cf1152215946ed8dbb1a0e33ec68889b715ca1e443498dc30d42375c253842c8453010447b8a9683572a6c2938a8b00822a4c02e8ec11b760d6c6998ca512be32dc6608a8d1a0e2a4410f800b03562a6c2938a8b00822a4c02e835b10062a34548833b152e23e447d84d50a9e18bc1e4822907f6137439e8a8f0e06122c1438a91125e16542b7867084532a4c2938a8d0a9e18bc1148a8d1522122c3818a8e845308a421d89d1079218bc5498a8d15162a3c2938a91125e06cc1c3833c84531344107820d114a24840d98595082d06ae74883e509222a3c67882290aca33fc705866d1a2a0e146958b2b12a606ac47b8a968357393454b8e210abe1354775871d1422153c05183c91b9e376c33a84030d4227ac24e84d10f7e306c1458537141e08dc0d5449d89c6131c4b0873d134609cc51a8343093a39122b7c8d912621d2a26ec7db1149105e16281a0870f083c106853f1242170a19ec73d050e1d2c338433b92de23fc480897104322baa159c2870e7908de67d89b680832a2c0208491152501f62f585a88083010454d83e480832a5c02e8041194a257c65b8cc1151a2a6c04e807d151e33c460d828b0a6e283c67d89b71536149c1da8e0b1dd62a445458a8f0aca341c652895f043e33c467f8d151a560a3c6dd8953001619b415085d507223a447608e4d0abe388411b87871052019475084510cfa18d43198435157a1f74618827f93362aea11bc28f1b76254c7608d330f22370c11b422995262b541a6842b0852140c26e41fb8b1e1b4a020c8b1152e157c548805d03f62a6c2938a8b152612441da8e0b1b760f9454785651a0e32944af821f19e233fc68a8d2b196e330403e8c1b051614dc5078cfb136e0a3c4a9898306761d0469987911b86076c539800b0cda19cc6ee86750d261a8c2ea82cf163e2a34559843501d214e40208eeb1d223b041148a8b152612441f2856f15262a2c24883b513062a3c2ea833b059e2c7c5468ab31c163bac65b8ca5051614dc6788dbb1d223b042af8dcf067a270c31d81191c2a30c472282b305321b1c720895913462582114ce211c5e391414c8229152226944c8827e86770f945498a8f09220d04395813b07260e1c5b0831480832a5c2af8a9100ba07ec54d852715162a4c24883b51c1636ec54785651a0e32944af821f19e2) (ReplayFast.packedGroup 6 0x274431340a1866a33c4319828b082e0ed454786350141117622e8a8e92970e542fa4801951218bc4eb8800917722ec10d456f951e209c2b7448995721222376c287109e1f9a0b2c6ed02c921a659b8a608b37375c53088691bc9089e75486b3044d05d646c817511c101fe5458a930066166c03f81b8926f2a244cd8376831b0634178886692630f943bf841e8e0b1c145ce85fa884b1de416e84250359249610f827512be148465b8a3d19451b4e01886d283bf2a340ef8ac303c1244e2458a1c846f2a3c67882369223069444985f0921f2a44367884d0ef2183a486ca97112229da21bc437152d24065468a3b0ca51e6e54586f310be1e6a001c58500060a22478c287109a094a473ca9705ba224447b876a919308345ab402380462a6a1fbc9d107ed008e30c8023152522de5488d070aca2cf217ec2fd00590f7654d853f07b922965188a370fad129e17584a691370bac590488389de189243fca9b0a7e0f123d3c48305b21e9a43bca8f0b9e24da435c9b90a8515e62bc858904351676010892889af2a2414384d70b3921a653084df11d6378a25dc5eb11350d8e4578362878b2a6c1e284ba9093057c2ab481f80b2219a2c0ca950c32260c41485d5103e160201fc03f15251e9e0bf8878866b0cd44f28a8a8613299415c83088b372a2c019859a8f432a24306899507a91abe41e882904a109d613a8ccb043e257c6528ca315da3332126ca93007e0932101c9af040503a63c480e88a1b1e9c3d0427b84f62a3a148c2e10521013e0278a8887e3089428640ad815a1aba14fc29f07e11b4e00886d28ee30a7c3b8414d829a2a2a020c0bd008113a62748a8e836f2c440db4577815615da3e7c7cf1515211651d8b1286ef0ddc54446658f0e1992270c84f09c1192605d8b1e87ef2a6c1fb84d085bf26fc548416f85be05ba307ca910c92183a41fc85d16d90bce1fd82f28f3323ec3cc435f91f60d7a302c00f0c090a261448e36882f105c53846dd95260eb436e40238a460bac0f14021804600840f841c983920692418ce911761207e5a28b668a131e3427784d286470c8c28445138a262a5240ec78d06461342404c1cf0b091af635e822a8caf20fc2d5404f8792013a144ce3906fa0a22042c223010a0614032451385520d9a095c657151d04a654682810a25049e094812b024e06123fbca8b106a1c5a365ca95075e02041b346af8d961aba153c2a7057d079e0f381f50455195e2e78566804f077c013823285872b9c0ec404980c601241b742a5952611fc583416f85860a920b4c16902de236a2b7c56f151d14ee29d865d0cae088c1de83668fb7253c4aa8aa68f9f20d43fb47b9864613423d8c1a705620d1a3c2c2dd0b891dc61f887908ed72a5c4c8841488172674205475193220ba23a0c223121a169210ec2b50439054e54681e5034e054c48c472b80b22362047c08f0f9d021e03180868e0b2a4442785fa88af098422b46d783420d24369c93d142916be546817b0b5d1b2667d8a911a2e202232cc2611629152654788351731017e2ea89830cb1013e54481a1009e017a286c48b0a910fc6145852119822be467e850d07e22a3a113ceb90802089a363ca2b1431015e54483c900ad09ee299827a84f3342413c45cd879a0f0c0f542278cc6089c04f82c1052507fe47b8a9683ef2a3c2e68b9a80fb2a5c4ca807c83e3332c66681ff151615cc54681f703e11afe3c28a928cfb120c464467795122a5c1918a910bd616ca236c62308d919c61de839a8c7f23dc5ae406f80de1062191c323152d11b6427846c8bdb188c37245919c56164420045c388061a82148c3b3062a27b2146c28d052116ce44c87508b5f07ac0ef456f8b9a03ca2b5c81b157e06b2295c8270d8216ba272c5d30985137642f875c89af17ac548414d951e1aec2d7814d0901131e35d84e8895f175407944a992260692253c1950a5611da0f8c1f1034d12761d983a486ab12042d787a906a911a67508391109111763c78a3e887b0b4c234442d8f82033c2d9442b8b0e069220bc55d15f221145074377909e0dda1ffc3c907310ed66788cfb09ae2a3a160c529153509ae2728a8e84bb373c33d86771bc6379455b8ddb11d6254c36481199a4e0a3a074ca510d721ee4501409d87fe285a01ac119006a2a2c2488a92812f0b041354041816a1afc2614035812e027402e8803006a010454880c3152e2d5447c88fb05a612c41128a8f0f0e20a42ea8a510c061fa42b4865b0186122c2bb8aeb035a29b453488851122105c47185ef131a277453c4097808212c404b4099903e208c50b4097951e025c01a8a910f0e2a2c02081ed194a306c145855d15f2341c4af821f1a023454404800b0cd636ec3398a9301d239346e78a9b00ba3bac7488ec119e233ec4db828f12a6376c33a8a970abe0f941da809908ba382c3f58929080637c453986a313d625844d18a351c8a388471740e9813a23dc54b4097953601045458a9316360b9c17687af15162a4c01a809d16362a5c47c88fb044a2a6c0748041152209740e58921012e2a2a12ec8fb11f207241694203844a26c40e484b883ab0a2c12e41c99512213c21e40e9825a2c6a04bc17b012d027602e8ec1153600d4545804103da341c5488ca512be087c0058a97013a12c42af8e911b9e0f945478cf108ba15943c38cff0cda)) (q (ReplayFast.packedGroup 6 0xbb45654709840e1482316c20709c230c226ec4b90aa512562c9862c858329bc1d982c1104628ec4268c31185e165c24b8a9713361254384811f0d0606b436684dc91b72a44683856512d905b654a816d1286176a2f6ca6f0bd922263f685d08a67002c680866a87971e1c429860b07960b0444443cb873a0f2c54b413582b204d20edc53303b5228654788350baa1cd459485a49063373c6eb86d08f933a4435189eb0f9220c21dfc3bf152d03d64a380f5086d212e0658b3090670ecc175839c81ef034407b440b95262a5415a834d010d09e611f862f0815076e0ed82788bf30bac18c455b93b22b6c2ad850e8b9720cc2fc45ad9512172c4ae403d807a00ec2d648098bd626542d34807970a2a6a068c0d111b117762e987ed128e17723d1c96f15211dbe0f68a8c8da31b4453047299162241c1a689e312f51bb641485d516d505960d286b502c918ee5308b0b166e18ea34cc3b313d9144e56985128113018c04483668cff068401986d68cf3024c548437588722a5a1b8c37506e207aa33ac21f04ea257c2908cb70d56328a329c2eb0a4611da255c2e3032a12aa313c6531682201a2ddc83d104e09522b6c3c9069a0e9229bcc47188a276434c8ade8a3f200c2528aea8a33124454a82b515b20eb436e82cb010d12fe5458a2b0455015e0468056895b0d6c26942c3858608ca113c9a3044d122654a848900b912562cb8859002d122615c8470886b1e8c16f43f987660b8458143b590b2165c4cb870886432a3465b8573131d0ba63648b2a829f33c43644143829e050c2fb428993ea2a32124c3bd0eb508863eb89590e31061e1398b5882d32a9446584f70c4d04fe24c84a11549040e404828881bb098c28c84950f2901c633a8679166e376a002ca91000a30bc1038a71076a212c26a8a96803b33c436440059522001400e8c1b051629c4122823680cf0a2c29b401d800a2a2c0c3853f000a2a2c00e8067062a037457a84f900e205ec54640dd800a29c4122823680e3081c6188001030228ec2cb817b097e13cc1fc8041951a165c42c87090de9007600280671516061c122823714e20a2c60d8af505222a4a002c005151d005e2f5899b0cfd00165488af5000a0a2c60d820718622a2c00b88590dda2a3200bc005040e30c400b8005003a2a4a00bc3f915262a2c1108005040e30c41458c1b00822a3400b83c90c162a342cb8a970bd619fc3848707023e122200bc3b3002e01c41ac834d12422a5454b8427073901c64db854e80a30d6c55d4041841a083c1308259020e040c54983b300760c8200eca8b147a0a2c60d878d156a14fc000835705ce0cec3228a96802320a42ea8a51008100161108ca5151629c41da82371096001465b8537086a2a3c548801118622af406e800d003a005c4908a92803b2bd40d98829109a332c666856d0ede202c3f2878d113a228402c8665150a2a5c54a85d50f320b7438380510d9e122c16981a511262364317898d1332007403840dd94e208dc1da884b194a001465b8537002230c455e8a91002e21344db80dd1525004653883b5109632940028cb70a6e10d45458221002229c411b83b510962a4442689b68023004409f82ed152504fe29f82e71525004611b8a8f1522332c666856d002e004429f852703662a5c0b4834d152a04fc2568a9282d305a41cc413f86be165c46e813e82d304145c140118e0e21343c6801106ae2a5c2f58af507360ef412488291592182c3948a6914da2d8c1cc8ab30c5e165c448867f02d227542eb424986322a4a09fc48b05d1005e00780170a7d00160028a71046e0ed44258a91109a26dc5458249041a2a4c090cab50b7500165388237076a212c1108ca5151600143178a71076a212c11b8707152221343c6860b151e2b245348a6d07922a5c2f5873b0b2e19fc24d889102d2236c2eb88e913a900166188005188a279460d8a91109a26dc1068a93156a037208fca97112205a446c841506b613e206ec3150f7d00165478a71046e0ed442587070f1a2a444268805152e1cec6528a8b041e0924106823501ba2a2c34c8121023e1a7c0d6800503ca069c54981bf027d037662389e51836037428f89211525184630a8611125d088654889bf133a28ec11083b50a7e212c103828b1862306c5478001109e1e344e28645152d271655087bf152526fe11b8a3b044126de383878d100a2a3a4ceca3b151608841da884b0516306c54689e7001e00344908a9293270d340b142379a6608dc3c8498f99822be245bc92107660e6a147c237051d0ed65478cf1076a22da4acc8510fad0ede54983b314f508a61db822885d3266c174843c8fa718a43e985f6915328ec4588a1a911f264444985a691030b8c4ac44df8a72137a25dc0ab151221644548995097517c644788810be125d651d8b9092df21642f585fa92db345469546c789721b1a434c6cd153d137e43484de92d3332c666876f0eea2a9a26ec6ef09b9258651d896090ef21cc43b81ac92cf260c32fc5d50cbd034606888e292cb17ac4ca83368c8b269411288048c7b191431e84848d0f2a4442785eb0701179e5468159096208ca2e8c5d10bcd07e60f381eb154a07e411545a395121a1c4c785a28e631b043984961945e2a324acc47f1189253623f8878895711fc25584768c6b11fc02e84768bcf1a044a385e6882f) (ReplayFast.packedGroup 6 0x2a4c24886191522213c05f8a9509ce0ad4143805915b226d428c83ad071e24841b6804b021101ae1f2861915161bf45488a6f109e2a2405f8a9509ce2a4c15a874d050e016445889b5075a018c26984db0e3a0914106820f046a13ec207892109da102c1d28461090e0f0c25981f9141a01ac0a081f31275097654a83bb01020db2095c4ef0282254a05fc25d02f60f9412e80bf06b20d5c49e40bf8e9a32e405f8a8b15221bac6dd800b0e1233044ba88b30cd6236c339812a8b3736ec2cd40778a0601dc34e45e79b86197a1ffc6710ca909763a68cb9001602fc3848cc112ea22cc3358dbb10522a5c2ea88e71522109c4278a8915262ad446d86731a0e39342af86eb1d823884143805907fe0d3418a8e0b0bce3bac12e43ff87ca1d3465c800b017e1c246608975116619ac6dd8829152e17544738a91084e2a4c46d86731a0e3934248855f0dd63b04710828700b20ffc775825d1c160ad42738163122315fc50888eb886208ca473c3e5102a2a5c21388e7069a382c1ad874d1972002c05f8709198225d4459866b1b762a2c37e8a911082214446d86730dd63b0471088eb1dd6341c726855f0baa36ec414825c91d72a5c46688d711a223540668a1b082a28b42a6425d9b9e15946788cfb1a22046412e8af308061f240928de31bca23bc55b88eb11e6285452f48e78e9a32e400580bf0e1233044ba88b30cd636ec5458a9111b619cc375812a87ff213c54482e107fd04ae54b84270abe3b047108a93109e2a244738e4d1b7604ac7058b2303c60b9c176853e82573bac68385650baa20a46e78cf1136633ec688811904ba2bcc20187c9024a378c6f288ef013604ac4798a1491cf0b841e483988b3716742cd881b123d16766dd8a931bae166c530859d123d1bae29181950dd5223e2f881ac8cdf0fac549847f0cdd1bae54982eb111d19be175840a83cb2a5415a84e7049a018c0f245398a7218ea254ca8b0dd612a205fcc310cde30ba04bc0bf012d197e4738910819b28c45138a1a81970334065865e812f032c04b43f387e62b6250cc2d908ed093654a82b509ce0dba04bc09704990db654a82b509ce0d9a1b4c82906d20db42778602942b2144420846a936b26d43944a0f8c662c346dd8a93040a167414b41d7815202ac0eb432b869a0eb419542279c5e1a8c72289eb146a089a506c4fb09ee2a921b4c36f12e60da411183bd10521952501c8db19e61b2232fc8290cbd26fe29389be93eb083c49c49f180ce247c5868dcf040a14dc14b49ed832a21e2205ca93152a139c1d6840a88e30ef41d6847093cf371429c49e5850e213c12742f18a7e093a0ccc2f10332223a4f1c9390c6926764ce8a968887110c58b844693bf2a244ca862313bb213c53f452f8c66247c4ec852e859713bc1e241a183420b2c15f49db85d60cea241c4830ca5275e24789d30d25275614583211949249665b89249223049448889d3966e375a34fc2e5034116d60d6885f0afa035c34f85b4939720f44138250938f14941f5847685170a2c57c8a0f1532019a315c62f0c562c441ce49c5952e17ac4ae49bf8502093a4dbc45b0f610b0e1618a8c86e333c41b88a8e8f232a3c3c388290ad10dc657087910aca342448f41bb951612440dd41e586e207924cec99101ed1b2e54a82b509ce1b2a4b0c2dd0ba625824c5ca89185e246c2ac497595f221d4103496f923e21d43194965952e17845b24961952a29442e2482d8c4a2a3c27786c11315075e49f882d03ad14ae2958a8a8ae315c442f495d952e266c53b495980ce247a1d5c3ab0ef1155e548884d0aad152654785d514a215224a9c41f15fa106a048c57f00de02424a6cd110231081e1038af9141e2a6407e49258e1233045078321194a03f20eaca8b194615cc0ea476f8aba27ec65285730ede328a174c66905d108ee2cf87a50cd608ea109c709042524466f98a72921f37cc57846939be61a4a481cdf115e101c64f8807091cf27c46ee48c992a601c23c8cd290f2109d613a8cfe916709d4680400b84ea002a10fc21f19fd1e9610f8d008b3f087c0054335866a167a319c3350c65157619a8cfc85170a2c2ae452185161482103c2070ab917c62f881a48c8b1e1c322450d8f4a14320b6c16d152d146628c8a9282cb024c0b2456d8a4e15b2447c3e31299207e176881e8b03160454748099166244214fc78f121d09ee14f827a803f2c2400f44af895e2a3a07ac0f5152d1a664048a9680f301e403b842f08410ed630683b48c4f189c54643b785c21a6217dc2fb076d2006481888e8f5f259454b46d3879220022eec3f3119115de05e88e689af0a0426b42e585ca1b4a056c0b1015905e60548576826b05e409a40af815e2a221dcc5e30bb903761dc80dc8caf28b453389850cad1c064ca89a712f51bbe6dd82c08ceb241c29383610f5e0d5c3df462d85d6148c38042e98cd618b211dc23b19e20ba2299c6751a6614cc680823b165633c4364462d85d208ea249c2eb09250b06547862d0ce60b04652895f043e33c467f88da8d571c1c4ba462d858232944af821f001619ac6788cfe8583256410f852104ea32dc4af8ca319722a3c35582c10dde18b454846ab924a2a6a160c2070a621aac54882c1153525660058cf119fe19ac3398958892b22d424a495991b62a3a4a3c9611519241e018819311d3))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2c37e884f0f0e2744343874b13362a2c41385eb109e25744868893035a1f042d680cf0d6a17ca0f2ca97025204ac5488a8b0a4e266c1f281e504261efc1ab81f484272bbc16a84c711fa1e4455d81c9035907d6483853e83cb04ac5488129152e266c2f5884f0f0e274416b890d0ef20726427860b0db104565448115008e09e20dcca370a9904ae5448a930cea149c6dd8a8915260e846e78c310e12328c10387a511b633c467d87f315e61bbc464803d02522a443c38a8b104e17541f284c70256123c7758a970abe39340dc8e211d821f2436d83e5150a0bb4173853f164504ae059869d125213a452f8453025506e61f389da8323332c666868903ea2832094ca93152a139c1a685270f7e0f12065c7db00b205d2061c3890839016e1098af8807b2a6c2938a9715362a440618a93007a032c02d842709e2182c33a84288187032c5488a93007a2a5c3cc8a9b06c6109c11286750186072202dc03d152e109c0658a93153619d4544403d80b622c454b8991152a032c548803d0c46213c54986d906ee0a3201eca9100b600f454a80cb15362a245498ab50a4e0d8410786df152e26943c38a6f0a4e0cac3558427069a0eb452384f1156a0a040bd88290a7e000432282250096147c28a8129069a0eb4106820f0a7e248404182a9057e2254187815311c2018c211834481e709a4130817b152a0d3401d849103ca06e202dca9b0a4e03cc5498a9500b503ce54986c115362a541a683af15221e1c0798a9315362a541a687ab05ce0bb4277887e81e71d041b640cb81962a6c1f240cb9536149c54880f301962a4c01e8a8b0aa627fc54b83b314a226bc3c38a8b1456209c36086fd0f5215bc274848106aa030439388910f7a1eec2eb843711fa291a065ca9b0a4e2a5c01e8a9b152a0d340798a910f0e2a2c37e8a7d0d82209c065864f134a2a4c16687bf09a503ce2728a5115222a2c51588270d821bf43d48a7d152e03cc2ea865100221cac26140f394de14c454588270f0e28ac36086fd0f522a6c0c8846313a218bc545814d01e6242c3d944e594de14c454a8a8b104e2a443c38a9b069a2a1436086fd14fa193c54982cd05da0b9c43f446d952a0d3412e88b6832314c4545878715360d3437e8a7d0c9e20b20bfc99b11c100f601e8523153500f654d803d07fe2a4a01eca91153600f4544817f0c1610a201ec03d07fe2a4a01eca8b0d82209c252803d14a22a4454b8a9307660bac37e8a2b0a561ea427281911522209c360857709d106464ed862b0c5a23f40c88159157606b442f8813123105fe5448a910a5a2a2c0bf82eb152505fe41386fd08da2a1a01eca93152a0bac54d84a502fe2a2c51588270dfa1b0401e86be88532a545288a89109e2a5c2f5899b085202bc32086470c9a0044376872b85ba1e4a296c52d1525139605d84e48a5b29bc29689db15360f9a387c991112623920f0c91903c2200c39546fb9036283a146c78715360d342938829134a1ce414686450e1e00044d7853f0be20b2c43b437782f62ad4176886700b20dda36cc58d0d06005a27fc20d0269108e27784fe80b72a6c54586fb05ce2a545458491056a0eb454d834d1516139c1f28b2306da01ac02d892102fa04ec36c84228fe72a44683856512991bee1a680438922139c15a83e510ae010a29bc53705291b4637d87f28a7b298429e86d0894f11fc2534793910a132231dc81b157e18ea0e9c1d319711e3e48189d3121d089e03886550806089a1cbc707072d1c36173870c8a7b30c429e44c7904e02d405e84c68e9b373c5074749808e103a386c03b09220aac03945b78e0e16da29ec5370a791bae6e28dd70da11b6e70581248db31b6c0c240b3816602d404d469d817602f404d46559b76179a31dcaaf03e1162654885651a0e27ec688840919e2247a28cc20512ae2b7a276c7a5003a0a3a26fca3509533bac36c442993ba2a221ffc4a502ff0fd40bf848287cf0f940c8833a871f10a4475436997561b7a19dc4a508fe194a197cb0d09bd0bd652284c483bb01640af874903b90b1e31d8e14858733044ba428d8f1e1c34402404b901a012a0f2ca95075a0792110ca9509ce124415a83ad049a01ac170806f058e024401c831283f322443bc41f394c21e4a074c2f507cd012e0258a9a818f2914032408385ce1b8a021ca93075a0ad4035824d0086020c187404b8a4e012a04bcdc30b35012e3758a971052012c5488097152a1754528879906c60894074848b034a162440a8aeb11a6085c52f87bd0f76243205fc33b07fd025e40a8a93012e2a440f182ed05ce0d3402586eb105202fc40881e3025a1d34143805915d6147c46988cf0586056449080c70baa085c3de87bb14ed031e1a683ad07ca0db402d8b22817f20a454580cb0d821724166887e812f012c3758a93152e1d3430c8a6f1522213c4208851134a02fc21388b1132226d40f980c70dfa1c3411284b9134e202404b88930e4a0eb44bd876b057226144bf87db04420da20f9ca9700962a4454986eb134a02fc5378619136a032c0bd8427109e2a243a6828700b22e5c06e8803065e0eb40f2810989f60f3414640cb951628ac360855313fe26bc25440bf8c322a5452888f71306004452a80cb134101ae15a84e700c5012e54980bf00962a540f1834d09ce0bb4173853f0789012e1f28a6f00d6) (q (ReplayFast.packedGroup 6 0x435a84f4868f020c4b888950d310c9644a8afe855b2a2c54b87a90bfe158c21c877911222bfa13cc01b068d07d60c7820d049d07c64c0883713ed01ce5498527003601cc1098a89050207c454480730426083414841f1849e063c14841cf829a033c7058a350caa1f520a6c4e705920f12039c52700e5045654b8943077d04263f584a2818f08343df8907062901ce039801b15120a040ca87c5041e12941928109152501ce548801b15120a040a6824f00e60d5c0fa8a9280e701cc00d8a8905020534127820f041a1e3412c8265107a1cbc08a83e50e3a2a4c1d981f512420aac1d285d507860f343bf80c6834f27a43c7414d831e064c18a8073152e006c544877d022a069c28d81cf11ee264427c81930a7e1e340cb83e51516053454b801b15121df408a81a70a36073c4c884f9032614fc000878d032e01cc1f284ef064618940ff8a9305560e1c44a80790b4e11840f8414d84f22a2c27c83e502c6139c15689d1029a118420c85d5028220d4177414d952e23dc5458835134a053213cca9305560e1c44a85d51306195c593810f01a209e410542f193d2275a13cc9411149053654b899100022a2c0a687b3113e185c2bc41f1951620d454b85e913222a2c0a687b3113e185c2bc41cf8f7e2a4a0d3c01b0326063c03981151d223b046188a890efa328c10385331a661c243d28cf10d922cac229826504be08c418a8117952e157c710839107ca3a8465182070e121e943648b2b19f6373c1e2871d15de139c22f84fb1c160d0c20186550d421f5414c86ad06aa0a4c04f84011d722c643618e2b1c2a29846eb8dbb1b85045600d8a890efa2a2c03985491521037e4f08b7d0722034a065c35513c2032a039c07300362a240ca85250f8a0a0454a8325041e1cbc06f41098b060fba06fc3f5094a0d341d781090daa1c7423c40979b76025a043ce150faa38ac14c86c3095102165158461010d01ce2938a93152e006c544828100e62a541098353010a0bc2069c6ad094d032e5be846280e72a5400d83e509ce0ad41dd8a89069a241c19a836d10fe1c7427d82e7074a0f0c0398a89152a0d3400d83bb09ce241c43f82e7074a0f0c03583e5056a2c8c106830f034207c419a8387085e22541b6822309f61e3438e824d152227bc7108e0d1a6630c43be8ca3040e1c243d2828119e21b24595853319f6117c03884030caa10746e785651a0e0d947608a8b032e08c46dd8dc301a63a442bf89f308c2001c08b80df116226445338a6b12e21054065827881bf22a465c80fd0b36247c70a8b0d1c56108c14c80cf0d86199c08a8e3880e71fd439780df148a01ca08ac5190c95034e0cb88b113222a2c3608a2b01a62a2c51586c111622644544828114ce29ac4b881150fc210540d38951039e06b407b87a9146220bc3ed40d395d622ac0668a37137a26c44dd89c105de26ac300882f106e1fb445287db09fa10542f788e101a6269a1b2ca8900362a4c1a3ca950a4e0d3423687bf031e26fa0f7c8510e31033e7488ea1072210a200dc01b152e109c0674113892226da030ce150b21006e54a80cf152e006c54889951536188c537872909ce213c2f58645007b27bc134401b80360f9454d402788d207ba00dc01b0f0e2a4200dc03d152a2a6c2738027151605ec13084ff00362a4c1dd82b5092220a40304085831e084c54a83530592097449e406195121084228806f02262a54042834706ca0d9c0308111059111e643c83a5078611e2274c0710805139643a898e89bf027c149436d952a0eec1b644c78fe62bca261ce2b01662062259c20710ea016a013c0cf004e17b45484027953600f4337802684ef0784234829303df144404f40279536149c06788b114de1bf45448a9b007a0f9454a834d075e2c8c0b1871d09f62a4c15a806b04ba009c17381f4804f0e9420583c308c2291445484b304ee09141068907070e068421f8919004e07bc0d344bb8d421f544f584de894f0d54231ceb908c60a4a214c4290e89118e200809e88a736ec46442a39c820a8a1e7c3cf0d6510a64d186b2884738c4723441d9c5e1a921f1ce2f1c8d0e862cf866c8017002c33643898b3e19aa1bbc00b0cd50d86334866a86ab3bac33041e19dd6198a04fceeb013d077e0ef81e080d3114c4a98069089100360068baa869718644da4345915a1c3a19ac993153501ae0358a9482131474084430f86b21b2a053c0a7015212ea172c3e311010b5e30a86d0857f131c54740838696020a146c1c7066909a64008a9684b7060c2ee4227816e15da109c00d05c905e645a817883cb14c453a41c785161572067c0cf1535068649081a082fb18ec3b8412b87c604a625284a6819f2a4c2938129152e04ac13481e5194a30bc1038e21019e266c54885eb109e1e1c4e88687121a1c6a067cca512be00f4678821f11b633ec3f980cf07fe3b0437783b307223a8454b81290abe39347488eeb1326084c705835906ae089c0be826109fe001412d83151242071a134c675019d079654b812b152204a40f28675019d07962638a910a4e07944cd884f04d223f455d871a84d30ecc10941e593362a442f5884f0f0e2744343890d0e35033e54980cf03ca04a40958527152e266c1d98a91042623f455d8a8b1522213c54b84c70e35084e1cd8aef05da0b9c29f40cf83ca2a5c094812b1522) (ReplayFast.packedGroup 6 0x1c5c2bd80fe818f3a444f581ce8153093c22f869705e21a84063852700e61b045288a2b06c607dc05485470972069428081cb033217e2063ce9107ca27ac591833b1c163b0432a87d5146a033a060c049000e149c0488a970abe30bc71085490181018600d852900c22a2c0bd85430a520184545801b152e001c024809100e6089c4cd845700f601cc00d817b04c2294c22b820f041a1e3428b8a9711ee14a401d85eb12f224842ea84d7113226a402c87790dc20da43fd83df062a000419181a5023a1802048c01b151609840bd8a9700e606ac2a1835914a60834490839f00b2256a030c5290036024406d80df0a86012461787090a52006c69980c70122328c103823b01b6037c12787a511b62cac2298d07000e01cc28b8a9711ee0f941c88e910bd61594750855f1336373c710897906762c8c678874309ae3b047058cfb1972100c22f80fd0d42033432a87890faa2a0414c85d90d5a15d41aa891f05262c3404f86eb00c1037e7488049185e1c2400d8d3302f6328c103823b0f4a06547608193031e001c18a851b19e2236c132825f1656114c08b40db818e001c039878d019b2a5c11389790baa20d44d9849b12ce15f421240c781220f941c88e910a522a5c75080070abe012461787091b9e388400d8d331c9a33c410f80c10a360984651820705d21b2467d8b2b08a6031c0248c2f0e12006c678821f1a6614a47108a97000e157c04880c10a360984651820705d21b24595845319f639341c88e911d42373c0ca818f03263b0422f869705e21a844f586ad029a382c32a87d5146a2c6475c8401081a027c14940c786763b0422f869705e21a844f586ad1646382c32a87d5146a2c6475c8401081a027c14940c18e12006c678821f06c239341c88e911d4234cc106820f0f7e236c4908315069a0f9c5958193006216e47058ec10542114c20186a113d61ab41aa8293013e100475c8b19146a1f5432a8237040e328c0f687e703a6263a04acea11c4219543ea8a35057a385471580de81231524003ca910a4e001a037ca6b146e20fa003c01b01822a541a6801b0776001c397806f09ce0ad4187824d07ca031c106809101c61f9c1308491012a0a0c40b409180de001c1f28a95069a0db41118a970036139c4f783bb049a0c3c15a872f00e605d4106892101c6021404a809104b20a0c38e89f2818f139c1a683c481832a2c3f3828301e50246106878d152e031c2f582690a8e20f40fc82ad03661fe2037c01b000e2a5c0398175009201bc2a187e700761e34106820f050e248404880c10a8e00043fd805912b5030654b807b050e0ffc2f588b113361b1c25c8a6714d625e44b88505069e26a452b889680df05d400d8007152a0d3403980490182001c0ba804900dd030628d82cb13ca20e454b860d018102462e486a680f7266c310859309ad01be00d820d152a0d3410780e30f1a2a5c51586c10e5e01cc2f583bb1336139c15a824d07ca058c38e89ef012a036c27d807b148a20f43ca8a53141a1dfc424842d0702127c22383750649001e54a834d152e01cc2f5817511620eec4cd8195032e05ec0c78193000e006c0c9817b032e2a541a6807302ea28ac0378a97152a0d342f5878d041e14fc36f8835012101be28d82cb04ce193c41c400789ce0ad4187824d07ca27bc490893d01c602143718347012a22540668a1b0bae28dc4a7895506f6058c0a684fb085e1e3411889f312a6001c0a08aa7106e01ba0bac527152a0d343df84e707890306320834e81532a2c4cd80a90156164c37f80c109ad0126293804881ff0d8c2a386c6818f24142f2407b95161b04515806e80932a4400d828103ea01244838314809301cc00d877d0502012403d8259107a093c06381f50e5e241c3c68a97044e0f944588a8b02121cdc107853f00020aac2a3817506461c7442181ad0a062484071858d112a0f0c1e6817f148a23d42aa407b80360a040fa8193062a006c0c980730efa2a2c14081f5009201ec1f280ff032e16ec12e87890a2e2a5c2f5881d138a09a45408093114615ec45d425d82ea0c543dc41759516042428b88b1152e23dc2f5826900fa03944a2894102ea02a435a889f10561204516879f114a29ac42e888682eb228c21540ff8a7e0c5454b878d116223dc2f5899b0baa140c44a896512ba105407f8a5714b20c8c4a0882f106e082c4d588a50a0d03fe084822711622a5c47b85eb133625944ae8415035a295c52c832312821634068820b02ea1fa4452831f0f3e27e2071c3b312420e9203dc01b032601cc14081f5018e0c6418a82551242153c07f80e300f501be4b9806f06cd012600d8281009209640fa890703f32a5416480e306d9038625282d915a1036e54a84e7152e17ac1b685c7044609a4353854680932a440244091951628ac3608a950e2e024432782cc81232a541548a970a2625cc2e3806f84460ab2024c073003609e414081f5152a064c164819707761df412e824d06da24f4111804909ce000454b83e50b8e17ac0cb819509e22a2c3608a2b078a1e3435382ad105e20dc1a38a1b019a22ac51b87db136212e44de8aff1146161c0fc820a80930db41118a9707ca2a5427385c70776093415a806b0bd62a2c1e281630e3a1e3411884fb0d4e0d9441a80db01c20ab42ff84610fe20c1c048806f067e012414d89f286cb))) (q (q (ReplayFast.packedGroup 6 0xf9454a83ff0c6a0ae415585db0a7e0b7440f8b888703207c31441fb99e2306c652828b19f6148410f86c9151e20a45488787152a109c426855f0baa382c54d81fb09de29441f282d5082e13ec27b85610fe60cb20fdca95152209ac0a08a8f0f0e20a42ea85670cb62a2c0f78427109a1c1c3cc8a3b15362a4c1c08a9315362a3c5488a950baa180c3f78567013633c460d8ca5051633ec290821f0d922a2c2af85651c160ef44c489871b76125c4b487d71b9e080468387f3070e3b0424983ff0c5e2aec0fd8a5e870f306c652828b19f634445498a9b1c42148410f86c903ea19cc33d84030d422a2c72680b10812247c0338cb705022ad40bd8605030e154418a812104c60f0c5068aee87032da40b5884b01aa1d74314811d156a181457d831506790cb65498a9b07ca2a2c248845b12520f14710839106ae0d647488ca51c9a3a8460d89b9030e097406c8ec105d6194c5c78499027e284c196425d8922125c0f187810762097418a40d98a42087c14586c903ea0a846e78453080612ec0928dbb15e5035606a80d883df29b40f742178312120a087ca95151e17540cc810e841324fc2d040fb95360c546dd8dc31bae20a454a85d5041224fc52885a5042e2a4c490838107362984531869d01f50ade72683911d723884024864b056e11a21c0ca950baa20a42af8e0b041224fc1c088f71c9a02521c0c829152a175430185a50b0219c4286432795162a545158a51064d0dee54a845d05a629921b2cdcf06c90dc6493892b11b1084e6dd8a931836370c0d38dd70426025a1b6c3ab07150d9637d8174865320d41944327952a17541218b950291078e17083a903c50c4649c82e486130c242e2411385da1b72052ca8b106a0c9a036c9d9022500b650383110f9e133c0524019951a2a4c1768193009a00b42078185083601b400c43618c4e21a40d640cf9456033a1a7c0b30d3a23bc13e8779072a172a1a4c57b0e690d1e3b087650ae10cfe41486110b6d0cee25980fe86670b8c33e427183da34cc13843298ec615f43984195832a0b9206dcdcf01b5016e5468cb900b50c9e37f8a0484e309c41b841ef933207ba192c755027d0c7e2e7893481a72df41c880d285bf2a3465c82de83b72a2c54681ed19722a2448d8c2f194a34cc60d8cf103b50c1e2ef82ca85eb1a8c1c88e1716ea0a6435683550526027c2008eb916321b0c7108e2a8163370c6eb8a61012902ae4d28a6f04be02c44d28a6f0c32097c055870085e31c0c25c85f085bf07b44ac42cd8baa2e02103c2071511016e02d89fb1a660dc43b88ca304e307b413842cb8b9e1a043bb42ad828224c214dc6cd0f450a5e0bd89be85072a442f187ed05bd09e671084ba84e333c45dc40f382f603ca133c2810e7909966998e4d07ca0e445918e211c16100c25d85e708be33c467d425f844a138212ec13b1261092e12584228483388420e40cb946a1a8c15e86ad0195005e24d801682272b6c089423b86ae0d6449e89be846329bc1a540f78c5e0f2407b4229983630bc0e9896e802b124400a82ab07da017450c42138a6e2982060c7d51c2a0302103c6830a8907c61e181f083f32a440d287970d9e183a0fbc34916fd014e0bd82e100a6219a0e5caf3039507d610f8388818338ac06041f1874e0e920f1c3c1073906ae65b81ab1519078665b8a8d18362a2c65280670175074e60d898a8177247c46180ba839f189c3d941cb891e049425d41c382ea192a0d5ca8b194615cc4ac4199951a28ec3798626831f149c0f140bb9836247c3f286330a5e02ec287417f8c1a216436c41759b760a5a0acca8d16862a22093c59505ad045e17581fc81ff14844ea4007800e2a6a079c1e905021d2206fcb3b1241036e34b82f0819f151c28040739bc6379447988ef00e6026a066cec1094d031e53381f081833a4435186c30532033a039c3270211018612081ac808b1394145401b9d821002003c5271522031c030800707ca006c4e887b9082e0d5c1ac80cd0d3e2a4a00dc01b00c2146c13280c7049e09c41418a9700e617ac02280c111ee265400384b10e0a29dc03e815f112a2524221844f089a08a4093877f07820f8454940cd82b216f42038448818f01840c7819307ca031c18a87b8818f063c0c9831501822a5c03985eb008a265453b889500c2001c258801b0a36099412f8a9307660b8406383a503860f1c1e0877f0885031e1f283b305c20e941e383c10efe112c27b8a0d06660bd2024c511009103060308a95069a0f1427340a98f461b3c4d3406195260834003820f0d3e0d5c0b740459526006c29380a900c2093c141851b04be099400384b104260b841d9804506320e741fe81590652111c3bf40a98a4e001c0c78193062a1d6c1d98a9280c3001c5498769041a149c1098318800f001c549404983c2137a003c0071521009e70a8eb91c5607844f082931d2a009a003c073000e2a5c02488f700c2270a048ca9711ee2a9c2a68a5700f901260308a97000e157c0248c2f0e12373c710801b1a663934293809119e2087c060851b107a0984651820705d21b2467d8b2b08a602a40248c2f0e12006c678821f1a66149c060851b04c2328c10382e90d922cac2298cfb000e02447268061152e157c6e78e21032a065c0c781931d820c6422f812d12421a5c17886a1018e2a5c0e28261107a) (ReplayFast.packedGroup 6 0x157c2ea8a9307ca01a44c1888b111a00d47108073042e3b02039ca9513062a6c1f2839115221e2c2af85d51c163a8454987d500ae38ac70a8dbb0a7101a6549849115360f941c88e910e7a0a141398a8f1d42393471084bb1d82062410b82eb04a21abc24c8b8f04c60bbc46582ac805728ec1b18a5c802f0054545873d050232dc6998a91002e2a6c1f28391194a306c0338e0b0a4233c410f8a8f11b62cac14582e919f6117c03884031a0e2a2c54a855f0aca17547508a9313062694458888b132222341678649029200d4559891f161a371432f804f1c2a2dd47108e2b00ae3b04199818900d21d4a00bca8b1526124454d83e5002a1cf41428273002e3b041758189005611da00bc015153638847268391194a306c5458a950e7a0a041438e0b1a661484678821f151e236c595828b05d233ec22f80710806341c2af8a910aca3a840398e9106c61c0c52a8dbb0bce370c3ea80cb1c56385419781e1186213cc2cb801680e72a3c54a855f1b760992034c6af01ad015e54a855f0d4628ec36182bd0d5a085c1aa8293013e100475c8b191d220d8c4e489c10432287a027cc1b00ce247c5868dbb0a7100ae5c782510932098c0b44015952a157c60d852119e207d410f8a8f0baa2a447058a9b15261e1c3cc84270e0e213472681ef00fe15241f280f709de293c5248073002a0d6c47c8909095a153c19e83231c42075c3178dcf11b60b4c0b281f90d9e36ec2ab8673126619ec2018dcf07223a445488e0b1d422a4c11a828f15e6049425d8ec10256282c480836c802b306c2908cf1043e00540ea86c9152a2a445478787109a07bc03f80f7149e292403984ef153615241f283911d220afc38384270f3207d42ea8ea11526015c710820f048a08341478921054202dc54d820f15260834490823d048a0f942ea833d0792125c2668357062a0e0c03481f7005600fc182836b009e1ec205bc1fb1d82038431a890105720aac16e853f0bb606cc5bb862f157610543d687790c85015e54a8a9315362a3c07b8a49149e13bc548807f07ca0afc41487870e0e21342ea83c5082e0d641ab828301b22a4c0f7884d0e0e0f241708383024e015c05b81c90b1e16d40854127947624043d9898d11aa049a06cc0d91d820bac1f38939120218d416e87b30572057206cca91152a01fc15f8a9b0a920f9407b8a8f0f0e13bc20b8283013633c460d801503aa33ec290821f0d921fcc2138e2119460e447488e4d0abe382c75080d8846b2a6c5498c1b03aa07cc07f41fb952a109c726855f1c16373c2298403097604946dd8af280e72a3c039834f0d2a09f20aec62f0706176a02bc2dd01ca015c21b4127872a18a200aca91152a01fc15f8a9301ee13bc54d854907ca124422d8929151e292452783911d2207bc213884d0e0e20a42ea8e2102ba091410681f3024e2a6c1068a3b152a2a4c1c38015130e14fc1ca8380824f3b04093833d0f020c52093cdcf18361484678821f151e236c54a84271c9a157c0fa8e0b1d4203fc147812682bb2a542138a9315363884548807f057e03dc277854907ca124422d8929151e1e1c383884d1c9a0b541e2841709f613dc1ac8357050626e40c3825d039624040ae81ad1d82224416882eb042e124c5c783b1027d07ce24883e5156a072c29f862500f2140a0e5cab509fe0c520aecdcf18361484678821f151e236c54a854907223a442af81f51c163a8407f8cfb0fe6049e6dd82a108a6072a07bca95152201fc15f81ef151e20a43c387070f3217542b3860308ba1fbc3f4848b024e0b4c0d2817901e21e7c5ca8a91152a1e6403f8a8f1052175422e848b024e069444982d30f0e180c13582bf0e0e109c4268a3b15261c84389871f02ba2a4454a8a9b15260ffc175810f048e0e0c3e180f682bb27f40f9815d08e2125a0f9c89314762a544fe839702ba208c2e2865d07b60b72078c941131a261c0784179952a2a3c2ea83d714bd01fe5478a95084e39342af8c1b0a4233c40fa821f1c162a6c7508a931516329414586c900fe0d6c19e8e211b9e05e42778a51078a3a44147800507220f9424882a108a6195422d8403083a1f5439d892913d628d43568b191b763ae46e180491bae07cc234417995362a542138a91151e1e1c549807f06b60cf46e788290a9e0f0c47c8cf1183632941458cfb0a42087c3648e4d0f3207d42ea8e0b0cb609ac2b38603013605046dd86730cf6100c0fd81ef14760cfc4978a6902f20eac55841fb951612447108a950abe1a846dd8e0b1d4207ec1478005048a083411a80b10d523b0400a853e83f70f941ad871d078a06fc2718ec10312085c0c3813e837f2a542af8e0b1d220e4425d84c7024901fe60d852119e2087c652828b0d922a542138707151e28ec0fa8e0b153607ec1478005054201c420181bf14a23a441c88a9b000a2a2c4148a91109a393454a855f0baa382c7508a93041e0914106823504223884490838b15162a4c24883bd170e0e0c18a862f156a00cc40f807f15761c543e3862887170e1c7608655097506fe54d81fb15222a541358141151e1e1c2ea88290c06159c32d8a8b03de1c1c213884d0f3228ec549820f048a083411a8921037e0e2c5498989130e2e1c3eb83150eea2ad41c0438b859e2da40b5876d10961d74314811d02420f2457d43879536083c549820d1242)) (q (ReplayFast.packedGroup 6 0x236c59581f505422a4400b8549006a3b042298403106a175417786bb0de6157c39e87c5050e03fc4808cfb0292117c4c1865500d100d600b8a91151e20d454a85d505de1c7c35a86bb18361484678821f002a236c0fa8d3316560a842a48e91147600d43c685670136015c4c189a50de20b3c0b581a5159e0d1202bc391152a157c7058a9b1d422a4c72680b31c42373c2298403097604946dd8af2806b2a3c00b8a91106a2a542ea82ef0d76306c2908cf1043e005454d88db03ea34cc59582a10a923a44379855f1d421cf4143828101fe240467d814908be260c6dd807104c9005e54a80151a66157c60d852119e2087c5478e0b15363a845498a8b194a0a2c46d8cfb05d22cac22f80710806005c1ad88f70a9e393471083c30caa00d452880cb1d22083c106839107ca124438e892109760e6c76083b103120c943294035952a005454d8a8b151e34cc6788c1b194a0a2c67d845f1c16148410f88db1656005c47b8a9306b6195471088fb11f208647268b5505d201c42018a3b0abe17545488ea107220f9402b820f041a24845c384c9057200d410b8ec109763a4438189c1139a244a02bca9b07ca2a541ad871d15162a3c6998cf1183632941458cfb08be382c290821f11b62cac47b8a930a9e0f2432a8dcf05d201c4201855f1c421a841e68e4d0baa2a4439e84ad00d209cc2718413068600d46dd82171d8202c200bce0b002a34cc60d852119e2087c5478a9515362a2c46d8b2b194a0a2c1748cfb08be01c42018d07147617545488ea11526005c2778a511d220f9406886cd0fca03dc4d288b100da015c05b878d041e0834108885918620a5405d810b1d820ccc0c482d90c6a23c4155883d0a7e1f7c0d9818d01b20692085ca8b151e34cc6788c1b194a0a2c67d845f152215945868dc51862382c290821f11b62cac17480710806341c54a855f1a662c345498a9b07ca01b47488ea1183607cc0598cb7106205d417a4057952a2a6c1f283911c1634cc60d852119e2087c54788db1656329414582e919f6117c03884031a0e2a2c2af8a910aca3a845498417052e1e8c7108cb718621a840f08b0d1b8a197c3ea82990d5a085429e8e151c56015a07bca8f0fd62a54528849107223a44277855f1c16393471080cb0f1a083c1068211124219545c784bb1d8206244e3875511e2128441e8263055a17fa068ca95151e005c5288a9b07ca13bc5458a930922116c74880151a6633c460d8ca5051633ec22f8521043e236c5958d07147617542ad80f7130622c44c8810b0f1a083c10681271d820ccc0c482d90c6a0ae42ed82dd0b1e1d5c068837101ae24b421a4127952a382c00a8d3318361484678821f151e2a6c54588db1656329414582e919f6117c038840314a20f942778a930922116c05b89291c422a542af86a107223a447058a9b1d422a4c3ea82990d5a0d54149809f08023ae458c86c31c56385453080b31b9e375c6dd8dc28217264454a8a9b07ca0e447058d3318361484678821f05160ba403884030abe2a4454785651d42105c14b87b31c4232dc405817f0d42019c48f8c31161a371432f804f0faa385414c8e2b0d5a015a07bca95151e005c5288a9b07ca13bc5458a930922116c49483911d22382c00a8d3318361484678821f11b62cac652828b05d233ec22f80710806157c7508e4d1c421a844f586ad01ee083c106892100e6373c32a87d5146a2c6475c804908d23a544f08e2b1c2a29846eb8dbb1b8503de00a8a9b152a2a3c00b8a5107ca13bc6998c1b0a4233c410f8a8b11b62cac2af8e0b0e7a0b5414284f70659036602c8750819738847268a9514a212441f283911d2213bc705873d05aa0f1413984f706ae0d6432a89b909760944760826305d6271c5c7813e816f382c32a40b38f0214fc15582f280af1b0c58c8eb9009211a474a81c30545005e70580151a66306c2908cf1043e2a3c54a8a9b1516236c5958ca505160ba467d845f00e2100c6838a3b0abe2a442b285d51d42005c3c680570fd61b3410886b1164a052c300828710b23a4441e886d028e21bc618839111e214fc0f08189030200045868ec10bee37142ca865f034a2694726827880af2a6c00a8017041a083c7058d3318361484678821f151e2a5454588db1656329414582e919f6117c03884031a0e2a442b285d515260f9424880b713062694445888d059e19240a480350a1e2acc0bf8c310c662c346e2865f1c42015c0598ec080af2a544c18a9b07ca0e442af85d51c163a8454987d500ae38ac70a8a9b041a083c5498b0d1b8a013c4188cb705e619fa05bca9b07ca0e44106820f1c16306c2908cf1043e329414582e900e2100c5458a950abe2a4454785650baa3a845498e4d1242388435080731b9e19543ea8a35057a1ab403f8ec10256062410b8cb70c6a122403382b905560ac45bb85c51b7614fc4a18dc310ce1f742ce81051c2a30c471589f113c22df415b40b38312286203fce0b18361484678821f05160ba40388403152a157c71086a1151e159475084bb1d22295404a8dbb0a1e370c19780b10c6602cc04d8c310ef21742039c781062a2d8a00bca9515222a3c54580150e7a0a1c14080170d9a2a6c23d878b005634cc6788c1b194a0a2c67d845f1c16148410f88db1656159465b80671a0e1f9448f8b0d1b8a197c17480710806) (ReplayFast.packedGroup 6 0x54546812b1d822a6c7108cb918360124651806707ca0e447488cf10a42011467d821f0d922a3c2b28ea103de0afc039805d016e13bc5278a49082e341c6888409123e2afc03b40b79d4200545468c1b0a4233c410f8cb9008a1b240138a95152215247488391152638840958ec1057e33ec0248ca300ce2a3c3c3807300ba1e6441a85650baa09ac22e8d071a22102448f8ccd00422afc388855b014205e41f88c30816734cc595845f00b901fe55d856a80ef11044c687b280e72a3c3f9405d9836148467881f50542015e7268a950abe382c03884030caa12ea024c015151a2a4c55a8a951522009c2a4849115360f9454788350baa0a040bd84ff0396048438e862f079a0f0c024878d0069012654a854907ca2a3c41a85d50e7a15440c383c50f721e1c0f782bf04c606a446584ef0f661dfc0de82010ace03c403287d71312223201ac53f03e60aac281807709c6019421985ae804f2a6c0138a95084e2a2c00a8a8d052e00147058c1b0a4233c410f8cb9008a1b245488a8f0aca33ec0f68ca500ce2ee408c8d331a0e247c5868dc50cbe07d4150807108060a044368a93006a13bc52881f2806b2a6c106820f15260f943d38ec11a0e1e3454a898303da157c54785650baa33c47508c1b05de052c44582cf0292273c2878b45009e3a4430682f5186205d2013ca9b151600545468a9307fe3b0455a8c1b0a4233c410f8cb9008a1b240fa8a91151e159467d81ed194a019c5dc81190542382c140886d004e1e34002820f041a14fc0388d071242100c0398dcf0caa388454a855f0d42000454d86df1c9a2a3c2ea8a911d422a4c1c88491055612ec0628e910fd6294407d8d3300fd009e00a8a8d151e2a541408a8b0baa2a4454d8a930e7a1e1c00bca8b050205ec2a88263030e0f9424884ff0396048438e83c5079a0f0c2e684ef11961dfc0dd849f098a0c04181839a802b2a542af8c1b0a4233c410f8a91151e15947058a9b1d422a4c00a8d33002e1524748839107ca00d40ea86c905d22cac013835b11ee153c7268e210792373c22984030d4227ac35682370caa1f5425d8a351d822c640948eb9009211a474a80b313c1009e54d8a951522005c1f28a8f106a1754549805d0f1a083c106856300ae3b0423f82d913da066416e8027130626944c886f100d2176a013ca950abe382c00a8d3318361484678821f006a07543648b2b05d22a6c02e823700e2100c5488a8f0aca341c02b8ec1002e1524549847f07ca083410782d913da06ac5868dc50cbe1a8c0cc85d5106a1e342b183911d223a8472689eb1c421ab43ea8027170e1c8c08783230f6502ce7158e150dd62c340d58d0680af382c00a8d3318361484678821f006a07543648b2b05d2017411b807108062a5454785d51522005c41a878d0ac615243798a3b00ae260c4d289910de202c416e85db00d3158c54782270f5a1de40ad87f90bfd015e1c88e9100ad017600a8d3318361484678821f006a07543648b2b05d233ec54d8a951522005c2a483e507223a443798a8f106a157c2b285d51c163a84549805d09de0f1420b8e211a0e117c03884030d4201a476087c5033206ac5868dc50cbe1f5414c86ad004e264437887b30ac6218404987cb04d101a670580151a66306c2908cf1043e00d40ea86c916560ba467d8a8f15362a5454880170a920f9402e845f00e2100c68384ef1c42105c1e283911d221bcc41a8a3b0abe15942ea8ea100d2260c4c886f101621ecc2b1809304d21f2c11d886080d334cc726823b097606ac034402787223a84726835706b228d41888b191062009a058c8350a16163c06b8b450d6a01b61a2861280d314d432f405d802a34cc60d852119e2087c01a81d50d922cac1748cfb15362a5454880170a920f941c88e91151e20d451d85d51c162a4c17786bb0d6a017441a8a950baa260c4d286f10c9205240d2816b0b1e0d1202ec05d00e2100c02b8ec10f8a0bac0cc814905ba2e1c15d835706b20ae44f1405d9a662a3c22f4057952a157c7058ea11c9a388432a84ba806b2a6c54a8a91002e15241f283911d220054699855f1836148467881f5043e2a3c7058ea11526124446d8b2b054200d4277805706b623dc2a7871d078a393471083c3041e083411a892108a608dc1cd865508060ec425d8ec103120c9450c40579536015c54980b3152a005400b8a910a9234cc60d852119e2087c5478a9b11b62cac0fa82a1006a13bc02b85d5106a1e342b1805d13062a4c51d88b10f1a158c106820f09de12441f28a8f152a07cc490819905ba176c15c8341018a06c43bc86070619017654d83e51526124422d892907223a4454a855f1c163a8472680b3046a38846e78453046e100c32a86a10faa27ac51a86ad16323ae402484691d2a36ec42a4057806a13bc60d852119e2087c5478a95002a2a6c46d81f51a662cac1508a91002e0f94379855f1c163a84549873d082e0a1c140890101fe21843d98cfb1322117c27480ca806b2a6c54a8a91002e0f943798a8f106a005451d85d515260bbc35a8713006a0d6c47b88fb05a6153c24581b30b2a18bc1e488d9112a140c29f82b304ce18a201aca8f002e2a4441a8a950baa0bbc35d8a9309222a6c1f280351d82062402b820f041a2864070805d03320ae43c240579c1600546998c1b0a4233c410f8a8f152a)))) (q (q (ReplayFast.packedGroup 6 0xad42738e911d42011c54d820d041e2a4c4908005075a0d3454b8a8f00be26945468281106a1e341f282b509ce109c402806306ce0dbc04280890096088c00c808b05ae158c29f81a1055e00041bf889f06e9011e699823701b61a5c035850300f210ec21f842f08c22914243848d12a6048c04b814103ce07640238105009230c41b2821305e901ae54682811536083c1f2800515260ad42738a8f0a7e24f4474804d007e0e3c45f406580262a6c1f2800515260ad4273804f09221a3c2a5819f03460f94273834d066a2844218891880bb001454d801309ce2a4c5458a8d0086013c0f94043800a013c54d83e51645005e54b89910f6e2a444ce81ad1126024c14140139522004c0028a9b152601743c68a8f00be22c40328a9b00ba004c5498005152e0834107834d1242010c54d820f041a2a4c4908005069a2a3c02f89a51322199445883630baa294449780170b2a0aa41fd82c480cb2a2c0528a2b0de620d41218329063e06b454b89a505e1017e106820f1242063a02ec04f000a2a6c1a683c509cd004e548804f000a2a6c549806b15262a6c002804f151a2a5c1408a8f10da13c4009805f151a2a6c0098281009e1cf45498005069a028c55a86df0a7e020c1d6820d124207c41d283cd153600141a6804f09e22a4c1d68a97148e01745498a9b000a013c54680dd069a0a040b1871d087e16ba02fc9a51516029425c8a2b0d8201b44b880650f1a0c7c257807303260134474840f007e1c5c2d886f900bd01ce107878d15160eb41a6853f0dbe000404181a5113e2254056876b06ea0932036ca8b0d8228ac05289a509722a34140886d15362a4c45588a7137e1e3418f806d009a23a42078233007e057c2d8833100bd01b654d820f15162a3405284b915261b7c29f80010f3a04a2035c18f05da0b9c29f8065869a0f14273405f8f061dec447405d912a2a340bd828115c610ec0ef87d909b5004e5488a9b15260014027834d00ba017c5498a9b000a013c5468a8f152e29bc0bd8ab501e6109c4d283ad069a13c400986df00ca083429f892100020a9c112851f02a601aa032ca8d15262ad40098005009e2b3202fca8f151a2a5c4d28a6f15262a6c54580a509ba0fd4094405d831e0bb4173887f09cd015e4c28a290b55004e54d8a8d152600140278ab50026083c0a6404f8a4e2a6a024c83506fa040c0c2857d117d00d63618ea10546034a013ca9514a223fc0a24021952a0b745288a550c7a1092002ca9b0a4e001454b40178a7e06cc5c9401593062a3c2ea82ef00be2d1414e4005952a2a44002854907223a4401088f71c9a33c400a8a8d1836148465c8045043e1b242af8e0b1d422a4c0958e211d82009c54a88f715360d6c549854f07920f0c5488549151a04ac7608e2107ca0e447488a8f106a393447c8b5519e2306c2908cb9008a33ec10f86c90abe07d42ea8e0b1d42005c5488a8f0f0e2a4c2a783c3079a2a341408a9b152a15241f2871d106a175455a8491006a05ec54a8a910a922a4c2488a8f0f0e153c1e183cd05022a6c1f288350baa0f140c3855109de138c465877f035209ac22e849f00ca131438f893f05fe02fa00bcca300ce005c107820d051e2484150845307362e1c20183b103ae12ec1bd8655110606442c440279a660ba45958453080612ec32a8236802f2a5415f8a8f0f0e373c54d8549106a23dc726835b1836148467881f50baa382c75083c509de1fcc2b382a108a6026c2018dbb037d001660d852119e2087c00a8a8d1972011436481f515222a3c2b28cfb194a019c54581ed177204641508a9b152a008447b8a9307fe3b0472688f906b6157c705854f1c420f2422984030d4201245498a9b1c422a542af86a10a9e0f246e78a8b07fe3b0455a8e4d151e2a447058ea10f0e005c002820f041a195407d8026802f2a44547878715262a6c54a85d5002d012669982711a0e0b7c5868dc510620252013ce91072212ea010cc1b0a4233c410f8015151a32e402286c91522382c54a8a9b1526009c1f28021084e34cc1748b2b0092328c036878d041e083411b8d0700e2100c02780691d81013e02b8a95084e34cc54a8a8f0baa20d47108c1b00ce26944c18a9b0a920f942af856519e2382c02e8abf168a247c4bc8b0d1b8a197c02780c080bb2a54113856313222a3c16e872d00ba1eca036c015004e008454a8427151a2a6c54883e5151e20d42ea806d0ac61aec177823b0a1101b654a8021084e00545468281049e2a6c5488027032e012403684ef04760f12036ca95084e260c54788350baa0bbc593865702921ad42be884b01aa035c5a284b71552184c513869b03720d12034c47f05b227b202ec0690c720c8a02bca95151e175441a856313060bbc59386570292180c35a89411096035c5a288a500d90126546828115222a3c4d28a9513062a6c1f288350baa2a4c248829708b205ec3c681af0352103c026853f00020aac1a082ef11421ad43094021802a32e460d80491946019c54a8a91004e15241c88e91151e20d42908cf1043e2a3402286c903ea17547508a9302563884760805d0f1a0a3c2b18d070542015c2c480210aea156c0508c31133617ac165807e80bb2a5454880270a922a4c00a8a8d02563b0471083911d222a3c6788c1b0a4232e40228cfb043e1b2475080b3152a2a4401385491526) (q (ReplayFast.packedGroup 6 0x135454b400980122a34549812a8013000400484d5152d013635687d5009228d41498b190036027a025c9250e120b0a00dceb9003501267608354808f1a4c20e404588061072021c6930d4500f60e38b2c807327ec596403786c22a3201ac8b905e100b61fe83688053053454d402794ce015a00ec84d0565003e0848a8e801b003c006400394d6000a00cc1131525005651680c680231c345494009800230bc544891b183632e42ac8a8d151e15940048cf1002610244b78d0680132a5c54d8009151e149c7608a930032306c2908001185e2a2448d833b0f4a32e42ac876f165a2a3c2b28cf1002604641c4801501b62a5c54d80090a4e2a4c008834d03fa0b9c176887f09cd00460008a9b0a4e39347608ea1152a382c008855f0caa3a441c88e210975006600c83e51646083c106892103f9006660d8521000230bc544891b06761e9465c85590ede2cb42b28cf1002604641c4801501b62a6c2938e4d1d422a54705855f0caa006460d8521000230bc544891b06761e9465c85590ede2cb42b28cf1002604641c4801501b619543518a9b0a4e39346e7854903b61bac04a40199d220e4471084ba80270cec65c85590ede004c54640119512182c49b85930bd6213c2d181ef152a0d7c3c381c9105217544cd836314a2004421e825f0e360b7435c8a691122221452a87b509920d6c1d588a5077a079447140158542114a004cc1b0a4200046178a8912360cec3d28cb90ab21dbc5968a8d1d820e2454d860d132e081c0048e91151e159454b85eb134a005400e878d051e33c468382a108a608a4688840901b6009c2738e210032139c2f5899711ee1754113834d0ef227bc30480e50b52245c2754019803234cc537825f069600f200ccc1b0a4200046178a8912360cec3d285590ede2cb41c482a108a6344420480db1c1a195412083911b9e3a845498b0d00321bac71b8e3906fa38544ab8adf049638ac14c86ad06aa0a4c04f84011d722c64333864b1b760812013c56507223b047508a951c16109c2af86551a661a8c5868e210031007600a8a9b07ca2c8c0008a890c1a0024617891b183632e42ac8a97002a265c7108391151e3a44103852106761e943b78b2d151a3b041c48ea1152a382c213855f044e34cc3bc8b2b0ba20a8422981ad08061a8400e8cf11a6615940008c2f1512246c60d8cb90ab2076c586856b123e341a00ec01904e2016c40d8a8a8033373c32a86eb010d00562938a9a80130004544860d132e081c54d800900321e3457a8a8f152e26940168001151218344cb820700321e3454d8ec100122bd46838dcf18361484617891b06761e9465c85590ede2cb41478d11151e15946788a8d045210241c482a108a6036c54b801d1c1a195454980271a662c343758e15134a17ac106820f03da38840148175194a20d418f801513a20cd2014ce2b151a05ec12582410c96199c1a683ad12420af401a81030b0a139c15a89ef092200e40f487eb0bfa00a4189402d951620d418f801513a20cd200ac495097217ac4cb8269002a069405681ad12e20cda013ca8f134a2a242f5806f1162265c3068a6f1052213c05582030e4a168c1e9898516f5007654788f714a22c9416e8ad7060e245200cca9b00120d34004801915360f1427340198a4e2a6a00ac4950972033a009cbb910ea0a32004c001151218344cb8207152a260c004878d151e29445928a9711ee2dba004ca9b00022a24306899711622a542938983040e2a3454780270baa29442a48a8b02f62a5c05588f7164e29545b7801510e620f4049807b04ad001654a8a510baa260c4b885c1059e1abc00a400394720022000ca91000a2a6c0278a9306562a6c547800115260014021805f0cca306c00c81d5046e328c54b8991147634cc2908cf1043e236c5958d07008a20d42b986f30aca1e346e78697000619540d38e0d0dd6089c2ea88f713060424586850f0162247c14a82dd0f5a06b41658c308007004c547800115262a6c002804300be199469983e5009e306c2908cf1043e236c595801903aa08dc2b28d0707420a8403880db1b9e328c54b89a5041a083c02285731c420e4415a84e71d223a84120802d043a0b6423f80690afe32dc00e8dbb08a211540338c31006e21a404b874d1252000c70b83d90faa38ac15182990d862df474a83cf1d7209da016ca8f00022a4c54d80050086017c00c820d041e01143c688b10de228ec41a86f3152e2a4c15a84e7069a0eb449089ef050600b423088a9172a090c4b880168033001454d801307ca013c547804300022a4c02f8665041a083c15a84e700321a3a022ca8f1536010c0028a930002017c332801315262a6c002804f15160f9415a84e70d1e12441f98043041e006200ec8b113220ed442c887c803303741f2834d066a248427d842f03e2020c3bf89b90ea900065488a9315360014027832b000a013c0098a97151e2a4c54d804300be26945468281041a083c02e83e5056a139c1a68335124227bc38e84fb03e2006437e818b0dfe1be42a38259134e000444982690d3214fc046804d022201d4522891080332a6c002834d009e010c106820f152624840f883ad074a004c19a84fb07ca2a340948ec10e3a306c2908cb9008a1e945478565003a0e2427682a108a6373c02f88b119e2341c140805d00ca328c0338835152e) (ReplayFast.packedGroup 6 0x242032c70b1692086201bca2b152a23dc54686f3033228ec1138845137627044348961006d018e0518658809f0b8c23f804e80b706645468a3b152a005400186f3044e264447b805b050e16ec02e87b3035a27443e682d50ad1017642386f3001e090c3e587cd144e209202dca95044e264447b8a8d135a1ecc0d689d114ae174c16a8149108625f43e8894a80af096c09d815f03821d9c2fa404f95360fac292804f1189014e70585e71042382c54a87d507c6130c233404b91e2014a014ca9b05922a44273802913de012a01eca8d10b22182005c391000e2a343f28af3196e002c699838511921d3c57088210bce00f44f586ad00920a4c04f801b163228d471087d480273a4404d83910025014e1088250809f2a6c0ce819b059203a41ee404d924a32dc5468a8b194615cc07e874e80971e34141400990760022023c8b306ed011602588b280870bb41cd403f93ce0b1a01ec043158a011a019c6c1097d009e54a8a5114aa2a2c3798a95151220d436080270fee0c9c25f85e10d0217444c489870c6e05543b284d907aa267c5534027951628ac3798aac800b2a2c515800480132934013400180022a42002ca8b10be1af40d6400195362a4c02780050066045c0278009000a2a6c1fa8a9306662a2c019800115122a5454784ab05ca175441a8a8d0336067454b8315049205bc1ae880710fe15ec2be89d109de1e8c36786cd00990086545857d0af620d454a8703027a0b4c0104033953600141fa804f001200045448a930c1a00cc54b8995007a0d4c54784e705ca27d4029403d80022a2401988590c1a2a5c2f585a3132a013c004800515360fd4549833315162a5447b8a8f05ca01140ce816f0a7e00f2019c005009e00245498a8d032900160278a9300122a6c002805b152e2a6c002804f00022a243068033014e015c547403380662a5c002800915362a3402e878d041e08345498a9b06a62a3c41a82b509ce0004544860d0bd60eb41a689ef0dae00fc29d8683059a0d9c126822306ba26cc4b18439086d0176027800515360f94591405b85c207f202bca8910b2265427383e500a608441a6833513de02a433b4053951221642f583c507ee0d443d186cd0b6500ce549800915360014027803305c207f2019c001151218345458a97000a013c0048a9b15260d340298a8f00ae0014549804f00122a6c5478a9700022a2430680a7069a1c0c4d3803280af0f9401981ff0441014e54d8005069a2a4c545800906a6013c546805310fe139a002c001000a135454b405599e21b22022ca9b152a0d6c0008a8906ae0d6441a86f30bd6175442c8a93130626543d08003002a05b43428091093628cc5138211135a090c09a867e80672a244ca816f05c217ac1f2803d041e14fc4dc803300a900f6544885909a21ee414d8676800b382c54a804f183614840008a89123630bc19d87a507122a6c7508cb903a600f40028e91151e0e442ea8a970bd6157c44480451b76015c4bc860b1c9a34cc710838500ba0d6c5018b2b1192170c4f586ad00920a4c04f801b163228d43ea85e700b609fc2b5405d80022a2454a8005151e175454b85eb008a015c549800905c22a6c027803d12f220d444483e5151a0e640b78b870c5e0d7401f857d1446201c43f89d109de24344b582ee80af00045448a95000a2a3c2ea8a970bd6011441a8889151a2a6c116805706b601743c6856300c606b202ec00115122a540028a8f152e2a6c54685d50bd6011402b835b106a08b444483e5009e00244cd8495022a01740d689b301261f344498a7680bb20d454485eb0baa266c08a805d10f6274435d82d505dd018e4cd811480bf2bcc09287d505321ab40248293013e006c58c8a350d8639347158a6f103234cc5004057952600241708a95009e05bc02f84ef10fe288c5c3805680bf2a540008a89106a08b4549800905c2175402782ef0d761ad45c383490099015e01f8734809b0b4c0a4404595360f945478a8d009e00240008a8915262a2c27f817b00a60c540b788070a7e21fc4e886af13ca13bc2fd82ef04da04dc08e826e800b2a5400285491515004e092804c800b00f40008cb903a62a347058a95009e2a4c004833918361484544891b185e0cec3d283891d4207b401c8a970abe00147268e21151e33c42a485650026329408c8dbb04f60a8446485e70b861f5451a82bd00ae2a5454b8001007a0024536804480af076c4f388191c5627845be83910d6e0332022ca890c1617ac42785a30f3202bc02e89370d0a295c46688d70ffe080c4fe4005952600240008a89152a013c54d860d130625c40bd8053151e294444682f30a7e001201ec0011512017c5458a8f007a34cc30586e4807b015c0008a8900be2a2c0318e21152a2a3c6dd856507223a4460d8521123630bc19d87a5194600f454b855f1c9a32e4705804f1d422cac02289eb0d5a0124149809f00362c6451a87d50bce2b84678801280c7017c54585491529017e0008a8900ae2a5c2f58009151a12c40278a9b15262a3c1f2817b00a613fc18a875b0a9e078c0b7871d076218bc1e381eb100e14fc4e889e50bf607741bc405d951217ac4ad88d112b9015e54a898300022a243068a97116218fa027c52715350116290833b0f4a0e2401e8673165623242e180451c6e38e41be85e712ae05f2004c0010012))) (q (q (ReplayFast.packedGroup 6 0x2c841ad8007004e2a32010ca9700062a542af8a911c16005475085651c42001c65b8a8b1946257c19088b3151a15cc5498dbb0582008461880fd007200947488d070e9e046446485c3005219946994029996e2a2c651895f064222cc5468573007215943a78119152e2a541c8855f1c16388457085e70faa0a6435680490526027c00d8b190d8638ac01f8b0d19e2247a012c00715162a5c0018a91002a00da010ca9700062a545488007007a2a2a001c009004a002454982e1075e00545488a971516001c5468a9b069a15b40758a89014e18bc1f284e7056a171c3d186cf134e1b3c54b8a890bd6216405380030de616cc34c807d12ee18744bc81a502c2285c25e8a330e8e28b40108084804b2d2c54d40218b320b74348854c802b002417b8a9315360094549800900422a6c0148a951516005454b88f71522001c546800300122a6c1fa86f310b217ac4ca82e5033a066c18a829102de14fc3dc807d0f5e203c16e83470b161f0416d879a80532a241db835906ae01b2012cb2106b20d5c0364021809e002654d8051001208341078921152500260108cf107223a84748800715362a440048a8d00522a2c51d8051025a0f9402d8e4d0de6189c54b85851c42382c65b8ca312be0c8445988db008e1594683875902320a8422985c313d61ab454a8dcf0ae60104024835b0526018404f8c31003603f458c891f146a10246dd80528043009454589cb000e2a343798a91152e0024010871680a32a6c54983e515162a6c548800900a21e340038a8d0de628ec3138a97041a2a540128031035a109442182831492293c52c8323062a11bc02c87d3072a05cc4c681328063089c1d98b21073a0d6c018405180122a540038a8b15222a6c1f2805b15260f940038a8d0de628ec3138a9705ba0ecc590839d06b618bc55d87ad082a16a43bc81ad112627442e982d500be082a018c62f157500a601482eb152500a654d8009152a001c5458a91004a01543c6820d00ea00c43c683f5151a1bcc51d8627152e0b740358067044e23dc3b5807313a21de40d6889509960c540e685d305fa0614222844b0c1e1194143841f00522ba2018ca93000e2a343798a3b0c4e2a5c54a82dd16420c64028847f006211f41ad81ad084a016403885d310861f4c52c8a57149e0e540b981710ffa01dc2ed405595362a4400483f5000e2a2c54a805b15260fd40038a8d0de628ec3138a9705ba0154590835b00e22aec20a89d1035a224c16a805f108501de15c8a8280eb001c54686f31476189c54a8a51108606b45498051844e2a5c02a80511641017e3e887cd1482024a02dca9700b62a2a004ca9b00120f94591820d041e24845494009952e2a6c1a684f1000e2a3454586f314762a4431385851c4215947508dcf196e328c4af8321008e22cc5428009029e0f9468380770f1a13b4150845319e201cc3ac8e0d0b8601d4748839109ce27bc141809b1b76102c02f88de80ef2a6c1f28b2280132a4c54d802507ea0d3403b8a9b000e2a345488a97150a0024545407789ce0ad423f8a110ca501ae5468a3b1512237403540578c461b1202ac62f132220ca014c83d104e094a012c007151a2a2c3798a3b1522189c54d80291d42373c651895f06422a5c710858500ae0b7403b8e0b004a04b445888b5115e12d427c839d1c9a024c5498dbb06b618bc16087b31576105452c8a570ef206b421288bd118e174c6f287d30cf61d942e180550d82294424281510f690156748839113d61ab40248293013e006c58c8a350faa049457984ec804b2a2c0148a9b1522015c03b8e0b000e2a343798a3b0c4e2a5c2c28e210aca3a8465b8ca312be0c8402388b30ae6009472680791d220e4402a804106b6018461880fd1a0e013408c82a108a6170c4f586ad00920a4c04f801b163228d43ea8655081233c448f401395e6004a030ca97000e2a343798a3b0c4e21642cb899b01ca251c37a811f0dee296452b87d10772018441b8a4f0ad1010665b8a8b1946257c19088b300aa0e445468ea1008e15cc6838cf10eb2046415084530b8627ac35680490526027c00d8b19146a1f54549865507662b842048a471a66247c07e8c310c16010203cca8b1522152402b4025800e2a345458a3b07ca2a5c3798627007a089c5448425023601cc1ab838d00b608e429f8025047d01de0038a8d0de628ec313834d07ca01cc59187bf152501ce54b8067044e207419181ad00e6109202bca9315362a541f2834d00ee001c5468a8b0de628ec5488627152e00a454d8a9509e20f941d7834d148e2c8c19a82b509ce0c3c3c6820d13a224841418085035a22a44b8805680ef1efc5914075800e2a2c0048a8c80532a4c0cd819d15360c5423a8a97000e2a3454586f314762a4431384f908e60ecc18c8075147600a40d68607054901d654a805b044e019c212878d035a0c8c039406b95121d0c035859712ee1d42039c7ed01f2082a038ca8d106628ec31781ce80df0c743fd406d8a4a0c42030c68b00c101ae2df8a8880af22440b340179412005a01aca8d0306015a019ca8d147607445a080c880131bcc5158329106a26940048003014a1fdc019813d006a191c32787650ec206b43bc80c280d3020411780ed01cd019e4c88b78807b2a3442c8003002a1bcc51d8597167e189c113803d0fc61bdc42f84250d1a) (ReplayFast.packedGroup 5 0x9840038a8d15220024385873304b208341078013062a2a5c0058007151a1c2c51d88b10726227402c87510745002e5498a9707662484006800b073a17ac0808a888017098447883b312420034005839c80272a5c5498a9b000e2a340048733041e083400182610e16096454880e30f7e01ac080800d134a0192004c00715222a6c546800304c200241ad834d06b20d5c54b865910d626e4373820d00962a4c001802f050e2a5454b8a9b000e2a341d98921103e003424885d50062003c458839d02021352007ca8d147618a454a8a9703a21ff416e8425035a05dc0b9830902ae03d452c846a801704041e8400995360f9454884f91526003c54b83b3148e001c546800315361efc00e826104aa2c8448e8015152a005c2af8e0b124207146dd82c11136393471085651a0e34cc6e78cb70f72002447c8093125e11ec1418e91013633c433d82750b863a844b689eb1656004a004c00f15362a4c3df8a91152e1ee4001891d164224840e2800709f20ecc523803304c209542a78a8d003a226c01d8dbb1c9a15946838d331476373c65b8009020e01a46188a951c162494022855f0f6625b43668861165600ac6528e9101fa3a840054017800e2a5c0198a9b151a28ec2ca8139023e1094323863104350056490803b076601a426a400f952e003c47b8a9512e2001c27c8a9b151a28ec0018015013a004459180190a7d003e54d83e5000e2a3451d84f915222a5c4c88033001e006c00b89d1152601ac54d80030f72083410780e312420044403854100c5005e54b8a8d08f62644141801680372a6c1f2800304c21e3412a8a91000e13e454b899100662a4c01d83b3001e01ac54d8a8d14761ee4269801b00d2023c54a8067017223044308a090cf2224c24888e3036a13042088b388037000c3c6886b002100560018a9300760ecc0038a91152e01ac54d818907d2218c00f820d041e0e9408087fb05f5003e54d8003050e018c0084009951a2a242cb8a9713361bd42f0810d086d00165468a8910a60562001ca971516000c5488007151a1bcc4308005152a21a451d81430b2a1fac35d80090f1a20d4240400990b60a1c54586f30b76090c0078a2d0f120b4c02e40059516000c0038a8d152221a4002845515360f9454986f30d761d7c2bf846104550016001800715162a3437980bd017202d400240038042393454b8003152a157c5488e0b002a3a842b28e210012001c65b8a8b1946257c19088b3151a15cc5498dbb07f20b0461780fd00720e440128e911a0e013408c88c90b8627ac35680490526027c00d8b19146a1f542c485e6804b2a5c0018a9b1526008400483f905c2)) (q (ReplayFast.packedGroup 4 0x240028769041e08340018a9300220ecc01d849d137201bc18540099536000c13081b715de274454b8a9b000a000c0038a8d15260ecc01d82e109220edc24e830b16362a2418b831b0f46057c1e28405088500160038a8d00122a5c39d8007151a0024548884d00062a6c002835706b226e41a68a9506b61c1c51d8261001604b425a88b1115e22d41ce8a930c5e00ec018800d0332163c31487730e2900365488007152e2a343c387ad053e0822005c00315360024002800715222a5c5468a3b109a1c1c0e8823106ae0d644dc834d152a0d6c54983b30076175400584ef092200341ce8031001e18bc02c881f0f6614fc0168416801709845498a9500760b740038a8d109a1c1c51d82bb05721244476800b16350036248803b04c2037c005c035124100165498007151a28ec27c80090e0e2a5c0058005152a2a4442681d103de1e1c1d9804311362c841738a470baa005c414879910fe13bc1358a5f0c06224455d8b1d025e0eac53486e8800b2a4c003800909f20ebc523800d0006098454d800500761efc021855100d22b32002ca8d0e0e28ec5448005051221c4011861f0132186c0988372801b1cfc54d8b01000e2a34004800304c2060c1228a9115260ebc01d892109aa08bc04080ee801700240038a8d0cca2a42004ca9b0006) (ReplayFast.packedGroup 3 0x54780010006149c54d4003800a2a4c54d800b152e001c54680090e762a441a68a95001a0b74007800915221e1c54d80050006001c546801105f20a441fc8b3b14de015a008c00505c20ecc5488a970012001c546858b13be0f2a007ca890cca0fe2006c00515260b84001849116360ae454d800b069a2a542ea8a9106b600242ed83830c9a1b4a005c00500161d6c1d98a928017002454880070cca2a32004ca9b000a000c1308007151a2a5c5488009041a083c3b4800b06ae0c544dc82f9113a23c402c8a8915260ecc491831d073a2654432400b9536))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40840000090000000000020000000000000a0084000000850000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40840000090000000000020000000000000a0084000000850000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40840000090000000000020000000000000a0084000000850000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 54, 59, 86, 91, 101, 103, 157, 204, 207, 230, 235, 242] 0x40840000090000000000020000000000000a0084000000850000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
